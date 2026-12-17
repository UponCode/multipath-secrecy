"""Two separate processes and two or three transport inputs for the IC pilot. Python 3.8+.

    python -B pilot/link.py run --file SOURCE --out DIRECTORY
    python -B pilot/link.py provision DIRECTORY
    python -B pilot/link.py receive --store bob.sqlite --route R0 --route R1 --route R2 --out DIR
    python -B pilot/link.py send --store alice.sqlite --route R0 --route R1 --route R2 --file F
    python -B pilot/link.py budget --payload-mbit 100 --max-checks 1000000 --max-answers 1000000
    python -B pilot/link.py fill --store alice.sqlite --route R0 --route R1 --route R2 --rounds N
    python -B pilot/link.py reserve --store alice.sqlite
    python -B pilot/link.py demo --out DIRECTORY
    python -B pilot/link.py keys --store alice.sqlite --count 2 --for-other grant.json
    python -B pilot/link.py keys --store bob.sqlite --answer grant.json

A route is `tcp:HOST:PORT`, `udp:HOST:PORT` or `dir:PATH`. Route 0 must carry frames both ways
(`tcp` or `dir`): it takes the public header, the data frames and the confirmations. Each of
the configured routes takes one share of every round. In a veiled profile (`IC-PILOT-3`) there is no
public header: every route frame carries a share of the round value and a share of its tag.

Rounds and data need not go together. `fill` runs rounds and keeps the data keys they produce;
`send` and `receive` given a single route spend those keys and start no round, so all
routes are needed only while the reserve is filled. `reserve` shows what is left.
"""

import argparse
import base64
import decimal
import hashlib
import json
import os
import secrets
import select
import socket
import sqlite3
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

from oem_pilot import (BLOCK_HEADER, CONTROL_VERSION, FIRST_ROOT, KEY_ID, PILOT_2, PILOT_3,
                       PROFILES, RECEIPT_ATTEMPTS, ROLLOVER_CODES, Endpoint,
                       EntropyPool, RoundFrames, next_label,
                       SessionLimit, parse_frame, peek, provision, risk_report)


KIND_SHARE, KIND_HEADER, KIND_CONFIRM, KIND_DATA, KIND_STATUS = 1, 2, 3, 4, 5
ENVELOPE = 10   # kind, eight bytes of public session label, route number


def envelope(kind, session, route, frame):
    return bytes([kind]) + session + bytes([route]) + frame


def open_envelope(data, session, route):
    """Frame kind and frame, or None unless the envelope names this session and this input."""
    if len(data) < ENVELOPE or data[1:9] != session or data[9] != route:
        return None
    return data[0], data[ENVELOPE:]


class DirLink:
    """Spool directory. One file per envelope, visible only when complete, read in name order."""

    def __init__(self, path, role):
        base = Path(path)
        ways = ("a2b", "b2a") if role == "alice" else ("b2a", "a2b")
        self.out, self.inp = base / ways[0], base / ways[1]
        for folder in (self.out, self.inp):
            folder.mkdir(parents=True, exist_ok=True)
        self.stamp, self.count = time.time_ns(), 0

    def send(self, data):
        self.count += 1
        name = "%020d-%08d" % (self.stamp, self.count)
        staging = self.out / (name + ".tmp")
        staging.write_bytes(data)
        os.replace(str(staging), str(self.out / (name + ".env")))

    def recv(self):
        items = []
        for path in sorted(self.inp.glob("*.env")):
            try:
                data = path.read_bytes()
                path.unlink()
            except OSError:
                continue
            items.append(data)
        return items

    def close(self):
        pass


class UdpLink:
    """One datagram per envelope, sender to receiver only."""

    def __init__(self, host, port, role):
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.peer = None
        if role == "bob":
            self.sock.bind((host, port))
        else:
            self.peer = (host, port)
        self.sock.setblocking(False)

    def send(self, data):
        if self.peer is not None:
            self.sock.sendto(data, self.peer)

    def recv(self):
        items = []
        while self.peer is None:        # The sending side of this route receives nothing.
            try:
                data, _ = self.sock.recvfrom(65535)
            except OSError:
                break
            items.append(data)
        return items

    def close(self):
        self.sock.close()


class TcpLink:
    """Length-prefixed envelopes on one connection. The receiver listens and takes the latest
    connection; the sender reconnects when a send fails."""

    def __init__(self, host, port, role):
        self.address, self.role = (host, port), role
        self.conn, self.buffer, self.server = None, b"", None
        self.down_until = 0.0
        if role == "bob":
            self.server = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self.server.bind(self.address)
            self.server.listen(4)
        else:
            self._connect(10.0)

    def _connect(self, patience):
        deadline = time.monotonic() + patience
        while True:
            try:
                wait = max(0.05, min(2.0, deadline - time.monotonic()))
                self.conn = socket.create_connection(self.address, timeout=wait)
                self.conn.settimeout(5.0)
                self.buffer = b""
                return
            except OSError:
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.05)

    def send(self, data):
        packet = len(data).to_bytes(4, "big") + data
        for attempt in range(2):
            if self.conn is None:
                if self.role == "bob":
                    return          # No peer yet: the frame is lost, as on any route.
                if time.monotonic() < self.down_until:
                    return          # The peer has gone: the frame is lost, as on any route.
                try:
                    self._connect(0.3)
                except OSError:
                    self.down_until = time.monotonic() + 1.0
                    return
            try:
                self.conn.sendall(packet)
                return
            except OSError:
                self.conn.close()
                self.conn = None

    def recv(self):
        if self.server is not None and select.select([self.server], [], [], 0)[0]:
            if self.conn is not None:
                self.conn.close()
            self.conn, _ = self.server.accept()
            self.conn.settimeout(5.0)
            self.buffer = b""
        while self.conn is not None and select.select([self.conn], [], [], 0)[0]:
            try:
                piece = self.conn.recv(1 << 16)
            except OSError:
                piece = b""
            if not piece:
                self.conn.close()
                self.conn = None
                break
            self.buffer += piece
        items = []
        while len(self.buffer) >= 4:
            size = int.from_bytes(self.buffer[:4], "big")
            if len(self.buffer) < 4 + size:
                break
            items.append(self.buffer[4:4 + size])
            self.buffer = self.buffer[4 + size:]
        return items

    def close(self):
        for sock in (self.conn, self.server):
            if sock is not None:
                sock.close()


def open_link(spec, role):
    kind, _, rest = spec.partition(":")
    if kind == "dir" and rest:
        return DirLink(rest, role)
    host, _, port = rest.rpartition(":")
    if kind in ("udp", "tcp") and host and port.isdigit():
        return (UdpLink if kind == "udp" else TcpLink)(host, int(port), role)
    raise ValueError("route must be tcp:HOST:PORT, udp:HOST:PORT or dir:PATH: " + spec)


def open_links(routes, role, count=3):
    if len(routes) not in (1, count):
        raise ValueError("give %d routes, or one route to spend a reserve without rounds"
                         % count)
    if routes[0].startswith("udp:"):
        raise ValueError("route 0 carries frames both ways: use tcp or dir")
    return [open_link(spec, role) for spec in routes]


def store_bytes(path):
    return sum(item.stat().st_size for item in Path(path).parent.glob(Path(path).name + "*"))


def send_file(store, routes, source, timeout=2.0, retries=16, linger=10.0, stop_after=None,
              stop_awaiting=None, anchor=None, repeats=3, fill=None, reserve_only=False,
              pool=None):
    """Sender process: seal the file as one record and report what was put on the routes.

    With `fill` no file is sent: the process runs rounds until that many are confirmed and
    keeps the data keys for later. With `reserve_only`, or with a single route, it starts no
    round: a record is begun only if the keys in the store cover all of it, and otherwise
    nothing is spent.

    Stops and waits: one attempt is outstanding at a time. A confirmation that arrives after
    its attempt was given up still yields a key, which the next block uses. The attempts
    this process waits for live in memory only: after a restart their confirmations are
    ignored and their keys are never used (Resume.lean, LateAck.lean).

    In a session without status frames the receiver reports nothing about publication: the
    sender puts its sealed frames on route 0 `repeats` more times and stops.

    With `pool` the secret random bytes of every round come from that entropy pool and
    from nowhere else: a round the pool cannot cover is not started.
    """
    endpoint = Endpoint(store, anchor)
    entropy = EntropyPool(pool) if pool is not None else None
    links = open_links(routes, "alice", endpoint.profile.routes)
    reserve_only = reserve_only or len(links) < endpoint.profile.routes
    session = endpoint.session
    stats = Counter()
    state = {"awaiting": None, "confirmed": False, "peer_published": None, "limit": False}
    latencies = []
    began = time.perf_counter()

    def emit(kind, route, frame):
        data = envelope(kind, session, route, frame)
        links[route].send(data)
        stats["bytes_route_%d" % route] += len(data)
        stats["frame_bytes"] += len(frame)

    def pump():
        progress = False
        for route, link in enumerate(links):
            for data in link.recv():
                opened = open_envelope(data, session, route)
                if opened is None:
                    stats["unbound_envelopes"] += 1
                    continue
                kind, frame = opened
                if kind == KIND_CONFIRM and route == 0:
                    try:
                        name = parse_frame(frame, endpoint.profile.tag)[0]
                        accepted = endpoint.confirm(frame)
                    except ValueError:
                        name, accepted = None, False
                    except SessionLimit:
                        name, accepted, state["limit"] = None, False, True
                    if not accepted:
                        stats["confirmations_ignored"] += 1
                    elif name == state["awaiting"]:
                        state["confirmed"] = True
                        progress = True
                    else:
                        stats["late_confirmations"] += 1
                        progress = True
                elif (kind == KIND_STATUS and route == 0 and len(frame) == 4
                      and endpoint.status):
                    state["peer_published"] = int.from_bytes(frame, "big")
                    stats["status_frames_seen"] += 1
        return progress

    def finish(outcome, code):
        report = dict(stats)
        report.update({
            "role": "sender", "profile": endpoint.profile.name, "outcome": outcome,
            "elapsed_seconds": round(time.perf_counter() - began, 4),
            "round_latency_ms_median": (round(1000 * statistics.median(latencies), 2)
                                        if latencies else None),
            "round_latency_ms_max": round(1000 * max(latencies), 2) if latencies else None,
            "receiver_reported_records": state["peer_published"],
            "status_frames": "used" if endpoint.status else "absent in this session",
            "limits": endpoint.usage(), "store_bytes": store_bytes(store)})
        for link in links:
            link.close()
        if entropy is not None:
            report["entropy_pool"] = {
                "bytes_left": entropy.left(),
                "rounds_covered": entropy.left() // endpoint.profile.fresh}
            entropy.close()
        endpoint.close()
        report["reserve"] = peek(store)
        return code, report

    def attempt():
        """Start one attempt and wait for its answer. A reason to stop, or None."""
        parent = endpoint.next_parent()
        if parent is None:
            return "session exhausted", 3
        spent = endpoint.usage()
        if (spent and spent["max_answers"] is not None
                and spent["answers"] >= spent["max_answers"]):
            # The answer to another attempt could not be compared: stop before spending
            # a mask on it.
            return "session limit reached; a fresh session is required", 3
        if entropy is None:
            frames = endpoint.start(parent)
        elif entropy.left() < endpoint.profile.fresh:
            return ("entropy pool too small for a round: %d bytes needed, %d left"
                    % (endpoint.profile.fresh, entropy.left())), 8
        else:
            frames = endpoint.start(parent, entropy.take)
        stats["rounds_started"] += 1
        started = time.perf_counter()
        state["awaiting"], state["confirmed"] = parent, False
        for route in range(endpoint.profile.routes):
            emit(KIND_SHARE, route, frames.routes[route])
        if not endpoint.profile.veiled:
            emit(KIND_HEADER, 0, frames.header)
        if stop_awaiting is not None and stats["rounds_started"] >= stop_awaiting:
            os._exit(77)
        while (time.perf_counter() - started < timeout and not state["confirmed"]
               and not state["limit"]):
            if not pump():
                time.sleep(0.001)
        if state["limit"]:
            return "session limit reached; a fresh session is required", 3
        if state["confirmed"]:
            stats["rounds_confirmed"] += 1
            latencies.append(time.perf_counter() - started)
        elif fill is not None or endpoint.ready_chunk() is None:
            stats["rounds_timed_out"] += 1
        state["awaiting"] = None
        return None

    if fill is not None:
        if len(links) != endpoint.profile.routes:
            raise ValueError("filling a reserve takes every route of the profile")
        while stats["rounds_confirmed"] < fill:
            if stats["rounds_started"] - stats["rounds_confirmed"] >= retries:
                return finish("retry limit reached", 4)
            stop = attempt()
            if stop is not None:
                return finish(*stop)
        return finish("reserve filled", 0)

    data = Path(source).read_bytes()
    digest = hashlib.sha256(data).digest()
    capacity = endpoint.capacity
    bodies = [data[i:i + capacity] for i in range(0, len(data), capacity)] or [b""]
    sealed, done, stored_digest = endpoint.progress()
    if done and stored_digest != digest:
        raise RuntimeError("another record is unfinished in this store")
    stats["file_bytes"] = len(data)
    stats["blocks_repeated_after_restart"] = sealed
    if reserve_only:
        # No round can be started here, so the record is begun only if the keys already in
        # the store cover every block still to be sealed. Otherwise nothing is spent.
        needed, held = len(bodies) - done, peek(store)["keys_to_send_under"]
        if held < needed:
            return finish("reserve too small: %d one-time keys needed, %d left"
                          % (needed, held), 7)
    for frame in endpoint.outbox():
        emit(KIND_DATA, 0, frame)
    target = None
    for index in range(done, len(bodies)):
        pump()      # A confirmation of an earlier attempt may have arrived meanwhile.
        name = endpoint.ready_chunk()
        tries = 0
        while name is None:
            if reserve_only:
                return finish("reserve exhausted", 7)
            if tries >= retries:
                return finish("retry limit reached", 4)
            stop = attempt()
            tries += 1
            if stop is not None:
                return finish(*stop)
            name = endpoint.ready_chunk()
        seq, frame = endpoint.send_block(name, index == len(bodies) - 1, bodies[index], digest)
        emit(KIND_DATA, 0, frame)
        stats["blocks_sent"] += 1
        stats["payload_bytes"] += len(bodies[index])
        if stop_after is not None and stats["blocks_sent"] >= stop_after:
            os._exit(75)
    if not endpoint.status:
        # No publication count on the wire: what the sender does next does not depend on
        # anything the receiver learned from the content.
        for _ in range(repeats):
            deadline = time.perf_counter() + 0.2
            while time.perf_counter() < deadline:
                if not pump():
                    time.sleep(0.002)
            for frame in endpoint.outbox():
                emit(KIND_DATA, 0, frame)
            stats["repeat_passes"] += 1
        return finish("sent; this session carries no delivery report", 0)
    # The receiver's count of published records is an unauthenticated convenience: it tells
    # this process when to stop repeating frames and nothing else.
    target = endpoint.records_closed()
    deadline = time.perf_counter() + linger
    repeat = time.perf_counter() + 0.5
    while time.perf_counter() < deadline and (state["peer_published"] or 0) < target:
        if not pump():
            time.sleep(0.002)
        if time.perf_counter() >= repeat:
            for frame in endpoint.outbox():
                emit(KIND_DATA, 0, frame)
            stats["repeat_passes"] += 1
            repeat = time.perf_counter() + 0.5
    if (state["peer_published"] or 0) >= target:
        return finish("sent; receiver reports the record published", 0)
    return finish("sent; no report from the receiver", 5)


class RoundSets:
    """Bob's volatile route frames per name: the first frame seen on each route (SPEC, section 7).

    `offer` takes the kind, the input route and the frame of one opened envelope of kind 1 or 2
    and returns the complete set of its name, which then leaves the buffer, or None. A new name
    evicts the oldest partial set when `max_pending` sets are kept; dropping a set by age is
    left to the caller. The Lean reference receiver (`proofs/Receiver.lean`) is compared with
    this class and `Endpoint.receive_round` by `test_receiver.py`.
    """

    def __init__(self, profile, stats, max_pending=64):
        self.profile, self.stats, self.max_pending = profile, stats, max_pending
        self.pending = {}

    def offer(self, kind, route, frame):
        veiled = self.profile.veiled
        if kind == KIND_HEADER and route != 0:
            self.stats["misrouted_frames"] += 1
            return None
        if kind == KIND_HEADER and veiled:
            self.stats["malformed_frames"] += 1   # a veiled profile has no public round header
            return None
        try:
            name, _ = parse_frame(frame, self.profile.tag if kind == KIND_HEADER
                                  else self.profile.share)
        except ValueError:
            self.stats["malformed_frames"] += 1
            return None
        pending = self.pending
        entry = pending.get(name)
        if entry is None:
            if len(pending) >= self.max_pending:
                del pending[min(pending, key=lambda key: pending[key]["since"])]
                self.stats["partial_rounds_evicted"] += 1
            entry = pending[name] = {"header": None,
                                     "shares": [None] * self.profile.routes,
                                     "since": time.perf_counter()}
        if kind == KIND_HEADER:
            if entry["header"] is None:
                entry["header"] = frame
        elif entry["shares"][route] is None:
            entry["shares"][route] = frame
        if (entry["header"] is None and not veiled) or None in entry["shares"]:
            return None
        del pending[name]
        return RoundFrames(entry["header"] or b"", tuple(entry["shares"]))


def receive_records(store, routes, out_dir, records=1, idle=30.0, hold=2.0, max_pending=64,
                    stop_after=None, anchor=None, rounds=None):
    """Receiver process: collect shares per attempt, verify, and publish complete records.

    With `rounds` the process serves a fill: it answers attempts until that many are accepted
    and waits for no record. With a single route it only takes data frames.

    A share set is kept in memory until its header and all three shares are present; only
    then is the device step taken, so an incomplete set never changes the store. A set that
    stays incomplete for `hold` seconds is dropped, and at most `max_pending` sets are kept.
    In a session without status frames this process sends round confirmations and nothing
    else.
    """
    endpoint = Endpoint(store, anchor)
    links = open_links(routes, "bob", endpoint.profile.routes)
    session = endpoint.session
    stats = Counter()
    sets = RoundSets(endpoint.profile, stats, max_pending)
    pending = sets.pending
    began = time.perf_counter()
    published = endpoint.published()
    target = published + records
    last_activity = time.perf_counter()

    def emit(kind, route, frame):
        data = envelope(kind, session, route, frame)
        links[route].send(data)
        stats["bytes_route_%d" % route] += len(data)

    def round_frame(kind, route, frame):
        frames = sets.offer(kind, route, frame)
        if frames is None:
            return
        try:
            ack = endpoint.receive_round(frames)
        except ValueError:
            ack = None
        except SessionLimit:
            stats["rounds_refused_at_limit"] += 1
            return
        if ack is None:
            stats["rounds_rejected"] += 1
        else:
            stats["rounds_accepted"] += 1
            emit(KIND_CONFIRM, 0, ack)

    def unfinished():
        if rounds is not None:
            return stats["rounds_accepted"] < rounds
        return published < target

    while unfinished() and time.perf_counter() - last_activity < idle:
        active = False
        for route, link in enumerate(links):
            for data in link.recv():
                active = True
                stats["bytes_received"] += len(data)
                opened = open_envelope(data, session, route)
                if opened is None:
                    stats["unbound_envelopes"] += 1
                    continue
                kind, frame = opened
                if kind in (KIND_SHARE, KIND_HEADER):
                    round_frame(kind, route, frame)
                elif kind == KIND_DATA and route == 0:
                    try:
                        outcome = endpoint.receive_block(frame)
                    except ValueError:
                        outcome = "malformed"
                    stats["data_" + outcome.replace("-", "_")] += 1
                    if outcome == "stored":
                        if stop_after is not None and stats["data_stored"] >= stop_after:
                            os._exit(76)
                        published += len(endpoint.publish(out_dir))
                    if endpoint.status:
                        emit(KIND_STATUS, 0, published.to_bytes(4, "big"))
                        stats["status_frames_sent"] += 1
                else:
                    stats["misrouted_frames"] += 1
        now = time.perf_counter()
        for name in [key for key, entry in pending.items() if now - entry["since"] > hold]:
            del pending[name]
            stats["partial_rounds_expired"] += 1
        if active:
            last_activity = now
        else:
            time.sleep(0.001)
    for _ in range(3 if endpoint.status else 0):
        # Let a sender that is still repeating frames see the final count.
        emit(KIND_STATUS, 0, published.to_bytes(4, "big"))
        stats["status_frames_sent"] += 1
    report = dict(stats)
    report.update({"role": "receiver", "profile": endpoint.profile.name,
                   "status_frames": "used" if endpoint.status else "absent in this session",
                   "records_published": published, "partial_rounds_left": len(pending),
                   "outcome": ("idle timeout" if unfinished() else
                               "published" if rounds is None else "reserve filled"),
                   "limits": endpoint.usage(),
                   "elapsed_seconds": round(time.perf_counter() - began, 4),
                   "store_bytes": store_bytes(store)})
    for link in links:
        link.close()
    endpoint.close()
    report["reserve"] = peek(store)
    return (6 if unfinished() else 0), report


def provision_pair(folder, profile=PILOT_2, max_checks=None, max_answers=None, anchors=False,
                   strict=False, status=True, reserve_blocks=0):
    """Two stores with the same secret input and a fresh public session label.

    `reserve_blocks` runs that many rounds between the two stores right here, where no route
    leaves this process, and keeps their data keys: a reserve that needs no route later.
    They are ordinary rounds of the session: they count against its limits and in the index
    `r` of the model, and their keys have ordinary names.

    With `anchors` each store gets a counter file next to it (`alice.anchor`, `bob.anchor`)
    and opens only together with it. `strict` and `status` are as in `oem_pilot.provision`.
    """
    if reserve_blocks < 0 or any(limit is not None and limit < reserve_blocks
                                 for limit in (max_checks, max_answers)):
        raise ValueError("the limits of the session do not cover the rounds of its reserve")
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    seed, session = secrets.token_bytes(profile.seed), secrets.token_bytes(8)
    paths = folder / "alice.sqlite", folder / "bob.sqlite"
    counters = [path.with_suffix(".anchor") if anchors else None for path in paths]
    for path, counter, role in zip(paths, counters, ("alice", "bob")):
        provision(path, role, seed, "alice-to-bob", profile, session, max_checks, max_answers,
                  counter, strict, status)
    if reserve_blocks:
        alice, bob = (Endpoint(path, counter) for path, counter in zip(paths, counters))
        try:
            for _ in range(reserve_blocks):
                answer = bob.receive_round(alice.start(alice.next_parent()))
                if answer is None or not alice.confirm(answer):
                    raise RuntimeError("a round of the reserve was not confirmed")
        finally:
            alice.close()
            bob.close()
    return paths


NAME_SPACE_STARTS = 2 ** 31 - 8   # round names i with 8 <= i < 2^31 (SPEC)


def upper(value, digits=3):
    """A fraction as a decimal string that is never below it."""
    context = decimal.Context(prec=digits, rounding=decimal.ROUND_CEILING)
    return str(context.divide(decimal.Decimal(value.numerator),
                              decimal.Decimal(value.denominator)))


def log2_upper(value):
    """The binary logarithm of a fraction, rounded up to two decimals; None for zero.

    The result is the least k/100 with value^100 <= 2^k, found and checked in integers, so
    it is never below the logarithm.
    """
    if value <= 0:
        return None
    top, bottom = value.numerator ** 100, value.denominator ** 100

    def holds(k):
        return top << -k <= bottom if k < 0 else top <= bottom << k

    k = top.bit_length() - bottom.bit_length() + 1
    while not holds(k):
        k += 1
    while holds(k - 1):
        k -= 1
    return k / 100


STORED_LIMIT = 2 ** 63 - 1   # the largest value an SQLite INTEGER column holds


def check_limits(max_checks, max_answers, stored=False):
    """Refuse session limits that are negative or, for a store, too large to be kept.

    The command line parser has already made them integers. A limit is never replaced by a
    smaller one: a value the store cannot hold is refused.
    """
    for name, limit in (("--max-checks", max_checks), ("--max-answers", max_answers)):
        if limit is None:
            continue
        if limit < 0:
            raise ValueError(name + " must not be negative")
        if stored and limit > STORED_LIMIT:
            raise ValueError(name + " must not exceed 2^63 - 1, the largest value a store holds")


def limits_report(profile, max_checks, max_answers, strict=False, status=True):
    """What the model states for a session with these settings, for the reports.

    Every number is rounded up. The profile, the adversary model, the kind of each bound and
    whether the limits bind the model's indices are part of the report, not of its reader's
    memory.
    """
    report = risk_report(profile, max_checks, max_answers, strict)
    for name in ("failure", "secrecy_stopped", "secrecy_continued"):
        value = report.pop(name, None)
        if value is not None:
            report[name + "_at_most"] = upper(value)
            report[name + "_log2_at_most"] = log2_upper(value)
    report["status_frames"] = "used" if status else "absent in this session"
    if profile.veiled:
        report["visible_and_not_covered"] = (
            "number of blocks, timing, frame sizes, local reports"
            + ("; the receiver's publication count, which shows record boundaries"
               if status else ""))
    return report


def budget(profile, payload_mbit, max_checks, max_answers):
    """Randomness, session size and wire bytes of a profile at full blocks, without loss."""
    from fractions import Fraction
    check_limits(max_checks, max_answers)
    if payload_mbit is not None and payload_mbit < 0:
        raise ValueError("--payload-mbit must not be negative")
    capacity = profile.block - BLOCK_HEADER
    fresh = profile.fresh
    frames = profile.routes + (0 if profile.veiled else 1) + 1 + 1  # shares, header, answer, data
    wire = profile.round_bytes + profile.data_bytes + frames * ENVELOPE
    report = {
        "profile": profile.name,
        "file_bytes_per_round": capacity,
        "secret_random_bytes_per_round": fresh,
        "secret_random_bytes_per_file_byte": upper(Fraction(fresh, capacity), 4),
        "wire_bytes_per_round_with_envelopes": wire,
        "wire_bytes_per_file_byte": upper(Fraction(wire, capacity), 4),
        "preloaded_secret_bytes_per_device": profile.seed,
        "assumes": "full blocks, one confirmed round per block, no loss and no repeats; "
                   "figures are rounded up",
    }
    rate = None if payload_mbit is None else Fraction(str(payload_mbit))
    if rate is not None:
        report["payload_mbit_s"] = payload_mbit
        report["secret_random_mbit_s_needed"] = upper(rate * fresh / capacity, 4)
    if max_checks is not None and max_answers is not None:
        # Honest starts are also bounded by the name space of a session; this cap is on
        # what a session can carry, not on the adversary's budget of presented checks.
        rounds = min(max_checks, max_answers, NAME_SPACE_STARTS)
        report["rounds_per_session_at_most"] = rounds
        report["starts_in_the_name_space_at_most"] = NAME_SPACE_STARTS
        report["file_bytes_per_session_at_most"] = rounds * capacity
        report["file_gib_per_session_at_most"] = upper(Fraction(rounds * capacity, 2 ** 30), 4)
        if rate and rounds:
            seconds = Fraction(rounds * capacity * 8) / (rate * 1000000)
            report["seconds_until_the_session_is_used_up"] = upper(seconds, 4)
            report["sessions_per_day_at_this_rate"] = upper(Fraction(86400) / seconds, 4)
    return report


def free_port(kind):
    sock = socket.socket(socket.AF_INET, kind)
    sock.bind(("127.0.0.1", 0))
    port = sock.getsockname()[1]
    sock.close()
    return port


def spawn(arguments):
    # The child keeps the caller's working directory, so relative routes mean the same thing.
    return subprocess.Popen([sys.executable, "-B", os.path.abspath(__file__)] + arguments,
                            stdout=subprocess.PIPE)


def run_pair(source, out_dir, profile=PILOT_2, routes=None, timeout=2.0, max_checks=None,
             max_answers=None, anchors=False, strict=False, status=True):
    """Provision a session, start a receiver and a sender process, compare the two files."""
    # abspath, not Path.resolve: before Python 3.10 on Windows resolve() leaves a path that
    # does not exist yet relative.
    source, out_dir = Path(os.path.abspath(source)), Path(os.path.abspath(out_dir))
    out_dir.mkdir(parents=True, exist_ok=True)
    if (out_dir / "record-000000.bin").exists():
        raise FileExistsError("output already exists in " + str(out_dir))
    with tempfile.TemporaryDirectory() as folder:
        alice, bob = provision_pair(folder, profile, max_checks, max_answers, anchors, strict,
                                    status)
        if routes is None:
            routes = ["tcp:127.0.0.1:%d" % free_port(socket.SOCK_STREAM),
                      "udp:127.0.0.1:%d" % free_port(socket.SOCK_DGRAM),
                      "dir:" + str(Path(folder) / "route2")][:profile.routes]
        flags = [item for spec in routes for item in ("--route", spec)]

        def anchor_of(path):
            return ["--anchor", str(path.with_suffix(".anchor"))] if anchors else []

        began = time.perf_counter()
        receiver = spawn(["receive", "--store", str(bob), "--out", str(out_dir)] + flags
                         + anchor_of(bob))
        sender = spawn(["send", "--store", str(alice), "--file", str(source),
                        "--timeout", str(timeout)] + flags + anchor_of(alice))
        sent, _ = sender.communicate(timeout=3600)
        got, _ = receiver.communicate(timeout=3600)
        elapsed = time.perf_counter() - began
        reports = [json.loads(text) if text.strip() else {} for text in (sent, got)]
    data = source.read_bytes()
    target = out_dir / "record-000000.bin"
    same = (sender.returncode == 0 and receiver.returncode == 0 and target.exists()
            and target.read_bytes() == data)
    sender_report = reports[0]
    route_bytes = [sender_report.get("bytes_route_%d" % i, 0) for i in range(3)]
    summary = {
        "profile": profile.name, "routes": [spec.split(":")[0] for spec in routes],
        "file_bytes": len(data), "delivered_identical": same,
        "source_sha256": hashlib.sha256(data).hexdigest(),
        "received_sha256": hashlib.sha256(target.read_bytes()).hexdigest() if target.exists()
        else None,
        "frame_bytes": sender_report.get("frame_bytes"),
        "transport_bytes_sender_per_route": route_bytes,
        "transport_bytes_receiver_route_0": reports[1].get("bytes_route_0"),
        "transport_bytes_per_payload_byte": (round((sum(route_bytes)
                                                     + reports[1].get("bytes_route_0", 0))
                                                    / len(data), 3) if data else None),
        "elapsed_seconds": round(elapsed, 4),
        "payload_kbit_s": round(len(data) * 8 / elapsed / 1000, 2) if elapsed else None,
        "model": limits_report(profile, max_checks, max_answers, strict, status),
        "sender": sender_report, "receiver": reports[1]}
    return (0 if same else 1), summary


# Key supply for another device's cipher, in the shape of ETSI GS QKD 014 answers. Handing
# keys out (Alice) and fetching them (Bob) are two operations, chosen by the caller and
# never by what a request happens to contain. Each has three outcomes an operator can tell
# apart: refused, with no one-time key spent; done, with its report handed in full to the
# operating system; committed, with the delivery of the result in full not confirmed. What
# this command knows is what the store did and how many bytes of the report the operating
# system took. It never knows whether the consumer read them: that is the consumer's own
# check. A key is deleted in the step that returns it, so no key is in two answers of one
# store. The process that runs this owns the store: it must not run beside another command
# that changes the same store: send, receive, fill, rollover or another key command. The
# counts a report carries are read before the store is opened, so they are this call's own
# only when one command serves the store at a time (SPEC.md, section 13, "One command at a
# time").

# Exit code: a key step changed the store, or may have, and the delivery of its result in
# full is not confirmed. The whole report may have reached the reader all the same.
COMMITTED = 14
STORE_ERRORS = (OSError, ValueError, RuntimeError, sqlite3.Error)


class Committed(RuntimeError):
    """A key step changed the store, or may have, and its result did not reach the caller.
    `after` is the store as read after the step, or None when it could not be read.
    `returned` says that the step itself had returned: then it is known to be committed."""

    def __init__(self, before, after, reason, returned=False):
        super().__init__(reason)
        self.before, self.after, self.returned = before, after, returned


def describe(exc, report=None):
    """The reason of a failure for the diagnostic line: the kind of the error and its text,
    cut short. If the text holds a key of the report, only the kind is given."""
    text = str(exc)[:300]
    try:
        if report is not None and any(key["key"] in text for key in report["keys"]):
            text = ""
    except Exception:
        text = ""
    return type(exc).__name__ + (": " + text if text else "")


MATERIAL = ("keys_to_send_under", "keys_to_check_with",
            "keys_for_another_cipher_cut_and_waiting", "keys_for_another_cipher_released")


def key_material(seen):
    """The one-time material a key step can spend, as the counts a read-only look gives:
    whole data keys, keys cut and waiting, keys released. Checking a grant spends its
    carrying key and may cut data keys without releasing any key, so the count of released
    keys alone does not show every step that was committed."""
    return tuple(seen[name] for name in MATERIAL)


def key_supply_state(store, role):
    """What a key request must know before the store is opened. A store that cannot serve
    the request is refused here, from a read-only look: nothing is spent and no byte of the
    store changes."""
    seen = peek(store)
    if (seen["profile"] not in ROLLOVER_CODES or seen["control_version"] < CONTROL_VERSION
            or seen["mode"] != "alice-to-bob"):
        raise ValueError("key supply is defined for IC-PILOT-3, IC-PILOT-4, IC-PILOT-5 and IC-PILOT-6, "
                         "in sessions of mode alice-to-bob provisioned by a kit from 5.13")
    if seen["role"] != role:
        raise ValueError("this store is Alice's: it hands keys out (keys --count N) and "
                         "fetches none" if seen["role"] == "alice" else
                         "this store is Bob's: it fetches keys (keys --id ID, keys --answer "
                         "FILE) and hands none out")
    if seen["session_state"] not in ("open", "closed_by_rollover"):
        raise ValueError("this store takes no key step: its session is "
                         + seen["session_state"])
    if seen["keys_loaded_without_rounds"]:
        raise ValueError("this store holds data keys that an earlier kit loaded without "
                         "rounds; this kit takes no step with it")
    return seen


def key_step(store, anchor, before, step):
    """One key step of the device. If it fails, the store itself says what happened. One-
    time material that did not move means that no key was spent, and the error is passed
    on. Material that moved means that the step was committed and its result is lost. A
    store that cannot be read afterwards, for whatever reason, is reported as such and
    never as a refusal."""
    try:
        endpoint = Endpoint(store, anchor)
        try:
            return step(endpoint)
        finally:
            endpoint.close()
    except Exception as exc:
        try:
            after = peek(store)
            moved = key_material(after) != key_material(before)
        except Exception:
            raise Committed(before, None, describe(exc)) from exc
        if moved:
            raise Committed(before, after, describe(exc)) from exc
        raise


def key_report(store, before, pairs, grants=(), missing=()):
    """The report of a key step that has been taken. It must not fail on a second look at
    the store: the keys it carries have already left it."""
    try:
        seen = peek(store)
    except Exception:
        seen = None
    released = before["keys_for_another_cipher_released"]
    report = {"keys": [{"key_ID": identifier, "key": base64.b64encode(value).decode("ascii")}
                       for identifier, value in pairs],
              "key_size_bits": 8 * 32,
              # The count of keys this store released in answers, before and after this
              # step; kits from 5.14 keep it. `reserve` shows the same count. A count
              # ahead of the last complete answer an operator holds proves that keys were
              # spent since. It does not say whether a reader took any of them, nor which
              # keys they were. The count before the step is read before the store is
              # opened: it is this call's own when one command serves the store at a time.
              "keys_released_before": released,
              "keys_released_after": released + len(pairs),
              # False only when no one-time key of the store was spent by this step.
              "store_changed": (bool(pairs) or seen is None
                                or key_material(seen) != key_material(before)),
              "reserve": seen}
    if pairs and grants:
        # What the other side needs, and nothing secret: identifiers and grants.
        report["for_the_other_side"] = {"key_IDs": [identifier for identifier, _ in pairs],
                                        "grants": [frame.hex() for frame in grants]}
        report["next_step"] = ("give `for_the_other_side` (--for-other writes it to a file), "
                               "and never the keys, to the other side: keys --answer FILE, "
                               "or keys --id ID --grant HEX")
    if missing:
        report["not_available"] = list(missing)
    return report


def after_step(store, before, build):
    """Build the report of a step that has returned. Whatever goes wrong here goes wrong
    after the commit, and is reported as that: the step is known to be committed, whether
    or not the store can be read once more."""
    try:
        return build()
    except Exception as exc:
        try:
            after = peek(store)
            key_material(after)
        except Exception:
            after = None
        raise Committed(before, after, describe(exc), returned=True) from exc


def hand_out_keys(store, count, anchor=None):
    """Alice's side: hand out `count` fresh keys with their identifiers and the grants that
    let the other side cut the same keys. Returns the exit code and the report: 0 when all
    `count` keys were handed out, 7 when the store had fewer.

    Refused before the store is opened, with nothing changed: a count that is not a
    positive integer, Bob's store, a session that supplies no keys."""
    if isinstance(count, bool) or not isinstance(count, int) or count < 1:
        raise ValueError("the number of keys to hand out is a positive integer")
    before = key_supply_state(store, "alice")
    result = key_step(store, anchor, before, lambda endpoint: endpoint.issue_keys(count))

    def build():
        pairs, grants = result
        return (0 if len(pairs) == count else 7), key_report(store, before, pairs, grants)

    return after_step(store, before, build)


def fetch_keys(store, identifiers, grants=(), anchor=None):
    """Bob's side: the keys the other side handed out under `identifiers`; `grants` are the
    grants that came with them, as hex strings. A grant is checked by its one-time tag, so
    any channel may carry it; the check spends the key that carried the grant. Returns the
    exit code and the report: 0 when every identifier gave its key, 7 when some did not
    (`not_available`).

    Refused before the store is opened, with nothing changed: a request without an
    identifier, a grant that is not a data frame of the profile, Alice's store, a session
    that supplies no keys. A request in which no identifier names a key of this session is
    answered from a read-only look: the store is not opened and no grant is checked. Names
    start again at 8 in every session, so a grant of another session would be, here, a
    frame with a wrong tag under a name this session may hold a key for, and its check
    would spend that key. This keeps an old answer file from costing keys by mistake; one
    who makes up frames can always spend the keys they name.

    Identifiers are not authenticated. A grant names data keys, and every key of a granted
    data key can be fetched: an identifier changed on the way to another key of the same
    data key returns that other key. The report names the identifier of every key it
    returns; the consuming devices compare identifiers before they use a key."""
    identifiers = list(identifiers or ())
    if not identifiers or not all(isinstance(item, str) for item in identifiers):
        raise ValueError("a fetch names at least one key identifier (--id ID, or key_IDs "
                         "of --answer FILE)")
    try:
        frames = [bytes.fromhex(grant) for grant in grants or ()]
    except (TypeError, ValueError):
        raise ValueError("a grant is a hex string") from None
    before = key_supply_state(store, "bob")
    size = PROFILES[before["profile"]].data_bytes
    if any(len(frame) != size or int.from_bytes(frame[:4], "big") < FIRST_ROOT
           for frame in frames):
        raise ValueError("a grant of this profile is a data frame of %d bytes" % size)
    mine = before["session"] + "-"
    if not any(KEY_ID.fullmatch(item) and item.startswith(mine) for item in identifiers):
        return 7, key_report(store, before, [], missing=identifiers)
    values = key_step(store, anchor, before,
                      lambda endpoint: endpoint.keys_by_id(identifiers, frames))

    def build():
        pairs = [(identifier, value) for identifier, value in zip(identifiers, values)
                 if value is not None]
        missing = [identifier for identifier, value in zip(identifiers, values)
                   if value is None]
        return (7 if missing else 0), key_report(store, before, pairs, missing=missing)

    return after_step(store, before, build)


def write_for_other(handle, content):
    """Write what the other side needs — identifiers and grants, nothing secret — and force
    it to the disk."""
    json.dump(content, handle, indent=2)
    handle.flush()
    os.fsync(handle.fileno())


class OutputFailed(OSError):
    """Writing a report failed. `written` is what this process knows about the bytes of the
    report that left it: 0 when the very first byte was refused, so that none left; a
    positive number when write calls that returned had taken that many bytes before the
    failure, and more may have left in the call that failed; None when nothing is known.
    `total` is the length of the report."""

    def __init__(self, written, total, reason):
        super().__init__(reason)
        self.written, self.total = written, total


def hush(stream):
    """Point a standard stream that has failed at the null device, so that the interpreter
    does not fail on it once more on its way out and replace the exit code of the command."""
    try:
        target = stream.fileno()
        null = os.open(os.devnull, os.O_WRONLY)
        try:
            os.dup2(null, target)
        finally:
            os.close(null)
    except Exception:
        pass


REPORT_CHUNK = 4096
OUTPUT_PATIENCE = 30.0     # seconds to wait for an output that says "not now"


def descriptor_writer(descriptor):
    """Bytes to a descriptor of the operating system, with no buffer of this program in
    between. An output that is not ready yet (a descriptor its owner made non-blocking) is
    waited for; it is not a failure."""
    def write(chunk):
        waited = 0.0
        while True:
            try:
                return os.write(descriptor, chunk)
            except BlockingIOError:
                if waited >= OUTPUT_PATIENCE:
                    raise
                try:
                    select.select([], [descriptor], [], 0.25)
                except (OSError, ValueError):
                    time.sleep(0.05)
                waited += 0.25
    return write


def emit_report(report, write=None):
    """Write a report to standard output as one JSON document, in ASCII with line feeds,
    and keep count of what the operating system took. `write(chunk)` hands bytes over and
    returns how many were taken; by default it writes to the descriptor of standard output.
    Returns the length of the report.

    The first byte goes alone. A write of one byte is taken or refused as a whole, so a
    failure there, or before it, means that no byte of the report left this process. After
    the first byte a failed call may have passed on a part of its chunk: from then on the
    count is a lower bound, and how much of the report left is not known.

    Returning without an error means that the operating system took every byte. It does
    not mean that the consumer read them."""
    written, total, own = 0, None, write is None
    try:
        data = (json.dumps(report, ensure_ascii=True, indent=2) + "\n").encode("ascii")
        total = len(data)
        if own:
            sys.stdout.flush()
            write = descriptor_writer(sys.stdout.fileno())
        while written < total:
            size = 1 if written == 0 else REPORT_CHUNK
            taken = write(data[written:written + size])
            if not isinstance(taken, int) or taken < 1:
                raise OSError("standard output took no byte")
            written += taken
        return total
    except Exception as exc:
        if own:
            hush(sys.stdout)
        raise OutputFailed(written, total, describe(exc, report)) from exc


def warn_committed(**fields):
    """One JSON line on standard error: the store changed, or may have, and the delivery
    of the result in full is not confirmed. The line goes to the descriptor itself, so that
    nothing of it is left in a
    buffer for the interpreter to fail on at its exit. A diagnostic channel that fails does
    not raise: the exit code of the command must not depend on it."""
    try:
        text = json.dumps(fields, ensure_ascii=True) + "\n"
        sys.stderr.flush()
        try:
            descriptor = sys.stderr.fileno()
        except Exception:
            sys.stderr.write(text)
            sys.stderr.flush()
            return
        data, written = text.encode("ascii"), 0
        write = descriptor_writer(descriptor)
        while written < len(data):
            taken = write(data[written:])
            if not isinstance(taken, int) or taken < 1:
                raise OSError("standard error took no byte")
            written += taken
    except Exception:
        hush(sys.stderr)


def tell(warn, **fields):
    """Give the diagnostic line to `warn`. Whatever `warn` does, the caller goes on."""
    try:
        warn(**fields)
    except Exception:
        pass


RULE = ("a consumer uses a key only from a complete JSON document, after code 0 or 7, or "
        "after code 14 with the state delivered_on_standard_output_only")

LOST = ("the step was committed and no byte of its report left this process. The keys it "
        "released are spent, and this command gave them to nobody; one-time keys it spent "
        "are spent. This store never returns the same keys again: a repeated hand-out "
        "returns other keys, a repeated fetch of the same identifiers returns "
        "not_available. Use no key of this step on either side. After a fetch the same "
        "keys are still with the consumer of the side that handed them out: discard them "
        "there. After a hand-out the other side may still be able to fetch them by their "
        "identifiers, if their data key was granted earlier: do not fetch them")

UNKNOWN = ("the step was committed and writing its report failed after output had begun, "
           "or at a point this command cannot place: a part of the report or all of it, "
           "whole keys included, may have reached the reader of standard output, and this "
           "command does not know how much. Use no key of this step: " + RULE + ". The "
           "consumer on this side discards every key it took from this output; the "
           "consumer on the other side discards the keys of `key_IDs`, and the other side "
           "does not fetch them. This store never returns the same keys again: a repeated "
           "hand-out returns other keys, a repeated fetch of the same identifiers returns "
           "not_available")

FILE_ONLY = ("the operating system took the whole report, as after code 0, and the keys "
             "of the report are used as after code 0. The file for the other side was "
             "not written, and is removed if it can be: take `for_the_other_side` from "
             "the report")

UNSETTLED = ("the step failed and a read of the store failed too: whether the step was "
             "committed is not established. Look at `reserve` before any further request "
             "and compare it with `counts_before`. If no count moved, nothing was spent "
             "and the request may be repeated. A count that moved is one-time material "
             "that was spent and given to nobody")


def names_of(report):
    """The identifiers of the keys of a report. Identifiers are public: they are what the
    other side is given anyway."""
    try:
        return [key["key_ID"] for key in report["keys"]]
    except Exception:
        return None


def deliver_keys(step, for_other=None, emit=emit_report, warn=warn_committed):
    """Run a key request and deliver its result. Returns the exit code.

    The order is what makes the outcomes distinct. First everything that can be refused is
    refused, before the store is opened: the request, the store (in `step`), and the file
    for the other side, which is created here, empty, so that an existing or unwritable path
    is found now. Then the device step. Then the keys go to standard output, the only place
    they are ever written. Last, the public part goes to the file.

      2   refused, or failed before the step was committed: no one-time key was spent
          (raised). The refusals named above change no byte of the store.
      0   every key asked for is in the report, and the operating system took every byte
          of the report. Whether the consumer read it this command does not know.
      7   fewer keys than asked were available; those in the report were written as for
          code 0. On the fetching side the keys that carried the checked grants are spent
          all the same.
      14  the step was committed, or may have been, and the delivery of its result in full
          is not confirmed: the report, or the file for the other side. The whole report
          may have reached the reader all the same. One JSON line on standard error gives
          the state; the code is 14 whether or not that line could be written.
          `committed_not_delivered`: the step is committed and no byte of a report left
          this process.
          `committed_delivery_unknown`: writing the report failed after output had begun,
          or was interrupted; a part of it or all of it, whole keys included, may have
          reached the reader. No key of the step is to be used; `key_IDs` names them for
          both sides.
          `delivered_on_standard_output_only`: the operating system took the whole report
          and the file was not written; `for_the_other_side` of the report holds what the
          file would, and the keys are used as after code 0.
          `store_unreadable_after_step`: the step failed and a read of the store failed
          too, so that whether it was committed is not established; look at `reserve`
          before any further request.

    The rule for a consumer: it uses a key only from a report it has parsed as one complete
    JSON document, after code 0 or 7, or after code 14 with the state
    `delivered_on_standard_output_only`. After a code 14 whose line is not at hand, and
    after code 0 or 7 without a complete report, no key of the request is used either;
    SPEC.md, section 13, says what each side then does.

    Every line carries `state`, `keys_released_before`, `keys_released_after`,
    `report_bytes_written`, `report_bytes`, `key_IDs`, `reason` and `meaning`; a value this
    command does not know is null. No line carries a key.

    A process that is killed or interrupted during the step returns none of these codes.
    The store then tells what was spent: `reserve` shows `keys_for_another_cipher_released`,
    and every report carries that count before and after its step. The count does not tell
    what was delivered, nor which keys: SPEC.md, section 13, says what the two sides do
    with what they have."""
    handle = None if for_other is None else Path(for_other).open("x", encoding="utf-8")
    kept = False
    try:
        try:
            code, report = step()
        except Committed as lost:
            before = lost.before["keys_for_another_cipher_released"]
            if lost.returned or lost.after is not None:
                after = (None if lost.after is None
                         else lost.after["keys_for_another_cipher_released"])
                tell(warn, state="committed_not_delivered", keys_released_before=before,
                     keys_released_after=after, report_bytes_written=0, report_bytes=None,
                     key_IDs=None, reason=str(lost), meaning=LOST)
            else:
                tell(warn, state="store_unreadable_after_step", keys_released_before=before,
                     keys_released_after=None, report_bytes_written=0, report_bytes=None,
                     key_IDs=None, counts_before=dict(zip(MATERIAL, key_material(lost.before))),
                     reason=str(lost), meaning=UNSETTLED)
            return COMMITTED
        public = report.get("for_the_other_side")
        try:
            size = emit(report)
        except (Exception, KeyboardInterrupt) as exc:
            if not report.get("store_changed", True):
                raise
            # Only a failure known to have come before the first byte is "not delivered".
            written = getattr(exc, "written", None)
            nothing_left = isinstance(written, int) and written == 0
            tell(warn, state=("committed_not_delivered" if nothing_left
                              else "committed_delivery_unknown"),
                 keys_released_before=report.get("keys_released_before"),
                 keys_released_after=report.get("keys_released_after"),
                 report_bytes_written=written, report_bytes=getattr(exc, "total", None),
                 key_IDs=names_of(report), reason=describe(exc, report),
                 meaning=(LOST if nothing_left else UNKNOWN))
            return COMMITTED
        if handle is not None and public is not None:
            try:
                write_for_other(handle, public)
                handle.close()
                kept = True
            except Exception as exc:
                tell(warn, state="delivered_on_standard_output_only",
                     keys_released_before=report.get("keys_released_before"),
                     keys_released_after=report.get("keys_released_after"),
                     report_bytes_written=size, report_bytes=size,
                     key_IDs=names_of(report), reason=describe(exc, report),
                     meaning=FILE_ONLY)
                return COMMITTED
        return code
    finally:
        # A file that was reserved and not filled is removed, if it can be. Closing it and
        # removing it are tried separately: a close that fails must not keep the file.
        if handle is not None and not kept:
            try:
                handle.close()
            except Exception:
                pass
            try:
                Path(for_other).unlink()
            except Exception:
                pass


ROLLOVER_RULE = ("the pads of whole unused one-time data keys of this session are cut into "
                 "three pieces that share no byte: the secret of the next session, the key "
                 "of the receipt and its one-time masks; what is left of the keys is deleted, "
                 "and this session is closed. Alice hands the keys out, Bob takes them. The "
                 "ticket is a control block sealed under one more data key: it names the "
                 "profile, the issuer, this session, the next one and the keys, and the "
                 "device seals blocks of that kind only in a rollover. The receipt is "
                 "Toeplitz tags over the fields of the transition and the whole new secret "
                 "under the receipt key, added to the masks. Alice's new store opens only "
                 "with it. Her old session stays closed: a ticket that did not get through "
                 "is sealed again under her next whole key (rollover --again). ")
ROLLOVER_THEOREM = ("Lean (Rollover.%s), for a model of these rules: the first session ends "
                    "when the receiver has opened the ticket; the keys of the next session "
                    "are those with the smallest names among the keys that Alice's device "
                    "holds unused by its own ledger; the adversary sees the receipt and, "
                    "before it is issued, may name %d values, and if he names it anything may "
                    "happen; otherwise, if the receiver holds his copies, the second session "
                    "starts from the secret cut as this bench cuts its bytes. The "
                    "probability of any verdict on one pair of streams exceeds that on "
                    "another pair by at most (60r + 10q + 19r2 + 3q2 + 1)/2^%d, where r, q "
                    "bound the strategy in the first session and r2, q2 in the second; a "
                    "forged ticket, copies of a key that differ and a guessed receipt are "
                    "inside this bound. For any number of sessions the bounds add "
                    "(Rollover.sessions_tilt): 60r + 10q + 1 for every session that rolls "
                    "over, 19r + 3q for the last one. ")
ROLLOVER_NAMES = {"IC-PILOT-3": "pilot3_rollover", "IC-PILOT-4": "pilot3_rollover",
                  "IC-PILOT-5": "pilot5_rollover", "IC-PILOT-6": "pilot5_rollover"}
# The statement above compares two streams. How often something forged is accepted anywhere
# in the chain is a separate statement of the model.
ROLLOVER_BAD = ("Forgery has its own bound (ChainBad.%s): the probability that in one of two "
                "sessions the receiver accepts a round, a data frame or a ticket the "
                "adversary made, an early confirmation matches, the copies of a key differ "
                "or the receipt is named before it is issued is at most "
                "(60r + 10q + 11r2 + 2q2 + 1)/2^%d; for a chain it is the sum of "
                "60r + 10q + 1 for every session that rolls over and 11r + 2q for the last "
                "one (ChainBad.chain_bad). ")
BAD_NAMES = {"IC-PILOT-3": "pilot3_chain_bad", "IC-PILOT-4": "pilot3_chain_bad",
             "IC-PILOT-5": "pilot5_chain_bad", "IC-PILOT-6": "pilot5_chain_bad"}
ROLLOVER_LIMITS = ("Not a theorem: that this Python code implements that model; tests and "
                   "Lean-computed vectors check the names of the keys, the byte cut and the "
                   "receipt. Readings of the model that are arguments, not lemmas: the text "
                   "of a ticket depends on the run, and the model holds it as streams that "
                   "contain every possible ticket block with a strategy that asks for the "
                   "one that fits; the next session gets the log of this one without what "
                   "the adversary read in flight, unless the strategy wrote it to the log")


def rollover_note(profile):
    return (ROLLOVER_RULE + ROLLOVER_THEOREM % (ROLLOVER_NAMES[profile.name], RECEIPT_ATTEMPTS,
                                                8 * profile.tag)
            + ROLLOVER_BAD % (BAD_NAMES[profile.name], 8 * profile.tag) + ROLLOVER_LIMITS)
TICKET_KIND, RECEIPT_KIND = "IC-PILOT rollover ticket", "IC-PILOT rollover receipt"
CODES = {"handed_out": 0, "taken": 0, "opened": 0, "abandoned": 0,
         "needs_new_provisioning": 11, "waiting_for_receipt": 12, "ticket_refused": 13}
# 1 was kit 5.11, whose receipt covered only the data-hash key; 2 was kit 5.12, whose receipt
# was masked with the tag masks of the named keys.
DOCUMENT_VERSION = 3
NEXT_STEP = {
    "handed_out": "carry this report (the ticket) to the other side and run rollover --ticket "
                  "there; open the new store with its report (the receipt): rollover --store "
                  "NEW --receipt FILE. If the ticket does not get through, seal it again: "
                  "rollover --store OLD --again",
    "taken": "carry this report (the receipt) to the other side; this new store is open",
    "opened": "the new session is open",
    "waiting_for_receipt": "the receipt was not accepted; give the right receipt",
    "ticket_refused": "this session stays open. On the issuer's old store seal the ticket "
                      "again (rollover --again) and bring its new report here; if a key the "
                      "ticket names is missing here, no ticket for it will pass: give the "
                      "stores up (rollover --abandon) and provision a new pair independently",
    "needs_new_provisioning": "the rollover cannot complete: give the stores up (rollover "
                              "--abandon) and provision a new pair independently",
    "abandoned": "provision a new pair independently"}


def _document(endpoint, result):
    """The service document of a transition: the ticket of the issuer, the receipt of the
    taker. Everything in it is public; what it proves comes from its one-time tag."""
    identifiers = result["identifiers"]
    common = {"version": DOCUMENT_VERSION, "profile": endpoint.profile.name,
              "side": endpoint.role,
              "from_session": endpoint.session.hex(),
              "session": result["new_session"].hex(), "key_IDs": identifiers,
              "ticket_sha256": result["digest"].hex()}
    if result["role"] == "issuer":
        return dict(common, document=TICKET_KIND, frame=result["document"].hex())
    return dict(common, document=RECEIPT_KIND, tag=result["document"].hex())


def rollover(store, new_store, ticket=None, anchor=None, new_anchor=None, again=False):
    """Start the next session from this session's own unused keys, or finish one.

    Without `ticket` this side is the issuer: its report holds the ticket, and its new store
    opens with `open_next` and the other side's receipt. With `ticket` this side is the taker:
    its report holds the receipt. Run again with the same arguments after a failure or a
    restart, the command finishes the same transition and prints the same document. With
    `again` the issuer seals the ticket of its transition once more, under its next whole
    key. The new store keeps the profile, role, mode, limits, counting and anchor policy of
    the old one.
    Exit codes: 0 done, 7 too few whole keys (nothing spent), 13 the ticket was not accepted
    and this session stays open, 11 the transition cannot complete (see `next_step`).
    """
    endpoint = Endpoint(store, anchor)
    try:
        profile = endpoint.profile
        if ticket is None:
            result = endpoint.hand_over(new_store, new_anchor, again)
            if result is None:
                return 7, {"state": "not_enough_keys",
                           "outcome": "not enough whole unused data keys for the "
                                      + ("ticket" if again else "next session and its ticket")
                                      + "; nothing was spent",
                           "profile": profile.name,
                           "keys_needed": 1 if again else -(-profile.seed // profile.block) + 1,
                           "reserve": peek(store)}
        else:
            if (ticket.get("document") != TICKET_KIND
                    or ticket.get("version") != DOCUMENT_VERSION
                    or ticket.get("profile") != profile.name
                    or ticket.get("from_session") != endpoint.session.hex()
                    or ticket.get("side") == endpoint.role):
                raise ValueError("the ticket is not the other side's ticket for this session, "
                                 "profile and version")
            try:
                frame = bytes.fromhex(ticket.get("frame", ""))
            except (TypeError, ValueError):
                raise ValueError("the ticket has no frame") from None
            result = endpoint.take_over(frame, new_store, new_anchor)
        if result["state"] == "ticket_refused":
            report = {"state": result["state"], "reason": result["reason"],
                      "another_ticket_may_pass": not result["final"],
                      "outcome": "the ticket was not accepted; only the key that carried it "
                                 "was spent, and this session stays open",
                      "profile": profile.name}
        else:
            report = _document(endpoint, result)
            report.update({"state": result["state"], "store": str(store),
                           "new_store": result["new_store"],
                           "new_anchor": result["new_anchor"],
                           "anchor_required": result["new_anchor"] is not None,
                           "rollover_depth": result["depth"],
                           "old_session": "closed", "model": rollover_note(profile)})
            if result["state"] == "needs_new_provisioning":
                report["outcome"] = ("the old session is closed and its keys are spent, but "
                                     "the new store is missing or given up: provision a new "
                                     "pair independently")
    finally:
        endpoint.close()
    report["reserve"] = peek(store)
    report["next_step"] = NEXT_STEP[report["state"]]
    return CODES[report["state"]], report


def open_next(store, receipt, anchor=None):
    """Open the new store of the issuer with the taker's receipt. The receipt is checked by
    its tag, so any channel may carry it. Exit codes: 0 opened, 12 not accepted and checks
    left, 11 no checks left (the store is abandoned)."""
    endpoint = Endpoint(store, anchor)
    try:
        if (receipt.get("document") != RECEIPT_KIND
                or receipt.get("version") != DOCUMENT_VERSION
                or receipt.get("profile") != endpoint.profile.name
                or receipt.get("session") != endpoint.session.hex()
                or receipt.get("side") == endpoint.role):
            raise ValueError("the receipt is not the other side's receipt for this session, "
                             "profile and version")
        try:
            fields = [bytes.fromhex(receipt.get(name, "")) for name in ("tag", "from_session")]
        except (TypeError, ValueError):
            raise ValueError("the receipt is malformed") from None
        result = endpoint.open_with_receipt(*fields)
        report = {"state": result["state"], "profile": endpoint.profile.name,
                  "session": endpoint.session.hex(),
                  "receipt_checks_left": result.get("attempts_left")}
        if "reason" in result:
            report["reason"] = result["reason"]
    finally:
        endpoint.close()
    report["reserve"] = peek(store)
    report["next_step"] = NEXT_STEP[report["state"]]
    return CODES[report["state"]], report


def abandon(store, anchor=None):
    """Give a store up for good; a new pair is then provisioned independently."""
    endpoint = Endpoint(store, anchor)
    try:
        endpoint.abandon()
    finally:
        endpoint.close()
    return 0, {"state": "abandoned", "reserve": peek(store),
               "outcome": "this store takes no further step",
               "next_step": NEXT_STEP["abandoned"]}


def pool_report(path, profile, add_bytes=None, add_from=None):
    """Fill or inspect an entropy pool: secret random bytes kept for later rounds."""
    pool = EntropyPool(path)
    try:
        if add_from is not None:
            pool.add(Path(add_from).read_bytes())
        if add_bytes:
            # The operating system's generator stands in for the site's own source.
            pool.add(secrets.token_bytes(add_bytes))
        left = pool.left()
    finally:
        pool.close()
    return 0, {"bytes_left": left, "profile": profile.name,
               "bytes_per_round": profile.fresh, "rounds_covered": left // profile.fresh,
               "rule": "a byte leaves the pool before it is used and is never used twice; "
                       "a round is not started on a pool that cannot cover it"}


def demo(out_dir, rounds=6):
    """Fill a reserve over three routes, then deliver records over one route.

    The scenario for a meeting: two gateways agree keys while three separate routes are up;
    later one channel is left, a record goes over it, the sender restarts in the middle, the
    reserve gauge goes down, and a record the reserve cannot cover is not begun.
    """
    out_dir = Path(os.path.abspath(out_dir))
    out_dir.mkdir(parents=True, exist_ok=True)
    if any(out_dir.iterdir()):
        raise FileExistsError("the demonstration needs an empty directory: " + str(out_dir))
    published = out_dir / "published"
    published.mkdir()
    alice, bob = provision_pair(out_dir / "stores", PILOT_3, max_checks=1000, max_answers=1000,
                                strict=True, status=False)
    capacity = peek(alice)["file_bytes_per_key"]
    steps = []

    def note(step, expected, **facts):
        steps.append(dict(step=step, as_expected=bool(expected), **facts))

    def finish(process):
        text, _ = process.communicate(timeout=600)
        return process.returncode, (json.loads(text) if text.strip() else {})

    def content(size, salt):
        return bytes((31 * i + salt) % 256 for i in range(size))

    three = ["tcp:127.0.0.1:%d" % free_port(socket.SOCK_STREAM),
             "udp:127.0.0.1:%d" % free_port(socket.SOCK_DGRAM),
             "dir:" + str(out_dir / "route-2")]
    three = [item for spec in three for item in ("--route", spec)]
    one = ["--route", "dir:" + str(out_dir / "single-channel")]

    # 1. Three separate routes are up. No data moves: the gateways only agree keys.
    receiver = spawn(["receive", "--store", str(bob), "--out", str(published),
                      "--rounds", str(rounds)] + three)
    code, sent = finish(spawn(["fill", "--store", str(alice), "--rounds", str(rounds)] + three))
    got_code, _ = finish(receiver)
    held = peek(alice)["keys_to_send_under"]
    note("reserve filled over three routes", (code, got_code, held) == (0, 0, rounds),
         rounds_confirmed=sent.get("rounds_confirmed"), one_time_keys=held,
         file_bytes_covered=held * capacity)

    # 2. One channel is left. A record of four blocks goes over it; the sender is stopped
    #    after the first block and started again.
    first = out_dir / "record-one.bin"
    first.write_bytes(content(3 * capacity + 400, 7))
    receiver = spawn(["receive", "--store", str(bob), "--out", str(published), "--idle", "30"]
                     + one)
    stopped, _ = finish(spawn(["send", "--store", str(alice), "--file", str(first),
                               "--stop-after", "1"] + one))
    code, sent = finish(spawn(["send", "--store", str(alice), "--file", str(first)] + one))
    got_code, got = finish(receiver)
    target = published / "record-000000.bin"
    same = target.exists() and target.read_bytes() == first.read_bytes()
    held = peek(alice)["keys_to_send_under"]
    note("record delivered over one route, sender restarted after the first block",
         (stopped, code, got_code, same, held, sent.get("rounds_started", 0))
         == (75, 0, 0, True, rounds - 4, 0),
         file_bytes=first.stat().st_size, delivered_identical=same,
         rounds_started_in_this_phase=sent.get("rounds_started", 0),
         frames_from_the_receiver=got.get("bytes_route_0", 0), one_time_keys_left=held)

    # 3. A record the reserve cannot cover is not begun, and nothing is spent on it.
    second = out_dir / "record-two.bin"
    second.write_bytes(content((held + 1) * capacity, 11))
    code, sent = finish(spawn(["send", "--store", str(alice), "--file", str(second)] + one))
    note("record larger than the reserve refused before anything was sent",
         (code, peek(alice)["keys_to_send_under"]) == (7, held),
         exit_code=code, reason=sent.get("outcome"),
         one_time_keys_left=peek(alice)["keys_to_send_under"])

    # 4. A record that fits still goes, and the reserve is then empty.
    third = out_dir / "record-three.bin"
    third.write_bytes(content(held * capacity - 100, 13))
    receiver = spawn(["receive", "--store", str(bob), "--out", str(published), "--idle", "30"]
                     + one)
    code, sent = finish(spawn(["send", "--store", str(alice), "--file", str(third)] + one))
    got_code, _ = finish(receiver)
    target = published / "record-000001.bin"
    same = target.exists() and target.read_bytes() == third.read_bytes()
    left = peek(alice)["keys_to_send_under"]
    note("record that fits the reserve delivered; the reserve is used up",
         (code, got_code, same, left) == (0, 0, True, 0),
         file_bytes=third.stat().st_size, delivered_identical=same, one_time_keys_left=left)
    passed = all(step["as_expected"] for step in steps)
    return (0 if passed else 1), {
        "passed": passed, "profile": PILOT_3.name, "steps": steps,
        "reads": "the three routes were used only in step 1; steps 2 to 4 used one channel",
        "model": limits_report(PILOT_3, 1000, 1000, strict=True, status=False)}


def main():
    parser = argparse.ArgumentParser(description="Two-process IC pilot with two or three routes")
    commands = parser.add_subparsers(dest="command", required=True)
    pair = commands.add_parser("run", help="provision, start both processes, compare files")
    pair.add_argument("--file", type=Path, required=True)
    pair.add_argument("--out", type=Path, required=True)
    pair.add_argument("--profile", choices=sorted(PROFILES), default=PILOT_3.name)
    pair.add_argument("--route", action="append", help="one per route (two or three), default TCP, UDP and optional directory")
    setup = commands.add_parser("provision", help="create alice.sqlite and bob.sqlite")
    setup.add_argument("folder", type=Path)
    setup.add_argument("--profile", choices=sorted(PROFILES), default=PILOT_3.name)
    setup.add_argument("--reserve-blocks", type=int, default=0,
                       help="run this many rounds between the two stores at once, where no "
                            "route leaves this process, and keep their data keys")
    for command in (pair, setup):
        command.add_argument("--max-checks", type=int,
                             help="round sets the receiver may ever check in this session")
        command.add_argument("--max-answers", type=int,
                             help="confirmations the sender may ever compare in this session")
        command.add_argument("--strict-count", action="store_true",
                             help="count every complete round set and every confirmation "
                                  "frame given to a device; only then do the limits bound "
                                  "the indices r and q of the model")
        command.add_argument("--no-status", action="store_true",
                             help="a session whose receiver sends no publication count")
        command.add_argument("--anchors", action="store_true",
                             help="a counter file beside each store; such a store opens "
                                  "only together with it (--anchor)")
    plan = commands.add_parser("budget", help="randomness, session size and wire bytes")
    plan.add_argument("--profile", choices=sorted(PROFILES), default=PILOT_3.name)
    plan.add_argument("--payload-mbit", type=float, help="file bits per second, in Mbit/s")
    plan.add_argument("--max-checks", type=int)
    plan.add_argument("--max-answers", type=int)
    gauge = commands.add_parser("reserve", help="what a store still holds; spends nothing")
    gauge.add_argument("--store", type=Path, required=True)
    supply = commands.add_parser("keys", help="hand agreed keys to another device's cipher")
    supply.add_argument("--store", type=Path, required=True)
    supply.add_argument("--count", type=int, help="hand out this many fresh 256-bit keys")
    supply.add_argument("--id", action="append",
                        help="fetch the key the other side handed out under this identifier")
    supply.add_argument("--grant", action="append",
                        help="a grant of the other side's report, as hex; checked before the "
                             "keys are fetched")
    supply.add_argument("--answer", type=Path,
                        help="`for_the_other_side` of the other side's report: its grants "
                             "are checked, and without --id every key it names is fetched")
    supply.add_argument("--for-other", type=Path,
                        help="with --count: write what the other side needs, identifiers "
                             "and grants without the keys, to this new file")
    supply.add_argument("--anchor", type=Path, help="counter file of this store")
    roll = commands.add_parser("rollover",
                               help="start the next session from this one's unused keys")
    roll.add_argument("--store", type=Path, required=True)
    roll.add_argument("--new", type=Path, help="store of the next session")
    roll.add_argument("--ticket", type=Path,
                      help="report of the other side's rollover; omit on the side that "
                           "sends under the data keys")
    roll.add_argument("--receipt", type=Path,
                      help="report of the other side's rollover made with the ticket; "
                           "opens --store, the new store of the side that handed the keys "
                           "out")
    roll.add_argument("--abandon", action="store_true",
                      help="give --store up for good before a new pair is provisioned")
    roll.add_argument("--again", action="store_true",
                      help="on the old store of the side that handed the keys out: seal the "
                           "ticket of its rollover once more, under its next whole key")
    roll.add_argument("--anchor", type=Path, help="counter file of this store")
    roll.add_argument("--new-anchor", type=Path, help="counter file for the new store")
    drops = commands.add_parser("pool", help="fill or inspect an entropy pool")
    drops.add_argument("--file", type=Path, required=True)
    drops.add_argument("--add-bytes", type=int,
                       help="add this many bytes from the operating system's generator")
    drops.add_argument("--add-from", type=Path,
                       help="add the bytes of this file, produced by the site's source")
    drops.add_argument("--profile", choices=sorted(PROFILES), default=PILOT_3.name)
    show = commands.add_parser("demo", help="fill a reserve, then send over one route")
    show.add_argument("--out", type=Path, required=True)
    filler = commands.add_parser("fill", help="run rounds and keep their data keys")
    filler.add_argument("--store", type=Path, required=True)
    filler.add_argument("--route", action="append", required=True)
    filler.add_argument("--rounds", type=int, required=True)
    filler.add_argument("--pool", type=Path,
                        help="entropy pool: the only source of round randomness")
    filler.add_argument("--timeout", type=float, default=2.0)
    filler.add_argument("--retries", type=int, default=16)
    filler.add_argument("--anchor", type=Path, help="counter file of this store")
    sender = commands.add_parser("send")
    sender.add_argument("--store", type=Path, required=True)
    sender.add_argument("--file", type=Path, required=True)
    sender.add_argument("--route", action="append", required=True,
                        help="all profile routes, or one to spend the reserve without rounds")
    sender.add_argument("--reserve-only", action="store_true",
                        help="start no round: use only the data keys already in the store")
    sender.add_argument("--timeout", type=float, default=2.0)
    sender.add_argument("--retries", type=int, default=16)
    sender.add_argument("--linger", type=float, default=10.0)
    sender.add_argument("--repeats", type=int, default=3,
                        help="extra passes of the sealed frames in a session without status")
    sender.add_argument("--stop-after", type=int, help="test hook: exit after N blocks")
    sender.add_argument("--stop-awaiting", type=int,
                        help="test hook: exit right after starting round N, before its answer")
    sender.add_argument("--anchor", type=Path, help="counter file of this store")
    sender.add_argument("--pool", type=Path,
                        help="entropy pool: the only source of round randomness")
    receiver = commands.add_parser("receive")
    receiver.add_argument("--store", type=Path, required=True)
    receiver.add_argument("--out", type=Path, required=True)
    receiver.add_argument("--route", action="append", required=True)
    receiver.add_argument("--records", type=int, default=1)
    receiver.add_argument("--rounds", type=int,
                          help="serve a fill: answer attempts until N are accepted")
    receiver.add_argument("--idle", type=float, default=30.0)
    receiver.add_argument("--hold", type=float, default=2.0)
    receiver.add_argument("--stop-after", type=int, help="test hook: exit after N blocks")
    receiver.add_argument("--anchor", type=Path, help="counter file of this store")
    args = parser.parse_args()
    try:
        check_limits(getattr(args, "max_checks", None), getattr(args, "max_answers", None),
                     stored=args.command != "budget")
    except ValueError as error:
        parser.error(str(error))
    try:
        if args.command == "provision":
            paths = provision_pair(args.folder, PROFILES[args.profile], args.max_checks,
                                   args.max_answers, args.anchors, args.strict_count,
                                   not args.no_status, args.reserve_blocks)
            code, report = 0, {"stores": [str(path) for path in paths],
                               "anchors": ([str(path.with_suffix(".anchor")) for path in paths]
                                           if args.anchors else None),
                               "model": limits_report(PROFILES[args.profile], args.max_checks,
                                                      args.max_answers, args.strict_count,
                                                      not args.no_status),
                               "reserve": [peek(path) for path in paths]}
        elif args.command == "reserve":
            code, report = 0, peek(args.store)
        elif args.command == "keys":
            # Handing out and fetching are told apart here, by the arguments given, and the
            # choice is passed on as the operation itself.
            identifiers, grants = list(args.id or []), list(args.grant or [])
            fetching = bool(identifiers or grants or args.answer is not None)
            handing = args.count is not None or args.for_other is not None
            if fetching == handing:
                raise ValueError("keys --count N [--for-other FILE] hands keys out; keys --id "
                                 "ID, --answer FILE and --grant HEX fetch them: give exactly "
                                 "one kind")
            if handing:
                if args.count is None:
                    raise ValueError("--for-other goes with --count")
                step = lambda: hand_out_keys(args.store, args.count, args.anchor)
            else:
                if args.answer is not None:
                    answer = json.loads(args.answer.read_text(encoding="utf-8"))
                    if isinstance(answer, dict):
                        answer = answer.get("for_the_other_side", answer)
                    if (not isinstance(answer, dict)
                            or not isinstance(answer.get("grants", []), list)
                            or not isinstance(answer.get("key_IDs", []), list)):
                        raise ValueError("--answer names a JSON object with key_IDs and "
                                         "grants")
                    grants += answer.get("grants", [])
                    if not identifiers:
                        identifiers = list(answer.get("key_IDs", []))
                step = lambda: fetch_keys(args.store, identifiers, grants, args.anchor)
            sys.exit(deliver_keys(step, args.for_other))
        elif args.command == "rollover" and (args.abandon or args.again):
            if (args.new is not None or args.ticket is not None or args.receipt is not None
                    or args.new_anchor is not None or (args.abandon and args.again)):
                raise ValueError("--abandon and --again take only --store and --anchor, and "
                                 "do not go together")
            code, report = (abandon(args.store, args.anchor) if args.abandon
                            else rollover(args.store, None, anchor=args.anchor, again=True))
        elif args.command == "rollover" and args.receipt is not None:
            if (args.new is not None or args.ticket is not None
                    or args.new_anchor is not None):
                raise ValueError("--receipt opens an existing store: give only --store and "
                                 "--anchor")
            code, report = open_next(args.store,
                                     json.loads(args.receipt.read_text(encoding="utf-8")),
                                     args.anchor)
        elif args.command == "rollover":
            if args.new is None:
                raise ValueError("--new names the store of the next session")
            ticket = (None if args.ticket is None
                      else json.loads(args.ticket.read_text(encoding="utf-8")))
            code, report = rollover(args.store, args.new, ticket, args.anchor,
                                    args.new_anchor)
        elif args.command == "pool":
            code, report = pool_report(args.file, PROFILES[args.profile], args.add_bytes,
                                       args.add_from)
        elif args.command == "demo":
            code, report = demo(args.out)
        elif args.command == "fill":
            code, report = send_file(args.store, args.route, None, args.timeout, args.retries,
                                     anchor=args.anchor, fill=args.rounds, pool=args.pool)
        elif args.command == "budget":
            code, report = 0, budget(PROFILES[args.profile], args.payload_mbit,
                                     args.max_checks, args.max_answers)
        elif args.command == "send":
            code, report = send_file(args.store, args.route, args.file, args.timeout,
                                     args.retries, args.linger, args.stop_after,
                                     args.stop_awaiting, args.anchor, args.repeats,
                                     reserve_only=args.reserve_only)
        elif args.command == "receive":
            code, report = receive_records(args.store, args.route, args.out, args.records,
                                           args.idle, args.hold, stop_after=args.stop_after,
                                           anchor=args.anchor, rounds=args.rounds)
        else:
            code, report = run_pair(args.file, args.out, PROFILES[args.profile], args.route,
                                    max_checks=args.max_checks, max_answers=args.max_answers,
                                    anchors=args.anchors, strict=args.strict_count,
                                    status=not args.no_status)
    except (OSError, ValueError, RuntimeError, sqlite3.Error) as exc:
        parser.exit(2, str(exc) + "\n")
    print(json.dumps(report, ensure_ascii=True, indent=2))
    sys.exit(code)


if __name__ == "__main__":
    main()
