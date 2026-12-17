"""Profile 6 evaluation API. Exactly one owner and one command at a time per endpoint.

Never send a batch or its keys. Stream requests require a trusted management path.
In grant mode only the authenticated grant crosses the application
boundary. The caller associates peer and purpose over its own trusted control channel.
Use disposable stores for evaluation. SQLite and a file anchor require trusted storage.
"""
from dataclasses import dataclass, field
from pathlib import Path

from stream_rules import fence_floor

from oem_pilot import (CONTROL_VERSION, FIRST_ROOT, GRANT_NAMES, KEY_BYTES, PARENT_LIMIT,
                       PILOT_6, Endpoint, RoundFrames, SessionLimit, parse_frame, provision)


WIDTH = PILOT_6.block // KEY_BYTES
ROTATION_BLOCKS = 4
MAX_COUNT = (1 << 63) - 1


class NotReady(RuntimeError):
    """No batch was released. Consult status() before choosing a recovery action."""


@dataclass(frozen=True, repr=False)
class Batch:
    identifiers: tuple
    keys: tuple = field(repr=False)
    grant: bytes = field(repr=False)

    def __repr__(self):
        return "Batch(count=%d)" % len(self.keys)


def create(store, anchor, role, seed, session, *, limit, rotation_starts=None, session_cap=None,
           stream=False, managed=False):
    """Provision one side from a shared fresh seed and a unique public label."""
    if type(limit) is not int or not 1 <= limit <= MAX_COUNT:
        raise ValueError("a positive signed 64-bit check limit is required")
    if type(session_cap) is int and session_cap > 1 and limit < 4:
        raise ValueError("control sessions require at least four checks")
    if not isinstance(seed, bytes) or not isinstance(session, bytes):
        raise TypeError("provisioning values must be bytes")
    if stream and (limit < 5 or (type(rotation_starts) is int and rotation_starts < 5)):
        raise ValueError("stream sessions require room for an application block")
    provision(store, role, seed, "alice-to-bob", PILOT_6, session, limit, limit,
              anchor, True, False, whole_batches=True, rotation_starts=rotation_starts,
              session_cap=session_cap, stream=stream, managed=managed)


def _count(blocks):
    if type(blocks) is not int or not 1 <= blocks <= GRANT_NAMES:
        raise ValueError("request 1 to 250 complete payloads")


def _ids(label, names):
    return tuple("%s-%08x-%02x" % (label.hex(), n, j)
                 for n in names for j in range(WIDTH))


class _Store(Endpoint):
    _batch_only = True

    def inventory(self):
        return self.db.execute("SELECT count(*) FROM chunks").fetchone()[0]

    def stop(self):
        self.db.execute("UPDATE options SET value=1 WHERE name='abandoned'")
        self.abandoned = True

    def _allow_grant(self):
        if self.stream or (self.session_cap is not None and self.depth + 1 < self.session_cap):
            raise NotReady("grants disabled in this store")

    def issue(self, blocks, keep):
        self._allow_grant()
        self._live()
        with self._step():
            self._supplies()
            if self.inventory() < blocks + 1 + keep:
                raise NotReady("refill the reserve before issuing this batch")
            if self.db.execute("SELECT 1 FROM supplied LIMIT 1").fetchone():
                raise NotReady("unexpected partial batch in the store")
            pairs, grants = self._issue(blocks * WIDTH)
            if len(pairs) != blocks * WIDTH or len(grants) != 1:
                raise RuntimeError("inconsistent batch")
            return Batch(tuple(i for i, _ in pairs), tuple(k for _, k in pairs), grants[0])

    def fetch(self, grant):
        self._allow_grant()
        self._live()
        if not isinstance(grant, bytes):
            raise TypeError("a single grant frame is required")
        frame = parse_frame(grant, PILOT_6.block + PILOT_6.tag)
        with self._step():
            self._supplies()
            if self.rotation_starts is not None and frame[0] <= 10:
                return None
            names = self._read_grant(frame)
            # A return here commits any carrier used for verification, even on refusal.
            if not names:
                return None
            if (self.rotation_starts is not None and any(n <= 10 for n in names)):
                return None
            if (any(not FIRST_ROOT <= n < PARENT_LIMIT for n in names)
                    or frame[0] in names or any(not self.db.execute(
                        "SELECT 1 FROM chunks WHERE name=?", (n,)).fetchone() for n in names)):
                self.stop()
                return None
            ids = _ids(self.session, names)
            for n in names:
                if not self._cut(n):
                    raise RuntimeError("inconsistent reserve")
            values = tuple(self._fetch(ids))
            if any(k is None or len(k) != KEY_BYTES for k in values):
                raise RuntimeError("inconsistent cut")
            return Batch(ids, values, grant)


@dataclass(frozen=True)
class StreamPosition:
    session: bytes
    generation: int
    name: int


@dataclass(frozen=True)
class Fence:
    position: StreamPosition


@dataclass(frozen=True)
class LocalRequest:
    session: bytes
    generation: int
    names: tuple


@dataclass(frozen=True)
class LocalBatch:
    request: LocalRequest
    identifiers: tuple
    keys: tuple = field(repr=False)


def _local_batch(ep, names):
    keys = []
    for name in names:
        if not 12 <= name < PARENT_LIMIT:
            raise ValueError("invalid application name")
        chunk = ep._take_chunk(name, purpose="local")
        if chunk is None or len(chunk) != PILOT_6.block + PILOT_6.tag:
            raise RuntimeError("inconsistent stream reserve")
        keys.extend(chunk[i:i+KEY_BYTES] for i in range(0, PILOT_6.block, KEY_BYTES))
    ep._released(len(keys))
    return LocalBatch(LocalRequest(ep.session, ep.depth, names), _ids(ep.session, names),
                      tuple(keys))


class Core:
    """Synchronous interface for a dedicated whole-batch store. No implicit retry."""

    def __init__(self, store, anchor, *, minimum=0):
        self._ep = ep = _Store(Path(store), Path(anchor), minimum=minimum)
        try:
            if (ep.profile != PILOT_6 or not ep.strict or ep.status or ep.loaded
                    or ep.direction != "alice-to-bob" or ep.control != CONTROL_VERSION
                    or len(ep.session) != 8 or ep.session == bytes(8) or not ep.limited):
                raise ValueError("invalid batch store configuration")
            limits = ep.session_limits()
            if any(type(x) is not int or not 1 <= x <= MAX_COUNT for x in limits):
                raise ValueError("invalid check limits")
        except BaseException:
            ep.close()
            raise

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def close(self):
        self._ep.close()

    @property
    def session(self):
        return self._ep.session

    def _side(self, role):
        if self._ep.role != role:
            raise ValueError("wrong endpoint role")
        return self._ep

    def _transition(self):
        ep = self._ep
        return ep.session_cap is not None and ep.depth + 1 < ep.session_cap

    def _rotation_allowed(self):
        if self._ep.session_cap is not None and not self._transition():
            raise SessionLimit("terminal session cannot rotate")

    def _stream(self, role):
        ep = self._side(role)
        if not ep.stream:
            raise NotReady("requires a stream store")
        ep._live()
        return ep

    def _active(self):
        if self._ep.stream and self._ep.role == "bob" and self.status()["state"] != "open":
            raise NotReady("stream receiver is not in the application phase")

    def _settled(self):
        if self._ep.stream and self.status()["outstanding"] is not None:
            raise NotReady("settle the outstanding stream name first")

    def fence(self, attempt):
        """Trusted control action at Bob. Irrevocably exclude this and all earlier IDs."""
        ep = self._stream("bob")
        self._active()
        if (type(attempt) is not StreamPosition or attempt.session != ep.session
                or type(attempt.session) is not bytes or type(attempt.generation) is not int
                or attempt.generation != ep.depth or type(attempt.name) is not int
                or not FIRST_ROOT <= attempt.name < PARENT_LIMIT):
            raise ValueError("invalid stream position")
        with ep._step():
            floor, = ep.db.execute(
                "SELECT value FROM options WHERE name='last_accepted'").fetchone()
            ep.db.execute("UPDATE options SET value=? WHERE name='last_accepted'",
                          (fence_floor(floor, attempt.name),))
        return Fence(attempt)

    def settle(self, fence):
        """Only accept Bob's actual response over the trusted management interface."""
        ep = self._stream("alice")
        if type(fence) is not Fence or type(fence.position) is not StreamPosition:
            raise ValueError("expected a trusted receiver fence")
        pos = fence.position
        if (type(pos.session) is not bytes or type(pos.generation) is not int
                or type(pos.name) is not int or pos != self.status()["outstanding"]):
            raise ValueError("wrong outstanding stream position")
        if ep.managed and pos.name < 12:
            raise NotReady("required control name, recover or explicitly retire the pair")
        with ep._step():
            cur = ep.db.execute("UPDATE options SET value=0 WHERE name='outstanding' AND value=?",
                                (pos.name,))
            if cur.rowcount != 1:
                raise NotReady("unresolved stream fence")
        ep.pending.clear()

    def issue_local(self, blocks):
        """Release credited application blocks. No frame or grant is sealed."""
        _count(blocks)
        ep = self._stream("alice")
        self._settled()
        with ep._step():
            names = tuple(row[0] for row in ep.db.execute(
                "SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?", (blocks,)))
            if len(names) != blocks:
                raise NotReady("insufficient application blocks")
            return _local_batch(ep, names)

    def fetch_local(self, request):
        """Trusted RPC only. Public IDs are routing data, never authorisation."""
        ep = self._stream("bob")
        self._active()
        if (type(request) is not LocalRequest or type(request.session) is not bytes
                or request.session != ep.session or type(request.generation) is not int
                or request.generation != ep.depth or type(request.names) is not tuple
                or not 1 <= len(request.names) <= GRANT_NAMES
                or any(type(n) is not int or not 12 <= n < PARENT_LIMIT for n in request.names)
                or tuple(sorted(set(request.names))) != request.names):
            raise ValueError("invalid stream request")
        with ep._step():
            if any(not ep.db.execute("SELECT 1 FROM chunks WHERE name=?", (n,)).fetchone()
                   for n in request.names):
                return None
            return _local_batch(ep, request.names)

    def prepare_rotation(self):
        """Trusted phase change at Bob. Freeze the receiver before attempting a ticket."""
        ep = self._stream("bob")
        self._rotation_allowed()
        with ep._step():
            cur = ep.db.execute("UPDATE options SET value=1 WHERE name='stream_phase' "
                                "AND value IN (0,1)")
            if cur.rowcount != 1:
                raise NotReady("previous transition is not active")

    def resume(self, session, generation):
        """Trusted notice from the coordinator after Alice's successful activation."""
        ep = self._stream("bob")
        if (type(session) is not bytes or session != ep.session or type(generation) is not int
                or generation != ep.depth or not generation):
            raise ValueError("wrong activation notice")
        with ep._step():
            cur = ep.db.execute("UPDATE options SET value=0 WHERE name='stream_phase' AND value=2")
            if cur.rowcount != 1:
                raise NotReady("no activation notice expected")

    def status(self):
        """Local capacity only. This cannot establish peer state or path independence."""
        ep = self._ep
        with ep._step():
            blocks = ep.inventory()
            pending, phase, application = None, 0, 0
            if ep.stream:
                options = dict(ep.db.execute("SELECT name, value FROM options"))
                phase = options["stream_phase"]
                if options["outstanding"]:
                    pending = StreamPosition(ep.session, ep.depth, options["outstanding"])
                application, = ep.db.execute("SELECT count(*) FROM chunks WHERE name>=12").fetchone()
            starts_left = None
            missing = False
            if ep.rotation_starts is not None and ep.role == "alice":
                starts, = ep.db.execute("SELECT value FROM options WHERE name='starts'").fetchone()
                starts_left = ep.rotation_starts - starts
                width = 4 if (ep.stream or self._transition()) else 3
                reserved, = ep.db.execute(
                    "SELECT count(*) FROM chunks WHERE name BETWEEN 8 AND ?", (7 + width,)).fetchone()
                missing = reserved < min(width, starts) and not ep.pending and not pending and not ep.closed
            masks, = ep.db.execute("SELECT count(*) FROM masks WHERE name < ?",
                                   (PARENT_LIMIT,)).fetchone()
            checks, answers = ep.db.execute(
                "SELECT max_checks-checks, max_answers-answers FROM limits WHERE id=1").fetchone()
            released, = ep.db.execute("SELECT value FROM options WHERE name='released'").fetchone()
        state = ("retired" if ep.abandoned else "closed" if ep.closed else
                 "waiting_receipt" if ep.locked else "waiting_activation" if phase == 2 else
                 "frozen" if phase == 1 else "pending" if ep.pending or pending else "open")
        available = ep.role == "alice" and state == "open" and not missing
        can_issue = available and not self._transition() and not ep.stream
        can_rotate = available and (ep.session_cap is None or self._transition())
        held = 3 if ep.rotation_starts is not None else 0
        return {"profile": ep.profile.name, "role": ep.role, "state": state,
                "session": ep.session.hex(), "generation": ep.depth,
                "rotation_first": ep.rotation_starts is not None,
                "session_cap": ep.session_cap, "control_only": self._transition() and not ep.stream,
                "stream": ep.stream, "outstanding": pending, "application_blocks": application,
                "local_keys": WIDTH * min(GRANT_NAMES, application) if available and ep.stream else 0,
                "remaining_rotations": (None if ep.session_cap is None
                                        else ep.session_cap - ep.depth - 1),
                "remaining_starts": starts_left, "prefix_failed": missing,
                "whole_blocks": blocks, "mask_count": masks, "released_keys": released,
                "remaining_checks": checks if ep.role == "bob" else None,
                "remaining_answers": answers if ep.role == "alice" else None,
                "next_batch_keys": WIDTH * min(GRANT_NAMES, max(0, blocks - held - 1)) if can_issue else 0,
                "can_offer_rotation": can_rotate and blocks >= ROTATION_BLOCKS}

    def plan(self, blocks, *, keep_rotation=False):
        """Optimistic local refill target. Each successful round adds one block."""
        _count(blocks)
        self._side("alice")
        info = self.status()
        if info["stream"]:
            if keep_rotation:
                self._rotation_allowed()
            missing = max(0, ROTATION_BLOCKS - (info["whole_blocks"] - info["application_blocks"]))
            short = missing + max(0, blocks - info["application_blocks"])
            return {"keys": WIDTH * blocks, "refill_rounds": short,
                    "minimum_fresh_bytes": PILOT_6.fresh * short,
                    "fits_local_budget": info["state"] == "open" and not info["prefix_failed"]
                    and short <= min(info["remaining_answers"], info["remaining_starts"])
                    and (not short or info["mask_count"] > 0)}
        if info["control_only"]:
            raise NotReady("key release requires the terminal session")
        if keep_rotation:
            self._rotation_allowed()
        held = ROTATION_BLOCKS if keep_rotation else (3 if info["rotation_first"] else 0)
        need = blocks + 1 + held
        short = max(0, need - info["whole_blocks"])
        return {"keys": WIDTH * blocks, "refill_rounds": short,
                "minimum_fresh_bytes": PILOT_6.fresh * short,
                "fits_local_budget": info["state"] == "open" and
                not info["prefix_failed"] and
                (info["remaining_starts"] is None or short <= info["remaining_starts"]) and
                short <= info["remaining_answers"] and (short == 0 or info["mask_count"] > 0)}

    def start(self):
        ep = self._side("alice")
        ep._live()
        if ep.pending:
            raise NotReady("resolve or discard the pending attempt")
        info = self.status()
        if info["outstanding"]:
            raise NotReady("settle the outstanding stream name first")
        if info["prefix_failed"]:
            raise NotReady("rotation prefix lost; retire and provision a fresh pair")
        if info["remaining_starts"] == 0:
            raise SessionLimit("start limit reached")
        if info["remaining_answers"] == 0:
            raise SessionLimit("confirmation limit reached")
        name = ep.next_parent()
        if name is None:
            raise NotReady("no usable parent remains")
        return ep.start(name).routes

    def receive(self, routes):
        ep = self._side("bob")
        if not isinstance(routes, (tuple, list)) or len(routes) != 2 or any(
                not isinstance(f, bytes) for f in routes):
            raise ValueError("two ordered frames are required")
        self._active()
        return ep.receive_round(RoundFrames(b"", tuple(routes)))

    def finish(self, ack):
        ep = self._side("alice")
        if not isinstance(ack, bytes):
            raise TypeError("an ACK frame is required")
        return ep.confirm(ack)

    def discard_pending(self):
        """Abandon the attempt after timeout. The parent was spent before transmission."""
        ep = self._side("alice")
        ep._live()
        if ep.stream:
            raise NotReady("stream timeout requires a receiver fence")
        ep.pending.clear()

    def issue(self, blocks, *, keep_rotation=False):
        _count(blocks)
        ep = self._side("alice")
        if ep.pending:
            raise NotReady("resolve or discard the pending attempt")
        if ep.stream:
            raise NotReady("stream stores use issue_local")
        if self._transition():
            raise NotReady("key release requires the terminal session")
        if keep_rotation:
            self._rotation_allowed()
        held = ROTATION_BLOCKS if keep_rotation else (3 if ep.rotation_starts is not None else 0)
        if ep.rotation_starts is not None and self.status()["prefix_failed"]:
            raise NotReady("rotation prefix lost")
        return ep.issue(blocks, held)

    def fetch(self, grant):
        if self._ep.stream:
            raise NotReady("stream stores use fetch_local")
        if self._transition():
            raise NotReady("grants are disabled in control sessions")
        return self._side("bob").fetch(grant)

    def offer_rotation(self, store, anchor, *, again=False):
        ep = self._side("alice")
        if ep.pending:
            raise NotReady("resolve or discard the pending attempt")
        self._rotation_allowed()
        self._settled()
        if ep.session_cap is not None and again:
            raise NotReady("a second carrier is disabled")
        return ep.hand_over(store, anchor, again=again)

    def take_rotation(self, ticket, store, anchor):
        self._rotation_allowed()
        ep = self._side("bob")
        if ep.stream:
            if type(ticket) is not bytes:
                raise TypeError("expected ticket bytes")
            if self.status()["state"] not in ("frozen", "closed"):
                raise NotReady("prepare the receiver before presenting tickets")
        return ep.take_over(ticket, store, anchor)

    def activate(self, receipt, previous_session):
        return self._side("alice").open_with_receipt(receipt, previous_session)

    def retire(self):
        self._ep.abandon()
