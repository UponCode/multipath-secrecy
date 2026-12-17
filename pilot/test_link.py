"""Two processes, three routes: delivery, delays, restarts, incomplete rounds, tampering."""

import base64
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock
from pathlib import Path

from fractions import Fraction

import link
from link import (KIND_CONFIRM, KIND_DATA, KIND_HEADER, KIND_SHARE, budget, deliver_keys,
                  envelope, fetch_keys, hand_out_keys, limits_report, open_envelope,
                  open_links, provision_pair, run_pair)
from oem_pilot import (PILOT_1, PILOT_2, PILOT_3, PILOT_4, PILOT_5, PILOT_6, Endpoint, children,
                       decode_block,
                       encode_block, peek, provision, released)


HERE = Path(__file__).resolve().parent


def same(first, second):
    """Whether two values are equal. Values that may be keys are compared here, so that a
    failed assertion prints True or False and never the values."""
    return first == second


def closed_pipe():
    """A descriptor to write to whose reader is already gone."""
    reader, writer = os.pipe()
    os.close(reader)
    return writer


def sample_file(size):
    """Binary content with zero runs inside and `size // 4` trailing zero bytes."""
    body = bytes((19 * i + 6) % 256 for i in range(size - size // 4))
    return body + bytes(size // 4)


class Courier(threading.Thread):
    """The network between the two processes: moves spool files and applies a policy.

    `policy(way, route, kind, name, data)` returns "pass", "drop", ("hold", seconds),
    ("until", event, seconds), ("replace", data) or ("also", route, data) to deliver one
    more envelope on another route. An envelope held "until" leaves when the event is set;
    the seconds only bound a hang, and `forced` counts the envelopes they released.
    """

    def __init__(self, sender_dir, receiver_dir, policy=None):
        super().__init__(daemon=True)
        self.sides = {"a2b": (Path(sender_dir), Path(receiver_dir)),
                      "b2a": (Path(receiver_dir), Path(sender_dir))}
        self.policy = policy or (lambda *_: "pass")
        self.held, self.seen, self.stop_flag = [], [], False
        self.waiting, self.forced = [], 0
        for way, (source, target) in self.sides.items():
            for route in range(3):
                (source / ("r%d" % route) / way).mkdir(parents=True, exist_ok=True)
                (target / ("r%d" % route) / way).mkdir(parents=True, exist_ok=True)

    def deliver(self, way, route, name, data):
        folder = self.sides[way][1] / ("r%d" % route) / way
        staging = folder / (name + ".tmp")
        staging.write_bytes(data)
        os.replace(str(staging), str(folder / (name + ".env")))

    def run(self):
        while not self.stop_flag:
            moved = False
            for way, (source, _) in self.sides.items():
                for route in range(3):
                    for path in sorted((source / ("r%d" % route) / way).glob("*.env")):
                        try:
                            data = path.read_bytes()
                            path.unlink()
                        except OSError:
                            continue
                        moved = True
                        kind = data[0]
                        name = int.from_bytes(data[10:14], "big") if len(data) >= 14 else None
                        self.seen.append((way, route, kind, name))
                        action = self.policy(way, route, kind, name, data)
                        if action == "pass":
                            self.deliver(way, route, path.stem, data)
                        elif action == "drop":
                            pass
                        elif action[0] == "hold":
                            self.held.append((time.monotonic() + action[1], way, route,
                                              path.stem, data))
                        elif action[0] == "until":
                            self.waiting.append((action[1], time.monotonic() + action[2], way,
                                                 route, path.stem, data))
                        elif action[0] == "replace":
                            self.deliver(way, route, path.stem, action[1])
                        elif action[0] == "also":
                            self.deliver(way, route, path.stem, data)
                            self.deliver(way, action[1], path.stem + "x", action[2])
            now = time.monotonic()
            for item in [item for item in self.held if item[0] <= now]:
                self.held.remove(item)
                self.deliver(*item[1:])
                moved = True
            for item in [item for item in self.waiting if item[0].is_set() or item[1] <= now]:
                self.waiting.remove(item)
                self.forced += 0 if item[0].is_set() else 1
                self.deliver(*item[2:])
                moved = True
            if not moved:
                time.sleep(0.002)

    def stop(self):
        self.stop_flag = True
        self.join(timeout=5)


class LinkCase(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.alice, self.bob = provision_pair(self.root / "stores")
        self.out = self.root / "out"
        self.out.mkdir()
        self.source = self.root / "source.bin"
        self.courier = None

    def start_courier(self, policy=None):
        self.courier = Courier(self.root / "s", self.root / "r", policy)
        self.courier.start()
        self.addCleanup(self.courier.stop)

    def routes(self, side):
        return [item for route in range(3)
                for item in ("--route", "dir:" + str(self.root / side / ("r%d" % route)))]

    def spawn(self, arguments):
        process = subprocess.Popen([sys.executable, "-B", str(HERE / "link.py")] + arguments,
                                   stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                   cwd=str(HERE))

        def stop():
            if process.poll() is None:
                process.kill()
            process.communicate()

        self.addCleanup(stop)
        return process

    def sender(self, *extra):
        return self.spawn(["send", "--store", str(self.alice), "--file", str(self.source),
                           "--timeout", "0.5", "--linger", "4"] + self.routes("s") + list(extra))

    def receiver(self, *extra):
        return self.spawn(["receive", "--store", str(self.bob), "--out", str(self.out),
                           "--hold", "0.25", "--idle", "5"] + self.routes("r") + list(extra))

    def finish(self, process):
        text, _ = process.communicate(timeout=120)
        return process.returncode, (json.loads(text) if text.strip() else {})

    def masks(self, path):
        db = sqlite3.connect(str(path))
        try:
            return [name for name, in db.execute("SELECT name FROM masks ORDER BY name")]
        finally:
            db.close()

    def chunks(self, path):
        db = sqlite3.connect(str(path))
        try:
            return [name for name, in db.execute("SELECT name FROM chunks ORDER BY name")]
        finally:
            db.close()

    def published(self):
        return sorted(path.name for path in self.out.iterdir())

    def check_transfer_bytes(self, sent, profile, blocks):
        # A confirmation can arrive after a timeout. Extra starts consume a whole
        # set of shares, while publication retries repeat only the data frames.
        starts = sent["rounds_started"]
        credits = sent["rounds_confirmed"] + sent.get("late_confirmations", 0)
        self.assertEqual(sent["blocks_sent"], blocks)
        self.assertLessEqual(blocks, credits)
        self.assertLessEqual(credits, starts)
        frame = profile.share + 4 + 10
        header = 0 if profile.veiled else 10 + 4 + profile.tag
        data = blocks * (1 + sent.get("repeat_passes", 0))
        for route in (1, 2):
            self.assertEqual(sent["bytes_route_%d" % route], starts * frame)
        self.assertEqual(sent["bytes_route_0"],
                         starts * (frame + header) + data * (profile.data_bytes + 10))

    def test_file_with_trailing_zeros_between_two_processes(self):
        content = sample_file(5000)
        self.source.write_bytes(content)
        self.start_courier()
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual(self.published(), ["record-000000.bin"])
        self.assertEqual(got["data_stored"], 5)
        self.check_transfer_bytes(sent, PILOT_2, 5)
        kinds = {(way, route, kind) for way, route, kind, _ in self.courier.seen}
        self.assertEqual({item for item in kinds if item[2] == KIND_SHARE},
                         {("a2b", 0, KIND_SHARE), ("a2b", 1, KIND_SHARE), ("a2b", 2, KIND_SHARE)})
        self.assertIn(("b2a", 0, KIND_CONFIRM), kinds)

    def test_transfer_bytes_include_unconfirmed_start(self):
        content = sample_file(5000)
        self.source.write_bytes(content)

        def drop_first(way, route, kind, name, data):
            return "drop" if (way, kind, name) == ("b2a", KIND_CONFIRM, 8) else "pass"

        self.start_courier(drop_first)
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertGreaterEqual(sent["rounds_started"], 6)
        self.assertGreaterEqual(sent["rounds_timed_out"], 1)
        self.check_transfer_bytes(sent, PILOT_2, 5)

    def test_veiled_profile_between_two_processes(self):
        # IC-PILOT-3: the round tag travels inside the three route frames; nothing else of
        # a round is on the wire before the confirmation.
        content = sample_file(3000)
        self.source.write_bytes(content)
        for path in (self.alice, self.bob):
            path.unlink()
        seed, session = bytes((31 * i + 7) % 256 for i in range(PILOT_3.seed)), b"veiled-3"
        for path, role in ((self.alice, "alice"), (self.bob, "bob")):
            provision(path, role, seed, "alice-to-bob", PILOT_3, session)
        self.start_courier()
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual(sent["profile"], PILOT_3.name)
        self.assertGreaterEqual(got["rounds_accepted"], 3)
        self.assertLessEqual(got["rounds_accepted"], sent["rounds_started"])
        kinds = {kind for _, _, kind, _ in self.courier.seen}
        self.assertNotIn(KIND_HEADER, kinds)
        self.check_transfer_bytes(sent, PILOT_3, 3)

    def test_limit_stops_the_session_and_a_fresh_session_delivers(self):
        # A session provisioned for two checks and two comparisons carries two blocks. The
        # sender then stops by itself; nothing incomplete is published; the same file goes
        # through in a fresh session with fresh material.
        content = sample_file(2500)
        self.source.write_bytes(content)

        def fresh(label):
            for path in (self.alice, self.bob):
                path.unlink()
            seed = bytes((label[0] * (i + 3) + 11) % 256 for i in range(PILOT_3.seed))
            for path, role in ((self.alice, "alice"), (self.bob, "bob")):
                provision(path, role, seed, "alice-to-bob", PILOT_3, label, 2, 2)

        fresh(b"limited1")
        self.start_courier()
        receiver, sender = self.receiver("--idle", "2"), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (3, 6), (sent, got))
        self.assertEqual((sent["blocks_sent"], sent["limits"]["answers"],
                          got["limits"]["checks"]), (2, 2, 2))
        self.assertEqual(self.published(), [])
        fresh(b"limited2")
        self.source.write_bytes(content[:1500])         # Two blocks fit the fresh session.
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content[:1500])

    def test_empty_file_and_second_record_in_the_same_session(self):
        self.source.write_bytes(b"")
        self.start_courier()
        receiver = self.receiver("--records", "2")
        self.assertEqual(self.finish(self.sender())[0], 0)
        self.source.write_bytes(sample_file(1500))
        code, sent = self.finish(self.sender())
        self.assertEqual(code, 0, sent)
        self.assertEqual(self.finish(receiver)[0], 0)
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), b"")
        self.assertEqual((self.out / "record-000001.bin").read_bytes(), sample_file(1500))

    def test_late_confirmation_gives_a_key_that_a_later_block_uses(self):
        content = sample_file(30000)
        self.source.write_bytes(content)
        first, moved_on = [], threading.Event()

        def policy(way, route, kind, name, data):
            if kind == KIND_CONFIRM and not first:
                first.append(name)
                return ("until", moved_on, 30.0)    # Until the sender starts another attempt.
            if (way, kind) == ("a2b", KIND_SHARE) and first and name != first[0]:
                moved_on.set()
            return "pass"

        self.start_courier(policy)
        # Both timers must tolerate incidental scheduling delays.
        receiver = self.receiver("--hold", "3", "--idle", "15")
        sender = self.sender("--timeout", "3")
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual(first, [8])
        self.assertEqual(self.courier.forced, 0)    # The schedule was reached by the event.
        blocks = sent["blocks_sent"]
        self.assertEqual(blocks, 30)
        # The attempt under ID 8 timed out at the sender, its confirmation came later and
        # still produced a key: every started round ended up carrying one block.
        self.assertEqual((sent["late_confirmations"], sent["rounds_timed_out"]), (1, 1))
        self.assertEqual((sent["rounds_started"], sent["rounds_confirmed"],
                          got["rounds_accepted"]), (blocks, blocks - 1, blocks))

    def test_attempt_delivered_after_a_later_one(self):
        # Defer.lean: emit 8, emit 9, deliver 9, ..., deliver 8. Every frame of attempt 8
        # reaches the receiver only after the sender gave it up and attempt 9 was accepted.
        # The frames of attempt 8 are released by an event, the receiver's answer to attempt
        # 9, and not by a timer: the order below does not depend on the load of the machine.
        content = sample_file(20000)
        self.source.write_bytes(content)
        later_accepted = threading.Event()

        def policy(way, route, kind, name, data):
            if way == "a2b" and name == 8 and kind in (KIND_SHARE, KIND_HEADER):
                return ("until", later_accepted, 30.0)
            if (way, kind, name) == ("b2a", KIND_CONFIRM, 9):
                later_accepted.set()
            return "pass"

        self.start_courier(policy)
        # Both timers must tolerate incidental scheduling delays.
        receiver = self.receiver("--hold", "3", "--idle", "15")
        sender = self.sender("--timeout", "3")
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        blocks = sent["blocks_sent"]
        self.assertEqual(blocks, 20)
        order = [name for way, route, kind, name in self.courier.seen
                 if (way, kind) == ("b2a", KIND_CONFIRM)]
        self.assertEqual(self.courier.forced, 0)    # The schedule was reached by the event.
        self.assertGreater(order.index(8), order.index(9))      # 8 was accepted after 9.
        self.assertEqual((sent["rounds_timed_out"], sent["late_confirmations"]), (1, 1))
        self.assertEqual((sent["rounds_started"], got["rounds_accepted"],
                          got.get("rounds_rejected", 0)), (blocks, blocks, 0))

    def fresh_pair(self, **options):
        for path in (self.alice, self.bob):
            path.unlink()
        self.alice, self.bob = provision_pair(self.root / "stores", PILOT_3, **options)
        return [str(path.with_suffix(".anchor")) for path in (self.alice, self.bob)]

    def test_anchor_reaches_both_roles_through_the_commands(self):
        # The commands an integrator runs: a store provisioned with an anchor opens only
        # together with it, in either role, and an older copy of it is refused.
        content = sample_file(2500)
        self.source.write_bytes(content)
        sender_anchor, receiver_anchor = self.fresh_pair(anchors=True)
        before = self.bob.read_bytes()
        self.start_courier()
        for role, anchor in ((self.receiver, receiver_anchor), (self.sender, sender_anchor)):
            self.assertEqual(self.finish(role())[0], 2)
            self.assertEqual(self.finish(role("--anchor", anchor + ".missing"))[0], 2)
        receiver = self.receiver("--anchor", receiver_anchor)
        sender = self.sender("--anchor", sender_anchor)
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        # Each counter followed the steps that changed its store, not only the openings.
        marks = [int(Path(anchor).read_text(encoding="ascii"))
                 for anchor in (sender_anchor, receiver_anchor)]
        self.assertTrue(all(mark >= 1 + 3 for mark in marks), marks)
        self.bob.write_bytes(before)
        self.assertEqual(self.finish(self.receiver("--anchor", receiver_anchor))[0], 2)

    def test_session_without_status_frames(self):
        # The receiver of such a session answers rounds and sends nothing else: no count of
        # published records travels back. A data frame lost once still arrives, because the
        # sender repeats its sealed frames a fixed number of times.
        content = sample_file(3500)
        self.source.write_bytes(content)
        self.fresh_pair(status=False)
        lost = []

        def policy(way, route, kind, name, data):
            if kind == KIND_DATA and not lost:
                lost.append(name)
                return "drop"
            return "pass"

        self.start_courier(policy)
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        back = {kind for way, route, kind, _ in self.courier.seen if way == "b2a"}
        self.assertEqual(back, {KIND_CONFIRM})
        self.assertEqual((sent["outcome"], sent["receiver_reported_records"]),
                         ("sent; this session carries no delivery report", None))
        self.assertEqual((sent["status_frames"], got["status_frames"], len(lost)),
                         ("absent in this session", "absent in this session", 1))
        self.assertNotIn("status_frames_sent", got)

    def one_route(self, side):
        return ["--route", "dir:" + str(self.root / side / "r0")]

    def test_reserve_filled_over_three_routes_is_spent_over_one(self):
        # Rounds first, data later. While the reserve is filled all three routes carry
        # frames and no data moves. Afterwards one route is enough: no round frame appears,
        # the record survives a sender restart, and a record the reserve cannot cover is not
        # begun and spends nothing.
        self.fresh_pair(status=False)
        self.start_courier()
        receiver = self.receiver("--rounds", "5")
        filler = self.spawn(["fill", "--store", str(self.alice), "--rounds", "5",
                             "--timeout", "2"] + self.routes("s"))
        code, filled = self.finish(filler)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code, filled["outcome"], got["outcome"]),
                         (0, 0, "reserve filled", "reserve filled"), (filled, got))
        self.assertEqual((filled["reserve"]["keys_to_send_under"],
                          got["reserve"]["keys_to_check_with"]), (5, 5))
        self.assertNotIn(KIND_DATA, {kind for _, _, kind, _ in self.courier.seen})
        during_fill = len(self.courier.seen)

        content = sample_file(3 * PILOT_3.block - 500)      # Three blocks.
        self.source.write_bytes(content)
        receiver = self.spawn(["receive", "--store", str(self.bob), "--out", str(self.out),
                               "--idle", "10"] + self.one_route("r"))
        send = ["send", "--store", str(self.alice), "--file", str(self.source)]
        self.assertEqual(self.finish(self.spawn(send + ["--stop-after", "1"]
                                                + self.one_route("s")))[0], 75)
        code, sent = self.finish(self.spawn(send + self.one_route("s")))
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        later = self.courier.seen[during_fill:]
        self.assertEqual({(way, route, kind) for way, route, kind, _ in later},
                         {("a2b", 0, KIND_DATA)})           # One route, data only.
        self.assertEqual((sent.get("rounds_started", 0), sent["reserve"]["keys_to_send_under"],
                          sent["blocks_repeated_after_restart"]), (0, 2, 1))

        self.source.write_bytes(sample_file(3 * PILOT_3.block - 500))
        masks = self.masks(self.alice)
        code, refused = self.finish(self.spawn(send + self.one_route("s")))
        self.assertEqual((code, refused["outcome"]),
                         (7, "reserve too small: 3 one-time keys needed, 2 left"))
        self.assertEqual((refused["reserve"]["keys_to_send_under"], self.masks(self.alice),
                          self.published()), (2, masks, ["record-000000.bin"]))
        # With three routes the same record would simply start new rounds; --reserve-only
        # forbids that as well.
        code, refused = self.finish(self.sender("--reserve-only"))
        self.assertEqual((code, refused.get("rounds_started", 0)), (7, 0))

    def test_fill_from_an_entropy_pool_stops_when_the_pool_is_short(self):
        # The pool covers two rounds and a little more. The third round is not started:
        # exit code 8, its mask stays, and what is left in the pool is reported.
        self.fresh_pair(status=False)
        pool = self.root / "pool.sqlite"
        tools = [sys.executable, "-B", str(HERE / "link.py"), "pool", "--file", str(pool)]
        done = subprocess.run(tools + ["--add-bytes", str(2 * PILOT_3.fresh + 100)],
                              stdout=subprocess.PIPE, timeout=60)
        self.assertEqual((done.returncode, json.loads(done.stdout)["rounds_covered"]), (0, 2))
        self.start_courier()
        receiver = self.receiver("--rounds", "3", "--idle", "3")
        filler = self.spawn(["fill", "--store", str(self.alice), "--rounds", "3",
                             "--timeout", "2", "--pool", str(pool)] + self.routes("s"))
        code, filled = self.finish(filler)
        self.finish(receiver)
        self.assertEqual((code, filled["outcome"], filled["rounds_confirmed"]),
                         (8, "entropy pool too small for a round: %d bytes needed, 100 left"
                          % PILOT_3.fresh, 2), filled)
        self.assertEqual((filled["entropy_pool"], filled["reserve"]["keys_to_send_under"],
                          len(self.masks(self.alice))),
                         ({"bytes_left": 100, "rounds_covered": 0}, 2, 10))

    def rollover_tools(self):
        tools = [sys.executable, "-B", str(HERE / "link.py"), "rollover"]

        def run(*arguments):
            done = subprocess.run(tools + [str(item) for item in arguments],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
            return done.returncode, (json.loads(done.stdout) if done.stdout.strip() else {})
        return run

    def test_rollover_commands_start_a_session_that_carries_a_file(self):
        # Rounds first; then the next session takes its secret from three whole unused keys
        # of this one, with four explicitly named anchors. The first side's report is the
        # ticket, the second side's report is the receipt, and the receipt opens the first
        # side's new store. A file then goes over the new session.
        anchors = [Path(path) for path in self.fresh_pair(status=False, anchors=True)]
        self.start_courier()
        receiver = self.receiver("--rounds", "4", "--anchor", anchors[1])
        filler = self.spawn(["fill", "--store", str(self.alice), "--anchor", str(anchors[0]),
                             "--rounds", "4", "--timeout", "2"] + self.routes("s"))
        self.assertEqual((self.finish(filler)[0], self.finish(receiver)[0]), (0, 0))
        run = self.rollover_tools()
        new_alice, new_bob = self.root / "alice-2.sqlite", self.root / "bob-2.sqlite"
        new_anchors = [self.root / "alice-2.anchor", self.root / "bob-2.anchor"]
        ticket, receipt = self.root / "ticket.json", self.root / "receipt.json"
        code, _ = run("--store", self.alice, "--anchor", anchors[0], "--new", new_alice)
        self.assertEqual((code, new_alice.exists(), peek(self.alice)["session_state"]),
                         (2, False, "open"))               # The anchor would be lost.
        code, report = run("--store", self.alice, "--anchor", anchors[0], "--new", new_alice,
                           "--new-anchor", new_anchors[0])
        ticket.write_text(json.dumps(report), encoding="utf-8")
        self.assertEqual((code, report["state"], report["document"], len(report["key_IDs"]),
                          len(report["frame"]) // 2, report["anchor_required"],
                          report["reserve"]["session_state"]),
                         (0, "handed_out", "IC-PILOT rollover ticket", 3, PILOT_3.data_bytes,
                          True, "closed_by_rollover"))
        self.assertEqual(run("--store", self.alice, "--anchor", anchors[0], "--new", new_alice,
                             "--new-anchor", new_anchors[0])[1]["frame"], report["frame"])
        self.source.write_bytes(sample_file(100))
        old, self.alice = self.alice, new_alice
        self.assertEqual(self.finish(self.sender("--anchor", new_anchors[0]))[0], 2)
        self.alice = old
        older = self.root / "older.json"                    # A document of kit 5.11.
        older.write_text(json.dumps(dict(report, version=1)), encoding="utf-8")
        self.assertEqual(run("--store", self.bob, "--anchor", anchors[1], "--ticket", older,
                             "--new", new_bob, "--new-anchor", new_anchors[1])[0], 2)
        self.assertEqual(peek(self.bob)["session_state"], "open")
        code, taken = run("--store", self.bob, "--anchor", anchors[1], "--ticket", ticket,
                          "--new", new_bob, "--new-anchor", new_anchors[1])
        receipt.write_text(json.dumps(taken), encoding="utf-8")
        self.assertEqual((code, taken["state"], taken["session"], taken["document"]),
                         (0, "taken", report["session"], "IC-PILOT rollover receipt"))
        self.assertEqual(len(taken["tag"]) // 2, 3 * PILOT_3.tag)
        older.write_text(json.dumps(dict(taken, version=1)), encoding="utf-8")
        self.assertEqual(run("--store", new_alice, "--anchor", new_anchors[0], "--receipt",
                             older)[0], 2)
        self.assertEqual(peek(new_alice)["receipt_checks_left"], 8)
        forged = dict(taken, tag="00" * (3 * PILOT_3.tag))
        (self.root / "forged.json").write_text(json.dumps(forged), encoding="utf-8")
        code, refused = run("--store", new_alice, "--anchor", new_anchors[0], "--receipt",
                            self.root / "forged.json")
        self.assertEqual((code, refused["state"], refused["receipt_checks_left"]),
                         (12, "waiting_for_receipt", 7))
        code, opened = run("--store", new_alice, "--anchor", new_anchors[0], "--receipt",
                           receipt)
        self.assertEqual((code, opened["state"], opened["reserve"]["session_state"]),
                         (0, "opened", "open"))
        content = sample_file(2600)
        self.source.write_bytes(content)
        self.alice, self.bob = new_alice, new_bob
        receiver = self.receiver("--anchor", new_anchors[1])
        sender = self.sender("--anchor", new_anchors[0])
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual((sent["profile"], sent["rounds_confirmed"]), (PILOT_3.name, 3))

    def test_rollover_without_the_keys_on_the_other_side_opens_nothing(self):
        # The receiving side has lost one of the three keys: its rollover spends only the
        # key that carried the ticket and gives no receipt, so the first side's new store
        # never opens. The first side's old session stays closed; a ticket sealed again for
        # the same keys does not pass either, and the pair is provisioned anew.
        self.fresh_pair(reserve_blocks=5)
        run = self.rollover_tools()
        new_alice, new_bob = self.root / "alice-2.sqlite", self.root / "bob-2.sqlite"
        ticket = self.root / "ticket.json"
        store = sqlite3.connect(str(self.bob))
        store.execute("DELETE FROM chunks WHERE name=(SELECT min(name) FROM chunks)")
        store.commit()
        store.close()
        code, report = run("--store", self.alice, "--new", new_alice)
        ticket.write_text(json.dumps(report), encoding="utf-8")
        code, failed = run("--store", self.bob, "--new", new_bob, "--ticket", ticket)
        self.assertEqual((code, failed["state"], failed["another_ticket_may_pass"],
                          new_bob.exists(), failed["reserve"]["keys_to_check_with"],
                          failed["reserve"]["session_state"]),
                         (13, "ticket_refused", False, False, 3, "open"))
        self.assertEqual(peek(new_alice)["session_state"], "waits_for_receipt")
        self.assertEqual(run("--store", self.alice, "--again", "--new", new_alice)[0], 2)
        self.assertEqual(run("--store", self.alice, "--abandon", "--again")[0], 2)
        code, again = run("--store", self.alice, "--again")    # Under the fifth key.
        self.assertEqual((code, again["state"], again["key_IDs"], again["session"],
                          again["reserve"]["session_state"],
                          again["reserve"]["keys_to_send_under"]),
                         (0, "handed_out", report["key_IDs"], report["session"],
                          "closed_by_rollover", 0))
        self.assertNotEqual(again["frame"], report["frame"])
        ticket.write_text(json.dumps(again), encoding="utf-8")
        code, failed = run("--store", self.bob, "--new", new_bob, "--ticket", ticket)
        self.assertEqual((code, failed["another_ticket_may_pass"],
                          failed["reserve"]["keys_to_check_with"]), (13, False, 2))
        code, none = run("--store", self.alice, "--again")
        self.assertEqual((code, none["state"], none["keys_needed"]),
                         (7, "not_enough_keys", 1))
        for store in (new_alice, self.alice, self.bob):
            self.assertEqual(run("--store", store, "--abandon")[0], 0)
            self.assertEqual(peek(store)["session_state"], "abandoned")

    def test_forged_ticket_spends_one_key_and_the_ticket_is_sealed_again(self):
        # A ticket whose frame was changed on the way: the second side spends the key that
        # carried it, takes no other key, builds no store and stays open. The true ticket
        # then comes too late. The first side seals it again under its next key, and with
        # that ticket the rollover completes: the receipt opens the first side's new store.
        self.fresh_pair(reserve_blocks=5)
        run = self.rollover_tools()
        new_alice, new_bob = self.root / "alice-2.sqlite", self.root / "bob-2.sqlite"
        ticket, forged = self.root / "ticket.json", self.root / "forged.json"
        receipt = self.root / "receipt.json"
        code, report = run("--store", self.alice, "--new", new_alice)
        ticket.write_text(json.dumps(report), encoding="utf-8")
        frame = report["frame"]
        forged.write_text(json.dumps(dict(report, frame=frame[:-1] + (
            "0" if frame[-1] != "0" else "1"))), encoding="utf-8")
        for attempt in (forged, ticket):
            code, taken = run("--store", self.bob, "--new", new_bob, "--ticket", attempt)
            self.assertEqual((code, taken["state"], taken["another_ticket_may_pass"],
                              new_bob.exists(), taken["reserve"]["keys_to_check_with"],
                              taken["reserve"]["session_state"]),
                             (13, "ticket_refused", True, False, 4, "open"))
        self.assertEqual(peek(new_alice)["session_state"], "waits_for_receipt")
        code, again = run("--store", self.alice, "--again")
        ticket.write_text(json.dumps(again), encoding="utf-8")
        code, taken = run("--store", self.bob, "--new", new_bob, "--ticket", ticket)
        receipt.write_text(json.dumps(taken), encoding="utf-8")
        self.assertEqual((code, taken["state"], taken["reserve"]["session_state"]),
                         (0, "taken", "closed_by_rollover"))
        self.assertEqual(run("--store", new_alice, "--receipt", receipt, "--new-anchor",
                             self.root / "x.anchor")[0], 2)             # Not a new store.
        code, opened = run("--store", new_alice, "--receipt", receipt)
        self.assertEqual((code, opened["state"], peek(new_bob)["session_state"]),
                         (0, "opened", "open"))
        self.assertEqual(run("--store", self.alice, "--again")[0], 2)   # Nothing to seal.
        self.assertEqual(run("--store", self.alice, "--new", self.root / "elsewhere.sqlite")[0],
                         2)                                             # One transition.

    def test_ticket_is_not_sealed_again_for_a_new_store_that_is_lost(self):
        # The issuer's new store is lost after the spending: nothing is sealed again, no key
        # is spent, and the command says that the pair needs new provisioning.
        self.fresh_pair(reserve_blocks=5)
        run = self.rollover_tools()
        new_alice = self.root / "alice-2.sqlite"
        self.assertEqual(run("--store", self.alice, "--new", new_alice)[0], 0)
        new_alice.unlink()
        code, lost = run("--store", self.alice, "--again")
        self.assertEqual((code, lost["state"], lost["reserve"]["keys_to_send_under"]),
                         (11, "needs_new_provisioning", 1))

    def test_reserve_made_at_provisioning_needs_no_route_frames(self):
        # A reserve made at provisioning, by rounds between the two stores before they leave
        # for their devices: no round frame ever travels, and a record goes over one route
        # from the first minute.
        content = sample_file(2000)
        self.source.write_bytes(content)
        self.fresh_pair(reserve_blocks=3)
        self.start_courier()
        receiver = self.spawn(["receive", "--store", str(self.bob), "--out", str(self.out),
                               "--idle", "10"] + self.one_route("r"))
        code, sent = self.finish(self.spawn(["send", "--store", str(self.alice), "--file",
                                             str(self.source)] + self.one_route("s")))
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertNotIn(KIND_SHARE, {kind for _, _, kind, _ in self.courier.seen})
        self.assertEqual((sent["reserve"]["keys_to_send_under"],
                          got["reserve"]["keys_to_check_with"],
                          sent["reserve"]["round_masks_left"]), (1, 1, 11))

    def test_sender_restart_repeats_stored_frames_and_continues(self):
        content = sample_file(4000)
        self.source.write_bytes(content)
        self.start_courier()
        receiver = self.receiver()
        code, _ = self.finish(self.sender("--stop-after", "2"))
        self.assertEqual(code, 75)
        self.assertEqual(self.published(), [])
        code, sent = self.finish(self.sender())
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual((sent["blocks_repeated_after_restart"], sent["blocks_sent"]), (2, 2))
        self.assertGreaterEqual(got["data_no_key"], 2)      # Repeats of spent keys are ignored.
        self.assertEqual(got["data_stored"], 4)

    def test_sender_restart_before_the_answer_loses_only_that_key(self):
        # LateAck.lean, restartRun: the sender stops right after it started an attempt; the
        # receiver accepts the attempt and answers; the answer finds no waiting attempt.
        content = sample_file(3000)
        self.source.write_bytes(content)
        self.start_courier()
        receiver = self.receiver("--idle", "15")
        code, _ = self.finish(self.sender("--stop-awaiting", "2"))
        self.assertEqual(code, 77)
        started = []
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            started = [name for way, route, kind, name in list(self.courier.seen)
                       if (way, kind) == ("a2b", KIND_HEADER)]
            answered = [name for way, route, kind, name in list(self.courier.seen)
                        if (way, kind) == ("b2a", KIND_CONFIRM)]
            if len(started) == 2 and started[1] in answered:
                break
            time.sleep(0.01)
        self.assertEqual(len(started), 2)
        forgotten = started[1]
        self.assertIn(forgotten, answered)
        self.assertEqual(self.published(), [])
        code, sent = self.finish(self.sender())
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        # One block was sealed before the restart; the two others went under new attempts.
        self.assertEqual((sent["blocks_repeated_after_restart"], sent["blocks_sent"],
                          sent["rounds_started"]), (1, 2, 2))
        self.assertEqual(sent["confirmations_ignored"], 1)
        self.assertEqual((got["rounds_accepted"], got["data_stored"]), (4, 3))
        # The key of the forgotten attempt stays with the receiver, unused; the sender
        # has neither that key nor the two masks the attempt produced.
        self.assertEqual((self.chunks(self.alice), self.chunks(self.bob)), ([], [forgotten]))
        left, right = children(forgotten)
        alice_masks, bob_masks = self.masks(self.alice), self.masks(self.bob)
        self.assertTrue(left in bob_masks and right in bob_masks)
        self.assertTrue(left not in alice_masks and right not in alice_masks)
        self.assertTrue(forgotten not in alice_masks and forgotten not in bob_masks)

    def test_receiver_sees_the_attempt_only_after_the_sender_restart(self):
        # Await.lean, lostRun: the attempt is sent, the sender restarts, and only then the
        # receiver processes it. Neither the receiver nor the courier runs before the
        # replacement sender has committed its own next attempt.
        content = sample_file(3000)
        self.source.write_bytes(content)
        first, second = sorted(self.masks(self.alice))[:2]
        code, _ = self.finish(self.sender("--stop-awaiting", "1"))
        self.assertEqual(code, 77)
        self.assertTrue(first not in self.masks(self.alice) and first in self.masks(self.bob))
        self.assertEqual(self.published(), [])
        sender = self.sender("--timeout", "15", "--linger", "8")
        deadline = time.monotonic() + 10
        while second in self.masks(self.alice):
            self.assertIsNone(sender.poll())
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.01)
        # Both attempts are still in the local spools.
        self.assertTrue(first in self.masks(self.bob) and second in self.masks(self.bob))
        receiver = self.receiver("--idle", "15")
        self.start_courier()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        # The answer to the forgotten attempt reached the new process and gave no key.
        self.assertEqual(sent["confirmations_ignored"], 1)
        self.assertTrue(first in self.chunks(self.bob) and first not in self.chunks(self.alice))
        self.assertEqual((got["rounds_accepted"], got["data_stored"]), (4, 3))

    def test_receiver_restart_keeps_verified_blocks(self):
        content = sample_file(4000)
        self.source.write_bytes(content)
        self.start_courier()
        receiver = self.receiver("--stop-after", "2")
        sender = self.sender("--linger", "8")
        self.assertEqual(self.finish(receiver)[0], 76)
        self.assertEqual(self.published(), [])
        receiver = self.receiver()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual(got["data_stored"], 2)

    def test_changed_source_is_refused_while_a_record_is_unfinished(self):
        self.source.write_bytes(sample_file(4000))
        self.start_courier()
        self.receiver()
        self.assertEqual(self.finish(self.sender("--stop-after", "1"))[0], 75)
        self.source.write_bytes(sample_file(4001))
        self.assertEqual(self.finish(self.sender())[0], 2)

    def test_incomplete_round_expires_without_touching_the_store(self):
        content = sample_file(2000)
        self.source.write_bytes(content)

        def policy(way, route, kind, name, data):
            return "drop" if (kind, route, name) == (KIND_SHARE, 2, 8) else "pass"

        self.start_courier(policy)
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual((sent["rounds_timed_out"], got["partial_rounds_expired"]), (1, 1))
        self.assertEqual(got["rounds_accepted"], 2)
        self.assertNotIn(8, self.masks(self.alice))     # Alice spent the mask on the attempt.
        self.assertIn(8, self.masks(self.bob))          # Bob never used it.

    def test_changed_share_is_rejected_and_the_sender_recovers(self):
        content = sample_file(1000)
        self.source.write_bytes(content)

        def policy(way, route, kind, name, data):
            if (kind, route, name) == (KIND_SHARE, 1, 8):
                return ("replace", data[:-1] + bytes([data[-1] ^ 1]))
            return "pass"

        self.start_courier(policy)
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual((got["rounds_rejected"], got["rounds_accepted"]), (1, 1))
        self.assertNotIn(8, self.masks(self.bob))       # A rejected attempt spends Bob's mask.

    def test_share_on_the_wrong_input_or_from_another_session_is_ignored(self):
        content = sample_file(1000)
        self.source.write_bytes(content)

        def policy(way, route, kind, name, data):
            if (kind, route, name) == (KIND_SHARE, 1, 8):
                other = bytes([data[0]]) + bytes(8) + data[9:]
                return ("also", 2, data) if policy.calls == 0 else ("also", 1, other)
            return "pass"

        policy.calls = 0
        self.start_courier(policy)
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)
        self.assertEqual((got["unbound_envelopes"], got["rounds_accepted"]), (1, 1))

    def test_exhausted_session_stops_with_nothing_published(self):
        self.source.write_bytes(sample_file(2000))

        def policy(way, route, kind, name, data):
            return "drop" if (kind, route) == (KIND_SHARE, 1) else "pass"

        self.start_courier(policy)
        receiver = self.receiver("--idle", "1.5")
        sender = self.sender("--timeout", "0.2", "--retries", "50")
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, sent["outcome"]), (3, "session exhausted"))
        self.assertEqual((got_code, got["outcome"]), (6, "idle timeout"))
        self.assertEqual((sent["rounds_started"], sent.get("blocks_sent", 0)), (8, 0))
        self.assertEqual(self.published(), [])
        self.assertEqual(self.masks(self.alice), [])
        self.assertEqual(self.masks(self.bob), list(range(8, 16)))

    def test_changed_data_frame_is_never_published(self):
        self.source.write_bytes(sample_file(3000))
        seen = []

        def policy(way, route, kind, name, data):
            if kind == KIND_DATA and len(seen) < 1:
                seen.append(name)
                return ("replace", data[:20] + bytes([data[20] ^ 0x40]) + data[21:])
            return "pass"

        self.start_courier(policy)
        receiver = self.receiver("--idle", "2")
        sender = self.sender("--linger", "1.5")
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        # The key of the changed block is spent, the record stays incomplete, nothing is
        # published. Delivery after such a change needs a new session in this profile.
        self.assertEqual((code, got_code), (5, 6), (sent, got))
        self.assertEqual((got["data_rejected"], got["data_stored"]), (1, 2))
        self.assertEqual(self.published(), [])

    def test_data_frames_out_of_order_are_published_in_order(self):
        content = sample_file(4000)
        self.source.write_bytes(content)
        held = []

        def policy(way, route, kind, name, data):
            if kind == KIND_DATA and not held:
                held.append(name)
                return ("hold", 0.6)
            return "pass"

        self.start_courier(policy)
        receiver, sender = self.receiver(), self.sender()
        code, sent = self.finish(sender)
        got_code, got = self.finish(receiver)
        self.assertEqual((code, got_code), (0, 0), (sent, got))
        self.assertEqual((self.out / "record-000000.bin").read_bytes(), content)


class LocalTests(unittest.TestCase):
    def test_three_different_transports(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / "source.bin"
            source.write_bytes(sample_file(6000))
            code, report = run_pair(source, Path(folder) / "out")
            self.assertEqual(code, 0, report)
            self.assertEqual(report["routes"], ["tcp", "udp", "dir"])
            self.assertTrue(report["delivered_identical"])
            self.assertEqual(report["source_sha256"], report["received_sha256"])
            with self.assertRaises(FileExistsError):
                run_pair(source, Path(folder) / "out")

    def test_run_with_strict_counting_no_status_and_anchors(self):
        # The mode in which the report's numbers are about the device's own limits and the
        # wire carries no publication count, over the three default transports. The receiver
        # leaves as soon as the record is published; the sender's last repeats find no peer
        # and are lost frames, not an error.
        with tempfile.TemporaryDirectory() as folder:
            content = sample_file(2600)
            source = Path(folder) / "source.bin"
            source.write_bytes(content)
            code, report = run_pair(source, Path(folder) / "out", PILOT_3, max_checks=50,
                                    max_answers=50, anchors=True, strict=True, status=False)
            self.assertEqual(code, 0, report)
            self.assertEqual((Path(folder) / "out" / "record-000000.bin").read_bytes(), content)
            self.assertEqual((report["routes"], report["model"]["limits_bound_the_indices"],
                              report["model"]["status_frames"]),
                             (["tcp", "udp", "dir"], True, "absent in this session"))
            self.assertEqual((report["sender"]["limits"]["answers"],
                              report["receiver"]["limits"]["checks"],
                              report["receiver"]["limits"]["counting"]), (3, 3, "presented"))
            self.assertNotIn("status_frames_sent", report["receiver"])

    def test_wide_pair_over_two_transports(self):
        with tempfile.TemporaryDirectory() as folder:
            source, target = Path(folder) / "sample", Path(folder) / "out"
            source.write_bytes(sample_file(2100))
            code, report = run_pair(source, target, PILOT_6, max_checks=50, max_answers=50,
                                    anchors=True, strict=True, status=False)
            self.assertEqual(code, 0, report)
            self.assertEqual((target / "record-000000.bin").read_bytes(), source.read_bytes())
            self.assertEqual(report["routes"], ["tcp", "udp"])
            self.assertEqual(report["receiver"]["limits"]["checks"], 3)
            self.assertEqual(report["model"]["secrecy_continued_theorem"], "Carry.pilot5_carry")

    def test_two_route_profile_over_two_transports(self):
        # IC-PILOT-4: two routes, for example a leased line and a mobile operator. The model
        # lets the adversary read one of the two in each attempt.
        with tempfile.TemporaryDirectory() as folder:
            content = sample_file(2600)
            source = Path(folder) / "source.bin"
            source.write_bytes(content)
            code, report = run_pair(source, Path(folder) / "out", PILOT_4, max_checks=50,
                                    max_answers=50, strict=True, status=False)
            self.assertEqual(code, 0, report)
            self.assertEqual((Path(folder) / "out" / "record-000000.bin").read_bytes(), content)
            self.assertEqual((report["routes"], report["profile"]),
                             (["tcp", "udp"], PILOT_4.name))
            model = report["model"]
            self.assertIn("all but one of the 2 routes", model["model"])
            self.assertEqual((model["secrecy_continued_theorem"],
                              model["secrecy_continued_formula"],
                              model["limits_bound_the_indices"]),
                             ("Carry.pilot4_carry", "(19r + 3q)/2^64", True))
            self.assertEqual((report["sender"].get("bytes_route_2", 0),
                              report["receiver"]["limits"]["checks"]), (0, 3))
        # Three routes are not this profile; one route means "spend the reserve".
        with self.assertRaises(ValueError):
            open_links(["dir:a", "dir:b", "dir:c"], "alice", PILOT_4.routes)

    def test_long_tag_profile_over_three_transports_and_from_a_reserve(self):
        # IC-PILOT-5: tags, confirmations and masks of 128 bits.
        with tempfile.TemporaryDirectory() as folder:
            content = sample_file(2100)
            source = Path(folder) / "source.bin"
            source.write_bytes(content)
            code, report = run_pair(source, Path(folder) / "out", PILOT_5, max_checks=50,
                                    max_answers=50, strict=True)
            self.assertEqual(code, 0, report)
            self.assertEqual((Path(folder) / "out" / "record-000000.bin").read_bytes(), content)
            model = report["model"]
            self.assertEqual((model["failure_formula"], model["secrecy_continued_formula"],
                              model["secrecy_continued_theorem"]),
                             ("(5r + q)/2^128 + r/2^8702", "(19r + 3q)/2^128",
                              "Carry.pilot5_carry"))
            self.assertGreaterEqual(Fraction(model["secrecy_continued_at_most"]),
                                    Fraction(22 * 50, 2 ** 128))
            self.assertLess(model["secrecy_continued_log2_at_most"], -117)
            # A reserve of this profile made at provisioning, spent over one route with
            # no round.
            alice, bob = provision_pair(Path(folder) / "stores", PILOT_5, reserve_blocks=3)
            routes = ["--route", "dir:" + str(Path(folder) / "one")]
            (Path(folder) / "got").mkdir()
            tools = [sys.executable, "-B", str(HERE / "link.py")]
            receiver = subprocess.Popen(
                tools + ["receive", "--store", str(bob), "--out", str(Path(folder) / "got"),
                         "--hold", "0.25", "--idle", "20"] + routes,
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            try:
                sent = subprocess.run(
                    tools + ["send", "--store", str(alice), "--file", str(source),
                             "--timeout", "0.5", "--linger", "4"] + routes,
                    stdout=subprocess.PIPE, timeout=120)
                got, _ = receiver.communicate(timeout=120)
            finally:
                if receiver.poll() is None:
                    receiver.kill()
                    receiver.communicate()
            self.assertEqual((sent.returncode, receiver.returncode), (0, 0),
                             (sent.stdout, got))
            self.assertEqual((Path(folder) / "got" / "record-000000.bin").read_bytes(), content)
            reserve = json.loads(sent.stdout)["reserve"]     # No round was started.
            self.assertEqual((reserve["keys_to_send_under"], reserve["round_masks_left"]),
                             (0, 11))

    def test_demonstration_of_the_reserve(self):
        # The scenario shown to a buyer, as one command over the default transports.
        with tempfile.TemporaryDirectory() as folder:
            done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "demo",
                                   "--out", str(Path(folder) / "demo")],
                                  stdout=subprocess.PIPE, timeout=300)
            report = json.loads(done.stdout)
            self.assertEqual((done.returncode, report["passed"]), (0, True), report)
            self.assertEqual([step["as_expected"] for step in report["steps"]], [True] * 4)
            self.assertEqual([step.get("one_time_keys_left", step.get("one_time_keys"))
                              for step in report["steps"]], [6, 2, 2, 0])
            again = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "demo",
                                    "--out", str(Path(folder) / "demo")],
                                   stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                   timeout=60)
            self.assertEqual(again.returncode, 2)       # It never reuses a directory.

    def test_key_supply_commands_return_the_same_keys_on_both_sides(self):
        # The commands another device's key manager would call, on a reserve made at
        # provisioning: one side hands out keys with identifiers and a grant, the other
        # checks the grant and fetches the keys by identifier.
        with tempfile.TemporaryDirectory() as folder:
            alice, bob = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)

            def keys(*arguments):
                done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "keys"]
                                      + list(arguments), stdout=subprocess.PIPE, timeout=60)
                return done.returncode, json.loads(done.stdout)

            answer = Path(folder) / "answer.json"
            code, handed = keys("--store", str(alice), "--count", "3", "--for-other",
                                str(answer))
            self.assertEqual((code, len(handed["keys"]), handed["key_size_bits"]), (0, 3, 256))
            passed = handed["for_the_other_side"]           # Identifiers and one grant.
            self.assertEqual(json.loads(answer.read_text(encoding="utf-8")), passed)
            self.assertEqual((passed["key_IDs"], len(passed["grants"])),
                             ([key["key_ID"] for key in handed["keys"]], 1))
            wanted = [item for key in handed["keys"] for item in ("--id", key["key_ID"])]
            code, early = keys("--store", str(bob), *wanted)        # Without the grant:
            self.assertEqual((code, len(early["keys"]),
                              early["reserve"]["keys_to_check_with"]),
                             (7, 0, 3))                             # nothing is cut.
            code, fetched = keys("--store", str(bob), "--answer", str(answer))
            self.assertEqual((code, same(fetched["keys"], handed["keys"])), (0, True))
            code, again = keys("--store", str(bob), *wanted[:2])
            self.assertEqual((code, len(again["keys"]), again["not_available"]),
                             (7, 0, [handed["keys"][0]["key_ID"]]))
            # Handing out and fetching are different requests; an answer is a JSON object.
            wrong = Path(folder) / "wrong.json"
            wrong.write_text("[1, 2]", encoding="utf-8")
            for arguments in (("--count", "1", *wanted[:2]), ("--for-other", str(wrong)),
                              ("--count", "1", "--answer", str(answer)),
                              ("--answer", str(wrong))):
                done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "keys",
                                       "--store", str(alice), *arguments],
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                      timeout=60)
                self.assertEqual(done.returncode, 2, arguments)
            self.assertEqual(peek(alice)["keys_for_another_cipher_cut_and_waiting"], 29)
            # Only 29 are left: the last whole key can carry no grant for itself.
            code, short = keys("--store", str(alice), "--count", "40")
            self.assertEqual((code, len(short["keys"])), (7, 29))
            self.assertEqual(short["reserve"]["keys_to_send_under"], 1)
            code, late = keys("--store", str(bob), "--grant", passed["grants"][0],
                              "--id", short["keys"][0]["key_ID"])   # The grant was checked.
            self.assertEqual((code, same(late["keys"], short["keys"][:1])), (0, True))

    def test_an_answer_of_another_session_spends_no_key_of_this_one(self):
        # Names start at 8 in every session, so a grant of another session would be, here,
        # a frame with a wrong tag under a name this session holds a key for. The command
        # gives grants to the device only with an identifier of its own session.
        with tempfile.TemporaryDirectory() as folder:
            first = provision_pair(Path(folder) / "one", PILOT_3, reserve_blocks=3)
            second = provision_pair(Path(folder) / "two", PILOT_3, reserve_blocks=3)
            code, handed = hand_out_keys(first[0], 2)
            passed = handed["for_the_other_side"]
            self.assertEqual((code, len(passed["grants"])), (0, 1))
            before = second[1].read_bytes()
            code, other = fetch_keys(second[1], passed["key_IDs"], passed["grants"])
            self.assertEqual((code, len(other["keys"]), other["not_available"]),
                             (7, 0, passed["key_IDs"]))
            self.assertEqual(second[1].read_bytes(), before)    # The store was not opened.
            code, fetched = fetch_keys(first[1], passed["key_IDs"], passed["grants"])
            self.assertEqual((code, same(fetched["keys"], handed["keys"])), (0, True))

    def test_a_key_request_is_refused_before_the_store_is_touched(self):
        # Handing out and fetching are two operations, and the command never guesses which
        # one was meant: a fetch with an empty list of identifiers on the side that hands
        # keys out hands nothing out. Whatever can be refused is refused before the store
        # is opened: not a byte of it changes.
        with tempfile.TemporaryDirectory() as folder:
            alice, bob = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            empty, taken = Path(folder) / "empty.json", Path(folder) / "taken.json"
            empty.write_text('{"key_IDs": [], "grants": []}', encoding="utf-8")
            taken.write_text("{}", encoding="utf-8")
            grant = "00" * PILOT_3.data_bytes
            name = "%s-%08x-%02x" % (peek(alice)["session"], 8, 0)
            cases = [(alice, ("--answer", str(empty))), (bob, ("--answer", str(empty))),
                     (alice, ("--grant", grant)), (bob, ("--grant", grant)),
                     (alice, ()), (bob, ()),                # Neither kind of request.
                     (alice, ("--id", name)),               # This side fetches no keys.
                     (bob, ("--count", "1")),               # This side hands none out.
                     (alice, ("--count", "0")), (alice, ("--count", "-1")),
                     (bob, ("--id", name, "--grant", "0g")),
                     (bob, ("--id", name, "--grant", grant[2:])),
                     (alice, ("--count", "1", "--for-other", str(taken))),
                     (alice, ("--count", "1", "--for-other",
                              str(Path(folder) / "missing" / "grant.json")))]
            for store, arguments in cases:
                before = store.read_bytes()
                done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "keys",
                                       "--store", str(store), *arguments],
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                      timeout=60)
                self.assertEqual((done.returncode, done.stdout), (2, b""), arguments)
                self.assertEqual(store.read_bytes(), before, arguments)
            self.assertEqual(taken.read_text(encoding="utf-8"), "{}")
            self.assertEqual([peek(store)["keys_for_another_cipher_released"]
                              for store in (alice, bob)], [0, 0])
            # Sessions that supply no keys: another mode, and a store that was given up.
            parity = Path(folder) / "parity.sqlite"
            provision(parity, "alice", bytes(PILOT_3.seed), "parity", PILOT_3)
            given_up, _ = provision_pair(Path(folder) / "gone", PILOT_3, reserve_blocks=2)
            endpoint = Endpoint(given_up)
            endpoint.abandon()
            endpoint.close()
            for store in (parity, given_up):
                before = store.read_bytes()
                done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "keys",
                                       "--store", str(store), "--count", "1"],
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                      timeout=60)
                self.assertEqual((done.returncode, done.stdout), (2, b""), store.name)
                self.assertEqual(store.read_bytes(), before, store.name)

    def test_a_failure_after_the_commit_is_never_reported_as_a_refusal(self):
        # Code 2 means that no one-time key was spent. Whatever fails after the store has
        # committed a key step ends with code 14: an error raised by the step itself after
        # its commit, as a failed anchor write would be; a store that cannot be read
        # afterwards; a report that cannot be printed after a grant was checked, although
        # no key was fetched. A second look at the store that fails does not stop a report.
        with tempfile.TemporaryDirectory() as folder:
            alice, bob = provision_pair(Path(folder), PILOT_3, reserve_blocks=6)
            printed, warned = [], []

            def warn(**fields):
                warned.append(fields)

            def broken(report):
                raise link.OutputFailed(0, 1, "the reader went away")

            real_issue, real_peek = Endpoint.issue_keys, link.peek

            def issue_then_fail(endpoint, count=1):
                real_issue(endpoint, count)
                raise RuntimeError("the anchor could not be written")

            with mock.patch.object(Endpoint, "issue_keys", issue_then_fail):
                code = deliver_keys(lambda: hand_out_keys(alice, 2), None, printed.append,
                                    warn)
            self.assertEqual((code, warned[0]["state"], warned[0]["keys_released_before"],
                              warned[0]["keys_released_after"], len(printed)),
                             (14, "committed_not_delivered", 0, 2, 0))
            looks = []

            def peek_once(path):
                looks.append(path)
                if len(looks) > 1:
                    raise sqlite3.OperationalError("the store cannot be read")
                return real_peek(path)

            with mock.patch.object(Endpoint, "issue_keys", issue_then_fail), \
                    mock.patch.object(link, "peek", peek_once):
                code = deliver_keys(lambda: hand_out_keys(alice, 2), None, printed.append,
                                    warn)
            self.assertEqual((code, warned[1]["state"], warned[1]["keys_released_before"],
                              warned[1]["keys_released_after"], len(printed)),
                             (14, "store_unreadable_after_step", 2, None, 0))
            # The line gives the counts before the step, to compare `reserve` with, and
            # says when the request may be repeated.
            self.assertEqual(warned[1]["counts_before"]["keys_for_another_cipher_released"],
                             2)
            self.assertIn("If no count moved, nothing was spent", warned[1]["meaning"])
            del looks[:]
            with mock.patch.object(link, "peek", peek_once):
                code = deliver_keys(lambda: hand_out_keys(alice, 2), None, printed.append,
                                    warn)
            report = printed[0]
            self.assertEqual((code, len(report["keys"]), report["reserve"],
                              report["keys_released_before"], report["keys_released_after"],
                              len(warned)), (0, 2, None, 4, 6, 2))
            # The fetching side: a grant changed on the way spends its carrying key, and
            # no key is fetched. The store changed, so a lost report is code 14, not 2.
            passed = report["for_the_other_side"]
            changed = bytearray.fromhex(passed["grants"][0])
            changed[100] ^= 1
            held = peek(bob)["keys_to_check_with"]
            code = deliver_keys(lambda: fetch_keys(bob, passed["key_IDs"], [changed.hex()]),
                                None, broken, warn)
            self.assertEqual((code, warned[2]["state"], warned[2]["keys_released_before"],
                              warned[2]["keys_released_after"],
                              peek(bob)["keys_to_check_with"]),
                             (14, "committed_not_delivered", 0, 0, held - 1))
            # A fetch that spends nothing and cannot print is an error before any spending.
            with self.assertRaises(link.OutputFailed):
                deliver_keys(lambda: fetch_keys(bob, passed["key_IDs"]), None, broken, warn)
            self.assertEqual((len(warned), peek(bob)["keys_to_check_with"]), (3, held - 1))

    def test_a_report_that_cannot_be_built_is_not_called_an_unreadable_store(self):
        # The step returned and its report could not be built: the step is committed and
        # nothing was delivered, whether or not the store can be read once more. If it can
        # be read, the line gives the count of released keys after the step; if not, that
        # count is null. Both end with code 14 and print nothing. A store that "cannot be
        # read" is said only of a step that failed.
        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            printed, warned, looks, real_peek = [], [], [], link.peek

            def warn(**fields):
                warned.append(fields)

            def peek_once(path):
                looks.append(path)
                if len(looks) > 1:
                    raise sqlite3.OperationalError("the store cannot be read")
                return real_peek(path)

            with mock.patch.object(link, "key_report", side_effect=KeyError("reserve")):
                code = deliver_keys(lambda: hand_out_keys(alice, 2), None, printed.append,
                                    warn)
                self.assertEqual((code, warned[0]["state"], warned[0]["keys_released_before"],
                                  warned[0]["keys_released_after"],
                                  warned[0]["report_bytes_written"], len(printed)),
                                 (14, "committed_not_delivered", 0, 2, 0, 0))
                with mock.patch.object(link, "peek", peek_once):
                    code = deliver_keys(lambda: hand_out_keys(alice, 2), None, printed.append,
                                        warn)
            self.assertEqual((code, warned[1]["state"], warned[1]["keys_released_before"],
                              warned[1]["keys_released_after"], len(printed), len(looks)),
                             (14, "committed_not_delivered", 2, None, 0, 2))
            self.assertEqual(peek(alice)["keys_for_another_cipher_released"], 4)

    def test_a_store_that_fails_in_an_unexpected_way_still_ends_with_code_14(self):
        # After a step that failed, the store is read once more. A read that fails with an
        # error of any kind, not only an error of the store, is "the store could not be
        # read": it must not leave the command as an error of the program, with another
        # exit code, after material may have moved.
        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            printed, warned, looks = [], [], []
            real_issue, real_peek = Endpoint.issue_keys, link.peek

            def issue_then_fail(endpoint, count=1):
                real_issue(endpoint, count)
                raise RuntimeError("the anchor could not be written")

            def peek_then_break(path):
                looks.append(path)
                if len(looks) > 1:
                    raise TypeError("the store has no row to read")
                return real_peek(path)

            with mock.patch.object(Endpoint, "issue_keys", issue_then_fail), \
                    mock.patch.object(link, "peek", peek_then_break):
                code = deliver_keys(lambda: hand_out_keys(alice, 2), None, printed.append,
                                    lambda **fields: warned.append(fields))
            self.assertEqual((code, warned[0]["state"], len(printed), len(looks)),
                             (14, "store_unreadable_after_step", 0, 2))
            del looks[:]
            with mock.patch.object(link, "key_report", side_effect=KeyError("reserve")), \
                    mock.patch.object(link, "peek", peek_then_break):
                code = deliver_keys(lambda: hand_out_keys(alice, 2), None, printed.append,
                                    lambda **fields: warned.append(fields))
            self.assertEqual((code, warned[1]["state"], len(printed)),
                             (14, "committed_not_delivered", 0))

    def test_a_file_for_the_other_side_that_cannot_be_closed_is_removed(self):
        # The file for the other side fails while it is written, and closing it fails once
        # more, as it does when buffered data cannot be flushed. The file is removed all
        # the same: closing and removing are separate attempts. The keys were written in
        # full, so the state is the one after which they are used as after code 0.
        report = {"keys": [{"key_ID": "00000000000000aa-00000008-00", "key": "QUJD" * 11}],
                  "keys_released_before": 0, "keys_released_after": 1,
                  "store_changed": True, "reserve": None,
                  "for_the_other_side": {"key_IDs": ["00000000000000aa-00000008-00"],
                                         "grants": []}}
        real_open = Path.open

        class Stubborn:
            def __init__(self, inner):
                self.inner, self.refused = inner, False

            def close(self):
                self.inner.close()
                if not self.refused:
                    self.refused = True
                    raise OSError("the disk is full")

            def __getattr__(self, name):
                return getattr(self.inner, name)

        with tempfile.TemporaryDirectory() as folder:
            target, warned = Path(folder) / "grant.json", []
            with mock.patch.object(Path, "open", lambda self, *args, **kwargs: Stubborn(
                    real_open(self, *args, **kwargs))), \
                    mock.patch.object(link, "write_for_other",
                                      side_effect=OSError("the disk is full")):
                code = deliver_keys(lambda: (0, report), target, lambda what: 123,
                                    lambda **fields: warned.append(fields))
            self.assertEqual((code, warned[0]["state"], warned[0]["report_bytes_written"],
                              warned[0]["report_bytes"], target.exists()),
                             (14, "delivered_on_standard_output_only", 123, 123, False))
            self.assertIn("used as after code 0", warned[0]["meaning"])

    def test_an_output_that_fails_before_its_first_byte_is_known_to_have_given_nothing(self):
        # Whatever fails before the first byte of the report is written — the report cannot
        # be put into bytes, the process has no standard output — means that no byte left:
        # the state is "not delivered", not "unknown". And an output that says "not now" is
        # waited for; it is not a failure.
        report = {"keys": [{"key_ID": "00000000000000aa-00000008-00", "key": "QUJD" * 11}],
                  "keys_released_before": 0, "keys_released_after": 1,
                  "store_changed": True, "reserve": None}
        with self.assertRaises(link.OutputFailed) as failed:
            link.emit_report(dict(report, reserve={1, 2}), lambda chunk: len(chunk))
        self.assertEqual((failed.exception.written, failed.exception.total), (0, None))
        with mock.patch.object(sys, "stdout", None):
            with self.assertRaises(link.OutputFailed) as failed:
                link.emit_report(report)
        self.assertEqual(failed.exception.written, 0)
        warned = []
        with mock.patch.object(sys, "stdout", None):
            code = deliver_keys(lambda: (0, report), None,
                                warn=lambda **fields: warned.append(fields))
        self.assertEqual((code, warned[0]["state"], warned[0]["report_bytes_written"]),
                         (14, "committed_not_delivered", 0))
        answers = [BlockingIOError(), BlockingIOError(), 3]

        def busy(descriptor, chunk):
            answer = answers.pop(0)
            if isinstance(answer, Exception):
                raise answer
            return answer

        with mock.patch.object(os, "write", busy), \
                mock.patch.object(link.select, "select", side_effect=ValueError("not here")):
            self.assertEqual(link.descriptor_writer(1)(b"abc"), 3)
        self.assertEqual(answers, [])

    def test_a_report_cut_short_after_it_began_is_a_delivery_nobody_can_place(self):
        # What the command knows about its output is how many bytes the operating system
        # took. The report here is made up, with no key of any store in it, and the output
        # takes a prefix and then fails. A failure at the very first byte means that no
        # byte left the process. A failure after that leaves a part of the report with the
        # reader, whole keys included, and the state says so instead of "not delivered".
        made_up = "QUJD" * 11
        report = {"keys": [{"key_ID": "00000000000000aa-00000008-%02x" % index,
                            "key": made_up} for index in range(24)],
                  "key_size_bits": 256, "keys_released_before": 5,
                  "keys_released_after": 29, "store_changed": True, "reserve": None}
        names = [key["key_ID"] for key in report["keys"]]
        whole = (json.dumps(report, ensure_ascii=True, indent=2) + "\n").encode("ascii")

        class Reader:
            def __init__(self, room):
                self.room, self.taken = room, b""

            def __call__(self, chunk):
                if len(self.taken) >= self.room:
                    raise BrokenPipeError("the reader went away")
                part = chunk[:self.room - len(self.taken)]
                self.taken += part
                return len(part)

        def outcome(room):
            reader, warned = Reader(room), []
            code = deliver_keys(lambda: (0, report), None,
                                lambda what: link.emit_report(what, reader),
                                lambda **fields: warned.append(fields))
            return code, reader.taken, warned

        code, taken, warned = outcome(0)
        self.assertEqual((code, taken, warned[0]["state"], warned[0]["report_bytes_written"],
                          warned[0]["report_bytes"], warned[0]["key_IDs"]),
                         (14, b"", "committed_not_delivered", 0, len(whole), names))
        self.assertIn("no byte of its report left this process", warned[0]["meaning"])
        for room in (1, 700, len(whole) - 2, len(whole) - 1):
            code, taken, warned = outcome(room)
            self.assertEqual((code, taken, warned[0]["state"],
                              warned[0]["report_bytes_written"], warned[0]["key_IDs"],
                              warned[0]["keys_released_before"],
                              warned[0]["keys_released_after"]),
                             (14, whole[:room], "committed_delivery_unknown", room, names,
                              5, 29))
            self.assertNotIn("nobody", warned[0]["meaning"])
            self.assertIn("Use no key of this step", warned[0]["meaning"])
            if room < len(whole) - 1:
                # A report cut inside is not a JSON document: a consumer that parses can
                # tell.
                with self.assertRaises(ValueError):
                    json.loads(taken.decode("ascii"))
            else:
                # Only the last line break is missing. The reader holds a complete
                # document and the command does not know it: the exit code decides, and
                # no key of a step that ended with code 14 is used.
                self.assertEqual(json.loads(taken.decode("ascii")), report)
        # 700 bytes of this report hold whole key values.
        self.assertIn(('"key": "%s"' % made_up).encode("ascii"), whole[:700])
        code, taken, warned = outcome(len(whole))
        self.assertEqual((code, json.loads(taken.decode("ascii")), warned), (0, report, []))
        # An output that fails without saying how far it got is treated the same way.
        warned = []

        def silent_failure(what):
            raise BrokenPipeError("the reader went away")

        code = deliver_keys(lambda: (0, report), None, silent_failure,
                            lambda **fields: warned.append(fields))
        self.assertEqual((code, warned[0]["state"], warned[0]["report_bytes_written"]),
                         (14, "committed_delivery_unknown", None))
        # The diagnostic line never carries a key.
        self.assertNotIn(made_up, json.dumps(warned))

    def test_a_diagnostic_channel_that_fails_keeps_code_14(self):
        # After a committed step the exit code is 14 whether or not the line on standard
        # error can be written: a failing diagnostic channel must not turn 14 into the
        # code 2 of a refusal.
        report = {"keys": [{"key_ID": "00000000000000aa-00000008-00", "key": "QUJD" * 11}],
                  "keys_released_before": 0, "keys_released_after": 1,
                  "store_changed": True, "reserve": None}

        def no_output(what):
            raise link.OutputFailed(0, 1, "the reader went away")

        def no_diagnostics(**fields):
            raise BrokenPipeError("nobody reads standard error")

        self.assertEqual(deliver_keys(lambda: (0, report), None, no_output, no_diagnostics),
                         14)

        class Gone:
            def write(self, text):
                raise BrokenPipeError("nobody reads standard error")

            def flush(self):
                raise BrokenPipeError("nobody reads standard error")

            def fileno(self):
                raise ValueError("no descriptor")

        with mock.patch.object(sys, "stderr", Gone()):
            link.warn_committed(state="committed_not_delivered")
            self.assertEqual(deliver_keys(lambda: (0, report), None, no_output), 14)
        # The command itself, with nobody on standard output and nobody on standard error.
        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            target = Path(folder) / "grant.json"
            out, err = closed_pipe(), closed_pipe()
            try:
                child = subprocess.Popen([sys.executable, "-B", str(HERE / "link.py"),
                                          "keys", "--store", str(alice), "--count", "2",
                                          "--for-other", str(target)],
                                         stdout=out, stderr=err)
            finally:
                os.close(out)
                os.close(err)
            self.assertEqual(child.wait(timeout=60), 14)
            self.assertFalse(target.exists())
            self.assertEqual(peek(alice)["keys_for_another_cipher_released"], 2)

    def test_a_reader_that_takes_a_part_of_a_real_report_leaves_code_14(self):
        # The command itself on a real pipe. The report of 1,200 keys is larger than a pipe
        # holds; the reader takes its first 1,000 bytes, which hold whole keys, and goes
        # away. The command ends with 14 and says that it cannot place the delivery; the
        # line on standard error names every key of the step, and the next request returns
        # other keys. Nothing the reader took is printed here.
        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3, reserve_blocks=40)
            child = subprocess.Popen([sys.executable, "-B", str(HERE / "link.py"), "keys",
                                      "--store", str(alice), "--count", "1200"],
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            taken = len(child.stdout.read(1000))
            child.stdout.close()
            said = child.stderr.read().decode("utf-8")
            child.stderr.close()
            self.assertEqual((child.wait(timeout=120), taken), (14, 1000))
            state = json.loads(said.strip().splitlines()[-1])
            self.assertEqual((state["state"], state["keys_released_before"],
                              state["keys_released_after"], len(set(state["key_IDs"]))),
                             ("committed_delivery_unknown", 0, 1200, 1200))
            self.assertTrue(1000 <= state["report_bytes_written"] < state["report_bytes"])
            self.assertEqual(peek(alice)["keys_for_another_cipher_released"], 1200)
            code, following = hand_out_keys(alice, 2)
            self.assertEqual((code, following["keys_released_before"]), (0, 1200))
            self.assertFalse(set(key["key_ID"] for key in following["keys"])
                             & set(state["key_IDs"]))

    def test_code_0_says_the_report_was_written_not_that_it_was_read(self):
        # Code 0 means that the operating system took every byte of the report. Here the
        # report goes to the null device, which no consumer reads: the command still ends
        # with 0, and the keys have left the store. Whether a consumer holds them is the
        # consumer's own check.
        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            with open(os.devnull, "wb") as nowhere:
                code = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "keys",
                                       "--store", str(alice), "--count", "1"],
                                      stdout=nowhere, stderr=subprocess.PIPE,
                                      timeout=60).returncode
            self.assertEqual(code, 0)
            self.assertEqual(peek(alice)["keys_for_another_cipher_released"], 1)

    def test_identifiers_are_not_authenticated_within_a_granted_data_key(self):
        # A grant names data keys, and every key of a granted data key can be fetched. An
        # identifier changed on the way to another key of the same data key returns that
        # other key, under its own identifier: the consuming devices compare identifiers.
        # Nobody else learns a key: it is the key the sender hands out under that
        # identifier later.
        with tempfile.TemporaryDirectory() as folder:
            alice, bob = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            code, handed = hand_out_keys(alice, 1)
            passed = handed["for_the_other_side"]
            changed = passed["key_IDs"][0][:-2] + "05"
            code, got = fetch_keys(bob, [changed], passed["grants"])
            self.assertEqual((code, [key["key_ID"] for key in got["keys"]]), (0, [changed]))
            self.assertFalse(same(got["keys"][0]["key"], handed["keys"][0]["key"]))
            code, later = hand_out_keys(alice, 5)
            self.assertTrue(same(later["keys"][-1], got["keys"][0]))

    def test_a_key_step_that_cannot_deliver_its_result_says_so(self):
        # Three outcomes an operator can tell apart: refused before anything was spent,
        # delivered, and committed without delivery. The keys are written only to standard
        # output; when that fails after the step, they are lost and the next request
        # returns other keys. When only the file for the other side fails, the printed
        # report holds what the file would.
        with tempfile.TemporaryDirectory() as folder:
            alice, bob = provision_pair(Path(folder), PILOT_3, reserve_blocks=4)
            target, printed, warned = Path(folder) / "grant.json", [], []

            def broken(report):
                raise link.OutputFailed(0, 1, "the reader went away")

            def warn(**fields):
                warned.append(fields)

            code = deliver_keys(lambda: hand_out_keys(alice, 2), target, broken, warn)
            self.assertEqual((code, warned[0]["state"], warned[0]["keys_released_before"],
                              warned[0]["keys_released_after"]),
                             (14, "committed_not_delivered", 0, 2))
            self.assertFalse(target.exists())       # Nothing is left for the other side.
            self.assertEqual(peek(alice)["keys_for_another_cipher_released"], 2)
            with mock.patch.object(link, "write_for_other", side_effect=OSError("disk full")):
                code = deliver_keys(lambda: hand_out_keys(alice, 2), target, printed.append,
                                    warn)
            second = printed[0]
            self.assertEqual((code, warned[1]["state"], second["keys_released_before"],
                              second["keys_released_after"], target.exists()),
                             (14, "delivered_on_standard_output_only", 2, 4, False))
            code = deliver_keys(lambda: hand_out_keys(alice, 2), target, printed.append, warn)
            third = printed[1]
            self.assertEqual((code, len(warned), third["keys_released_after"]), (0, 2, 6))
            self.assertEqual(json.loads(target.read_text(encoding="utf-8")),
                             third["for_the_other_side"])
            names = [key["key_ID"] for report in (second, third) for key in report["keys"]]
            self.assertEqual(len(set(names)), 4)    # No key is in two answers.
            # The report that was printed is enough for the other side.
            passed = second["for_the_other_side"]
            code, fetched = fetch_keys(bob, passed["key_IDs"], passed["grants"])
            self.assertEqual((code, same(fetched["keys"], second["keys"])), (0, True))
            # The same on the fetching side: its keys left the store and reached nobody.
            passed = third["for_the_other_side"]
            code = deliver_keys(lambda: fetch_keys(bob, passed["key_IDs"], passed["grants"]),
                                None, broken, warn)
            self.assertEqual((code, warned[2]["state"], warned[2]["keys_released_before"],
                              warned[2]["keys_released_after"]),
                             (14, "committed_not_delivered", 2, 4))
            code, late = fetch_keys(bob, passed["key_IDs"], passed["grants"])
            self.assertEqual((code, len(late["keys"]), late["not_available"]),
                             (7, 0, passed["key_IDs"]))
            # A refusal moves nothing, and the file it reserved is gone.
            with self.assertRaises(ValueError):
                deliver_keys(lambda: hand_out_keys(bob, 1), Path(folder) / "other.json",
                             printed.append, warn)
            self.assertFalse((Path(folder) / "other.json").exists())
            self.assertEqual((len(printed), len(warned)), (2, 3))

    def test_keys_whose_report_cannot_be_printed_end_with_code_14(self):
        # The command itself, with a reader that goes away before the report is printed.
        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            target = Path(folder) / "grant.json"
            out = closed_pipe()
            try:
                child = subprocess.Popen([sys.executable, "-B", str(HERE / "link.py"),
                                          "keys", "--store", str(alice), "--count", "2",
                                          "--for-other", str(target)],
                                         stdout=out, stderr=subprocess.PIPE)
            finally:
                os.close(out)
            said = child.stderr.read().decode("utf-8")
            child.stderr.close()
            self.assertEqual(child.wait(timeout=60), 14, said)
            state = json.loads(said.strip().splitlines()[-1])
            self.assertEqual((state["state"], state["keys_released_before"],
                              state["keys_released_after"]),
                             ("committed_not_delivered", 0, 2))
            self.assertFalse(target.exists())
            self.assertEqual(peek(alice)["keys_for_another_cipher_released"], 2)

    def test_an_interrupted_key_step_shows_in_the_count_of_released_keys(self):
        # A process that dies between the step and its output returns no code. The step is
        # taken here at the device and its result dropped, as a kill would do. The store
        # then tells: its count of released keys is ahead of the last answer the operator
        # holds, and the next answer starts from that count with other keys.
        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            code, first = hand_out_keys(alice, 1)
            self.assertEqual((code, first["keys_released_before"],
                              first["keys_released_after"]), (0, 0, 1))
            endpoint = Endpoint(alice)
            lost, _ = endpoint.issue_keys(2)
            endpoint.close()
            done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "reserve",
                                   "--store", str(alice)], stdout=subprocess.PIPE, timeout=60)
            self.assertEqual(json.loads(done.stdout)["keys_for_another_cipher_released"], 3)
            code, following = hand_out_keys(alice, 1)
            self.assertEqual((code, following["keys_released_before"],
                              following["keys_released_after"]), (0, 3, 4))
            self.assertNotIn(following["keys"][0]["key_ID"],
                             [first["keys"][0]["key_ID"]] + [name for name, _ in lost])

    def test_counts_of_a_report_are_its_own_when_the_store_is_served_in_turn(self):
        # The count before a step is read before the store is opened. Served in turn, two
        # requests report adjoining intervals, and the count in `reserve` of each report is
        # its `keys_released_after`. Two requests that both took their first look before
        # either took its step are replayed here in one process. Each report still lists
        # the keys of its own step and no key is in two reports; the two intervals are the
        # same; and the later report shows it, because its `reserve` is ahead of its
        # `keys_released_after`.
        def counts(report):
            return (report["keys_released_before"], report["keys_released_after"],
                    report["reserve"]["keys_for_another_cipher_released"])

        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3, reserve_blocks=3)
            in_turn = [hand_out_keys(alice, 2)[1] for _ in range(2)]
            self.assertEqual([counts(report) for report in in_turn], [(0, 2, 2), (2, 4, 4)])
            looks = [link.key_supply_state(alice, "alice") for _ in range(2)]
            together = []
            for before in looks:
                pairs, grants = link.key_step(alice, None, before,
                                              lambda endpoint: endpoint.issue_keys(2))
                together.append(link.key_report(alice, before, pairs, grants))
            self.assertEqual([counts(report) for report in together], [(4, 6, 6), (4, 6, 8)])
            names = [key["key_ID"] for report in in_turn + together for key in report["keys"]]
            self.assertEqual((len(names), len(set(names))), (8, 8))

    def test_run_command_with_relative_paths_and_a_fresh_output_directory(self):
        with tempfile.TemporaryDirectory() as folder:
            content = sample_file(3000)
            (Path(folder) / "source.bin").write_bytes(content)
            done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "run",
                                   "--file", "source.bin", "--out", "fresh/out"],
                                  cwd=folder, stdout=subprocess.PIPE, timeout=120)
            self.assertEqual(done.returncode, 0, done.stdout)
            self.assertTrue(json.loads(done.stdout)["delivered_identical"])
            published = Path(folder) / "fresh" / "out" / "record-000000.bin"
            self.assertEqual(published.read_bytes(), content)

    def test_reports_name_the_profile_the_model_and_the_kind_of_each_bound(self):
        million = 10 ** 6
        strict = limits_report(PILOT_3, million, million, strict=True, status=False)
        self.assertEqual((strict["failure_formula"], strict["secrecy_stopped_formula"],
                          strict["secrecy_continued_formula"]),
                         ("(5r + q)/2^64 + r/2^8446", "(9r + q)/2^64", "(19r + 3q)/2^64"))
        self.assertTrue(strict["limits_bound_the_indices"])
        # Printed numbers are rounded up, never down.
        self.assertEqual((strict["failure_at_most"], strict["secrecy_stopped_at_most"],
                          strict["secrecy_continued_at_most"]),
                         ("3.26E-13", "5.43E-13", "1.20E-12"))
        self.assertGreaterEqual(Fraction(strict["secrecy_stopped_at_most"]),
                                Fraction(10 * million, 2 ** 64))
        self.assertGreaterEqual(Fraction(strict["secrecy_continued_at_most"]),
                                Fraction(22 * million, 2 ** 64))
        self.assertGreaterEqual(2 ** strict["secrecy_continued_log2_at_most"],
                                22 * million / 2 ** 64)
        self.assertNotIn("publication count", strict["visible_and_not_covered"])
        loose = limits_report(PILOT_3, million, million)
        self.assertFalse(loose["limits_bound_the_indices"])
        self.assertIn("publication count", loose["visible_and_not_covered"])
        open_ended = limits_report(PILOT_3, None, None)
        self.assertTrue(open_ended["numbers"].startswith("none"))
        self.assertNotIn("secrecy_stopped_at_most", open_ended)
        # The profile with a public round tag gets its own observer model and no statement
        # about the content.
        second = limits_report(PILOT_2, million, million, strict=True)
        self.assertEqual(second["failure_theorem"], "Await.toeplitz_await")
        self.assertNotEqual(second["model"], strict["model"])
        self.assertIn("IC-PILOT-3", second["secrecy_note"])
        self.assertTrue(all("secrecy_stopped" not in key and "secrecy_continued" not in key
                            for key in second))
        self.assertNotIn("failure_formula", limits_report(PILOT_1, 5, 5))
        # The commands print this very report.
        with tempfile.TemporaryDirectory() as folder:
            done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "provision",
                                   str(Path(folder) / "stores"), "--max-checks", str(million),
                                   "--max-answers", str(million), "--strict-count",
                                   "--no-status"], stdout=subprocess.PIPE, timeout=60)
            self.assertEqual(json.loads(done.stdout)["model"], strict)
            source = Path(folder) / "source.bin"
            source.write_bytes(sample_file(1500))
            code, report = run_pair(source, Path(folder) / "out", PILOT_3)
            self.assertEqual((code, report["model"]), (0, open_ended))
        # The texts next to the code quote the same formulas.
        table = (HERE / "TRANSITIONS.md").read_text(encoding="utf-8")
        for key in ("failure_formula", "secrecy_stopped_formula", "secrecy_continued_formula",
                    "secrecy_stopped_theorem", "secrecy_continued_theorem"):
            self.assertIn(strict[key], table, key)
        site = HERE.parent / "docs" / "SITE_PROFILE.md"
        if site.exists():
            text = site.read_text(encoding="utf-8")
            self.assertIn("(9r + q)/2^64", text)
            self.assertIn("(19r + 3q)/2^64", text)
            self.assertNotIn("9R + 2Q", text)

    def test_reports_at_the_edges_of_the_limits(self):
        # The logarithm marked "at most" is never below the exact one: for one check and
        # three answers the bound is 2^-61 plus a positive term, so -61.0 would be too low.
        for profile, exact in ((PILOT_3, -61), (PILOT_4, -61), (PILOT_5, -125), (PILOT_6, -125)):
            report = limits_report(profile, 1, 3, strict=True, status=False)
            self.assertGreater(report["failure_log2_at_most"], exact)
            self.assertLessEqual(report["failure_log2_at_most"], exact + 0.01)
        million = limits_report(PILOT_3, 10 ** 6, 10 ** 6, strict=True, status=False)
        self.assertEqual(million["failure_log2_at_most"], -41.48)
        # Zero limits give a zero bound and no logarithm, not an error.
        zero = limits_report(PILOT_3, 0, 0, strict=True, status=False)
        self.assertEqual((zero["failure_at_most"], zero["failure_log2_at_most"]), ("0", None))
        # The budget refuses negative limits, has no rate at zero capacity, and does not plan
        # more starts than the round names of a session allow.
        self.assertRaises(ValueError, budget, PILOT_3, 100, -1, 1)
        self.assertNotIn("seconds_until_the_session_is_used_up", budget(PILOT_3, 100, 0, 1))
        self.assertEqual(budget(PILOT_3, 100, 3 * 10 ** 9, 3 * 10 ** 9)
                         ["rounds_per_session_at_most"], 2 ** 31 - 8)

    def test_limits_a_store_cannot_hold_are_refused_before_any_folder_is_made(self):
        self.assertRaises(ValueError, link.check_limits, 2 ** 63, 1, True)
        link.check_limits(2 ** 63 - 1, 2 ** 63 - 1, True)
        link.check_limits(2 ** 63, 1)   # the calculator has no store
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "stores"
            for limits in (("9223372036854775808", "1"), ("1", "9223372036854775808"),
                           ("-1", "1")):
                done = subprocess.run([sys.executable, "-B", str(HERE / "link.py"), "provision",
                                       str(target), "--max-checks", limits[0],
                                       "--max-answers", limits[1], "--strict-count",
                                       "--no-status"], stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, timeout=60)
                self.assertEqual(done.returncode, 2, limits)
                self.assertFalse(target.exists(), limits)

    def test_batch_size_and_yield_of_a_reserve(self):
        # One reserve of 12 confirmed rounds, none set aside for rollover: one request for
        # 352 keys yields 352 matching 256-bit keys with one grant; requests for 32 keys
        # yield 192 with six grants, because every grant takes a whole block.
        for profile in (PILOT_3, PILOT_4, PILOT_5, PILOT_6):
            for batch, expected in ((352, (352, 1)), (32, (192, 6))):
                with tempfile.TemporaryDirectory() as folder:
                    alice, bob = link.provision_pair(folder, profile, 12, 12, strict=True,
                                                     status=False, reserve_blocks=12)
                    names, grants = set(), 0
                    for _ in range(13):
                        code, issued = hand_out_keys(alice, batch)
                        if not issued["keys"]:
                            self.assertEqual(code, 7)
                            break
                        self.assertEqual(code, 0)
                        document = issued["for_the_other_side"]
                        grants += len(document["grants"])
                        code, taken = fetch_keys(bob, document["key_IDs"], document["grants"])
                        self.assertEqual((code, taken["keys"]), (0, issued["keys"]))
                        for item in taken["keys"]:
                            self.assertEqual(len(base64.b64decode(item["key"])), 32)
                            self.assertNotIn(item["key_ID"], names)
                            names.add(item["key_ID"])
                    else:
                        self.fail("the reserve did not run out")
                    self.assertEqual((len(names), grants), expected, (profile.name, batch))

    def test_budget_of_the_profile(self):
        report = budget(PILOT_3, 100, 10 ** 6, 10 ** 6)
        self.assertEqual((report["secret_random_bytes_per_round"],
                          report["file_bytes_per_round"],
                          report["preloaded_secret_bytes_per_device"]), (3184, 1018, 2160))
        self.assertEqual((report["secret_random_mbit_s_needed"],
                          report["file_gib_per_session_at_most"]), ("312.8", "0.9481"))
        # Two routes take a third less secret randomness; longer tags take a little more.
        two, long_tag = (budget(profile, 100, 10 ** 6, 10 ** 6) for profile in (PILOT_4, PILOT_5))
        self.assertEqual((two["secret_random_bytes_per_round"],
                          two["secret_random_mbit_s_needed"],
                          two["wire_bytes_per_round_with_envelopes"]), (2120, "208.3", 3224))
        self.assertEqual((long_tag["secret_random_bytes_per_round"],
                          long_tag["secret_random_mbit_s_needed"],
                          long_tag["preloaded_secret_bytes_per_device"]), (3296, "323.8", 2272))
        # The sender draws exactly that many secret bytes for one round.
        with tempfile.TemporaryDirectory() as folder:
            alice, _ = provision_pair(Path(folder), PILOT_3)
            endpoint, drawn = Endpoint(alice), []
            try:
                endpoint.start(8, lambda width: drawn.append(width) or bytes(width))
            finally:
                endpoint.close()
            self.assertEqual((drawn, endpoint.capacity),
                             ([report["secret_random_bytes_per_round"]],
                              report["file_bytes_per_round"]))

    def test_envelope_binds_session_and_input(self):
        session = bytes(range(8))
        data = envelope(KIND_HEADER, session, 0, b"frame")
        self.assertEqual(open_envelope(data, session, 0), (KIND_HEADER, b"frame"))
        self.assertIsNone(open_envelope(data, session, 1))
        self.assertIsNone(open_envelope(data, bytes(8), 0))
        self.assertIsNone(open_envelope(data[:9], session, 0))

    def test_block_encoding_round_trip_and_rejections(self):
        for size in (PILOT_1.block, PILOT_2.block):
            for seq, last, body in [(0, True, b""), (70000, False, bytes(i % 251 for i in range(size - 6))),
                                    ((1 << 32) - 1, True, b"\0\0\0")]:
                text = encode_block(size, seq, last, body)
                self.assertEqual((len(text), decode_block(size, text)), (size, (seq, last, body)))
            with self.assertRaises(ValueError):
                encode_block(size, 0, True, bytes(size - 5))
            with self.assertRaises(ValueError):
                encode_block(size, 1 << 32, True, b"")
            text = encode_block(size, 5, True, b"ab")
            self.assertIsNone(decode_block(size, text[:-1] + b"\x01"))
            self.assertIsNone(decode_block(size, text + b"\0"))
            long_body = (size - 5).to_bytes(2, "big")
            self.assertIsNone(decode_block(size, text[:4] + long_body + text[6:]))

    def test_released_is_a_prefix_for_every_order_and_subset(self):
        records = [b"abcdefg", b"", b"hij"]
        blocks = [(0, False, b"abc"), (1, False, b"def"), (2, True, b"g"), (3, True, b""),
                  (4, True, b"hij")]
        self.assertEqual(released(reversed(blocks)), records)
        self.assertEqual(released(blocks + blocks), records)
        for mask in range(1 << len(blocks)):
            chosen = [block for bit, block in enumerate(blocks) if mask >> bit & 1]
            got = released(reversed(chosen))
            self.assertEqual(got, records[:len(got)])
        self.assertEqual(released([blocks[0], blocks[2], blocks[3]]), [])

    def test_record_vectors_match_lean(self):
        vectors = json.loads((HERE / "vectors-records.json").read_text(encoding="utf-8"))
        self.assertEqual((len(vectors["blocks"]), len(vectors["streams"])), (4, 4))
        for item in vectors["blocks"]:
            body, text = bytes.fromhex(item["body"]), bytes.fromhex(item["text"])
            self.assertEqual(encode_block(item["size"], item["seq"], item["last"], body), text)
            self.assertEqual(decode_block(item["size"], text), (item["seq"], item["last"], body))
        for item in vectors["streams"]:
            arrived = [(b["seq"], b["last"], bytes.fromhex(b["body"])) for b in item["blocks"]]
            self.assertEqual([record.hex() for record in released(arrived)], item["released"])

    def test_stores_of_two_sessions_do_not_mix(self):
        with tempfile.TemporaryDirectory() as folder:
            first = provision_pair(Path(folder) / "one")
            second = provision_pair(Path(folder) / "two")
            a, b = Endpoint(first[0]), Endpoint(second[1])
            try:
                self.assertNotEqual(a.session, b.session)
                self.assertIsNone(b.receive_round(a.start(8)))
            finally:
                a.close()
                b.close()

    def test_block_step_is_atomic_with_the_key(self):
        with tempfile.TemporaryDirectory() as folder:
            paths = [Path(folder) / name for name in ("a.sqlite", "b.sqlite")]
            seed = bytes(range(256)) * 9
            for path, role in zip(paths, ("alice", "bob")):
                provision(path, role, seed[:PILOT_2.seed], "alice-to-bob", PILOT_2, b"sessionA")
            a, b = Endpoint(paths[0]), Endpoint(paths[1])
            try:
                self.assertIsNone(a.ready_chunk())
                self.assertTrue(a.confirm(b.receive_round(a.start(8))))
                self.assertEqual(a.ready_chunk(), 8)
                with self.assertRaises(ValueError):
                    a.send_block(8, True, bytes(a.capacity + 1))
                self.assertEqual(a.ready_chunk(), 8)        # A refused block spends no key.
                seq, frame = a.send_block(8, True, b"tail\0\0")
                self.assertEqual((seq, a.send_block(8, True, b"x"), a.outbox()),
                                 (0, None, [frame]))
                self.assertEqual(b.receive_block(frame), "stored")
                self.assertEqual(b.receive_block(frame), "no-key")
                target = Path(folder) / "out"
                target.mkdir()
                self.assertEqual([path.read_bytes() for path in b.publish(target)],
                                 [b"tail\0\0"])
                self.assertEqual((b.publish(target), b.published()), ([], 1))
            finally:
                a.close()
                b.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
