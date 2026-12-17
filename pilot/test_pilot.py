import hashlib
import json
import random
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from fractions import Fraction

from oem_pilot import (Endpoint, EntropyPool, EntropyShort, MatrixHash, next_label,
                       PILOT_1, PILOT_2, PILOT_3, PILOT_4, PILOT_5, PILOT_6,
                       PROFILES,
                       CONTROL_PREFIX, KEY_BYTES, RoundFrames, SessionClosed, SessionLimit,
                       ToeplitzHash, receipt_cut, receipt_parts, receipt_shape, receipt_tags,
                       staged,
                       children, demo,
                       pack_text,
                       parse_frame, peek, provision, risk_report, transfer_file, unpack_text,
                       wire_id, xor_bytes)


HERE = Path(__file__).resolve().parent
VECTOR_FILES = {PILOT_1.name: "vectors.json", PILOT_2.name: "vectors-2.json",
                PILOT_3.name: "vectors-3.json", PILOT_4.name: "vectors-4.json",
                PILOT_5.name: "vectors-5.json", PILOT_6.name: "vectors-6.json"}


def public_bytes(offset, count):
    return bytes((37 + 73 * i + 19 * (i // 7) + i // 251) % 256
                 for i in range(offset, offset + count))


def expected_vectors(profile):
    return json.loads((HERE / VECTOR_FILES[profile.name]).read_text(encoding="utf-8"))


def unveiled(profile, batch):
    """Header and route frames as a profile with a public header sends them."""
    if not profile.veiled:
        return batch.header, batch.routes
    cut = 4 + profile.raw
    tag = bytes(profile.tag)
    for route in batch.routes:
        tag = xor_bytes(tag, route[cut:])
    return batch.routes[0][:4] + tag, tuple(route[:cut] for route in batch.routes)


def with_changed_tag(profile, batch):
    """The same frames with one bit of the round tag flipped."""
    if not profile.veiled:
        return RoundFrames(batch.header[:-1] + bytes([batch.header[-1] ^ 1]), batch.routes)
    last = batch.routes[-1]
    return RoundFrames(b"", batch.routes[:-1] + (last[:-1] + bytes([last[-1] ^ 1]),))


class PilotCase:
    """Checks shared by both wire profiles. Subclasses set `profile` and its fixed sizes."""

    profile = None
    round_bytes = data_bytes = seed_bytes = text_bytes = None
    file_sizes = ()

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.alice_path, self.bob_path = (Path(folder.name) / (r + ".sqlite")
                                          for r in ("alice", "bob"))
        seed = public_bytes(0, self.profile.seed)
        for path, role in ((self.alice_path, "alice"), (self.bob_path, "bob")):
            provision(path, role, seed, profile=self.profile)
        self.a = self.open_endpoint(self.alice_path)
        self.b = self.open_endpoint(self.bob_path)

    def open_endpoint(self, path):
        endpoint = Endpoint(path)
        self.addCleanup(endpoint.close)
        return endpoint

    def test_profile_sizes(self):
        self.assertEqual((self.profile.round_bytes, self.profile.data_bytes, self.profile.seed),
                         (self.round_bytes, self.data_bytes, self.seed_bytes))
        self.assertIs(self.a.profile, self.profile)

    def test_public_vectors_match_lean(self):
        reports = []
        for name, offset, sender, recipient in [(8, 10000, self.a, self.b),
                                                 (17, 20000, self.b, self.a)]:
            batch = self.a.start(name, lambda size: public_bytes(offset, size))
            ack = self.b.receive_round(batch)
            self.assertTrue(self.a.confirm(ack))
            message = public_bytes(offset + self.profile.routes * self.profile.raw,
                                   self.profile.block)
            packet = sender.send_data(name, message)
            self.assertEqual(recipient.receive_data(packet), message)
            reports.append({
                "id": wire_id(name).hex(), "children": [wire_id(k).hex() for k in children(name)],
                "direction": sender.role + "-to-" + recipient.role,
                "header": batch.header.hex(), "shares": [route.hex() for route in batch.routes],
                "ack": ack.hex(), "plaintext": message.hex(), "data": packet.hex()})
        self.assertEqual({"profile": self.profile.name, "rounds": reports},
                         expected_vectors(self.profile))

    def test_delayed_duplicate_ack_and_both_restarts(self):
        report = demo("Reserve", self.profile)
        self.assertEqual(report["message"], "Reserve")
        self.assertEqual((report["endpoints_reopened"], report["messages_delivered"],
                          report["data_duplicates_ignored"], report["closed_acks_ignored"]),
                         (2, 2, 2, 2))
        self.assertEqual((report["bytes_per_confirmed_round"], report["bytes_per_data_frame"],
                          report["preprovisioned_secret_bytes"]),
                         (self.round_bytes, self.data_bytes, self.seed_bytes))

    def test_unsigned_network_order_and_depth_limit(self):
        for name in [8, 255, 256, 65535, 65536, (1 << 31) - 1, 1 << 31, (1 << 32) - 1]:
            self.assertEqual(parse_frame(wire_id(name), 0)[0], name)
        for bad in [b"", b"\x00\x00\x07", b"\x00\x00\x00\x07", b"\x00" * 5]:
            with self.assertRaises(ValueError):
                parse_frame(bad, 0)
        name = 15
        for _ in range(28):
            self.assertTrue(self.a.confirm(self.b.receive_round(self.a.start(name))))
            name = 2 * name + 1
        self.assertEqual(name, (1 << 32) - 1)
        with self.assertRaises(ValueError):
            self.a.start(name)
        self.assertEqual(self.a.db.execute("SELECT count(*) FROM masks WHERE name=?",
                                           (name,)).fetchone(), (1,))
        self.assertIsNotNone(self.a.start(8))

    def test_rejection_spends_mask_and_mismatch_closes_wait(self):
        batch = self.a.start(8)
        self.assertIsNone(self.b.receive_round(with_changed_tag(self.profile, batch)))
        self.assertIsNone(self.b.receive_round(batch))
        batch = self.a.start(9)
        ack = self.b.receive_round(batch)
        wrong = ack[:-1] + bytes([ack[-1] ^ 1])
        self.assertFalse(self.a.confirm(wrong))
        self.assertFalse(self.a.confirm(ack))
        self.assertIsNone(self.a.start(18))

    def test_single_bit_change_in_any_share_is_rejected(self):
        # Every route frame is covered by the round tag: flip one bit in each share in turn.
        for route, name in enumerate((8, 9, 10)[:self.profile.routes]):
            batch = self.a.start(name)
            routes = list(batch.routes)
            changed = bytearray(routes[route])
            changed[4 + (route * 211) % self.profile.raw] ^= 0x10
            routes[route] = bytes(changed)
            self.assertIsNone(self.b.receive_round(RoundFrames(batch.header, tuple(routes))))

    def test_bad_frame_or_wrong_direction_does_not_spend_valid_material(self):
        block = self.profile.block
        with self.assertRaises(ValueError):
            self.a.start(8, lambda _: b"too short")
        batch = self.a.start(8)
        with self.assertRaises(ValueError):
            self.b.receive_round(RoundFrames(batch.header, batch.routes[:-1]))
        mixed = (wire_id(9) + batch.routes[0][4:],) + batch.routes[1:]
        with self.assertRaises(ValueError):
            self.b.receive_round(RoundFrames(batch.header, mixed))
        self.assertTrue(self.a.confirm(self.b.receive_round(batch)))
        with self.assertRaises(ValueError):
            self.b.send_data(8, bytes(block))
        with self.assertRaises(ValueError):
            self.a.send_data(8, bytes(block - 1))
        packet = self.a.send_data(8, bytes(block))
        with self.assertRaises(ValueError):
            self.a.receive_data(packet)
        with self.assertRaises(ValueError):
            self.b.receive_data(packet[:-1])
        self.assertEqual(self.b.receive_data(packet), bytes(block))
        self.assertIsNone(self.a.send_data(8, bytes(block)))

    def test_data_verification_consumes_the_chunk_on_first_check(self):
        self.assertTrue(self.a.confirm(self.b.receive_round(self.a.start(8))))
        frame = self.a.send_data(8, public_bytes(7, self.profile.block))
        changed = frame[:-1] + bytes([frame[-1] ^ 1])
        self.assertIsNone(self.b.receive_data(changed))
        self.b.close()
        self.b = self.open_endpoint(self.bob_path)
        self.assertIsNone(self.b.receive_data(frame))

    def test_reopen_fences_old_handle_and_provision_never_overwrites(self):
        ack = self.b.receive_round(self.a.start(8))
        new_owner = self.open_endpoint(self.alice_path)
        with self.assertRaisesRegex(RuntimeError, "expired"):
            self.a.confirm(ack)
        self.assertFalse(new_owner.confirm(ack))
        self.assertIsNone(new_owner.start(8))
        with self.assertRaises(FileExistsError):
            provision(self.alice_path, "alice", bytes(self.profile.seed), profile=self.profile)
        with self.assertRaises(ValueError):
            provision(self.alice_path.with_name("short.sqlite"), "alice",
                      bytes(self.profile.seed - 1), profile=self.profile)
        missing = self.alice_path.with_name("missing.sqlite")
        with self.assertRaises(sqlite3.OperationalError):
            Endpoint(missing)
        self.assertFalse(missing.exists())

    def test_process_exit_before_and_after_commit(self):
        self.a.close()
        source = """
import os, sys
from oem_pilot import Endpoint
endpoint = Endpoint(sys.argv[1])
if sys.argv[2] == 'before':
    endpoint.db.set_trace_callback(lambda sql: os._exit(73) if sql == 'COMMIT' else None)
endpoint.start(8)
os._exit(74)
"""
        for when, code in [("before", 73), ("after", 74)]:
            run = subprocess.run([sys.executable, "-B", "-c", source, str(self.alice_path), when],
                                 cwd=str(HERE), timeout=30)
            self.assertEqual(run.returncode, code)
            reopened = self.open_endpoint(self.alice_path)
            present = reopened.db.execute("SELECT count(*) FROM masks WHERE name=8").fetchone()[0]
            self.assertEqual(present, int(when == "before"))
            self.assertEqual(reopened.pending, {})
            reopened.close()

    def store(self, endpoint):
        """What a restart keeps: the persistent masks and chunks."""
        return (endpoint.db.execute("SELECT name, value FROM masks ORDER BY name").fetchall(),
                endpoint.db.execute("SELECT name, value FROM chunks ORDER BY name").fetchall())

    def after_restart(self, alice_path, bob):
        """Restart Alice, then two honest rounds (8, then its child 16) and one block."""
        alice = self.open_endpoint(alice_path)
        frames = []
        for name, offset in ((8, 100), (16, 5000)):
            batch = alice.start(name, lambda size, offset=offset: public_bytes(offset, size))
            ack = bob.receive_round(batch)
            self.assertTrue(alice.confirm(ack))
            frames += [batch.header] + list(batch.routes) + [ack]
        message = public_bytes(9000, self.profile.block)
        packet = alice.send_data(16, message)
        self.assertEqual(bob.receive_data(packet), message)
        return frames + [packet], self.store(alice), self.store(bob)

    def test_refused_start_changes_nothing_for_a_later_start(self):
        # Await.lean, start_refused and ask_publishes. Mask 16 does not exist yet: it is a
        # child of round 8. The request is refused and leaves no trace; after a restart the
        # mask appears and a round under it works exactly as if nobody had asked.
        before = self.store(self.a)
        self.assertNotIn(16, dict(before[0]))
        self.assertIsNone(self.a.start(16))
        self.assertEqual((self.store(self.a), self.a.pending), (before, {}))
        asked = self.after_restart(self.alice_path, self.b)
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        twin_alice, twin_bob = (Path(folder.name) / (r + ".sqlite") for r in ("alice", "bob"))
        for path, role in ((twin_alice, "alice"), (twin_bob, "bob")):
            provision(path, role, public_bytes(0, self.profile.seed), profile=self.profile)
        plain = self.after_restart(twin_alice, self.open_endpoint(twin_bob))
        self.assertEqual(asked, plain)      # Same frames on the wire, same stores afterwards.

    def test_early_answer_spends_the_one_comparison(self):
        # Await.lean, early_idle, early_kills and guess_counts.
        # An answer for an attempt that was never started changes nothing.
        self.assertFalse(self.a.confirm(wire_id(9) + bytes(self.profile.tag)))
        self.assertTrue(self.a.confirm(self.b.receive_round(self.a.start(9))))
        # A wrong answer that arrives before Bob has seen the attempt closes the wait.
        batch = self.a.start(8)
        held = self.store(self.a)
        wrong = wire_id(8) + bytes(x ^ 0xFF for x in self.a.pending[8].ack)
        self.assertFalse(self.a.confirm(wrong))
        self.assertEqual((self.a.pending, self.store(self.a)), ({}, held))
        ack = self.b.receive_round(batch)
        self.assertIsNotNone(ack)
        self.assertFalse(self.a.confirm(ack))       # The genuine answer finds no waiting attempt.
        self.assertEqual(self.store(self.a), held)
        left, right = children(8)
        bob_masks, bob_chunks = (dict(part) for part in self.store(self.b))
        self.assertTrue(left in bob_masks and right in bob_masks and 8 in bob_chunks)
        self.assertIsNone(self.a.send_data(8, bytes(self.profile.block)))
        # The event the bound charges 1 / 2^64 for: the early string equals Alice's own.
        self.a.start(10)
        self.assertTrue(self.a.confirm(wire_id(10) + self.a.pending[10].ack))
        self.assertIn(10, dict(self.store(self.a)[1]))
        self.assertNotIn(10, dict(self.store(self.b)[1]))
        self.assertIn(10, dict(self.store(self.b)[0]))     # Bob has not processed the attempt.

    def test_restart_while_the_attempt_is_in_flight(self):
        # Await.lean, lost_recovers: sent, restarted, and only then processed by Bob.
        batch = self.a.start(8)
        alice = self.open_endpoint(self.alice_path)
        self.assertEqual(alice.pending, {})
        self.assertIsNone(alice.start(8))           # The mask was spent by the first start.
        ack = self.b.receive_round(batch)
        self.assertIsNotNone(ack)
        self.assertFalse(alice.confirm(ack))        # The late answer gives no key.
        self.assertNotIn(8, dict(self.store(alice)[1]))
        self.assertIn(8, dict(self.store(self.b)[1]))
        self.assertTrue(alice.confirm(self.b.receive_round(alice.start(10))))
        message = public_bytes(11, self.profile.block)
        self.assertEqual(self.b.receive_data(alice.send_data(10, message)), message)

    def test_text_capacity_is_in_utf8_bytes(self):
        block, limit = self.profile.block, self.text_bytes
        self.assertEqual(pack_text("", block), bytes(block))
        packed = pack_text("a" * limit, block)
        self.assertEqual((len(packed), unpack_text(packed)), (block, "a" * limit))
        with self.assertRaises(ValueError):
            pack_text("\u044f" * (limit // 2 + 1), block)  # two-byte UTF-8 character

    def test_binary_file_is_recovered_including_trailing_zeros(self):
        block = self.profile.block
        for size in self.file_sizes:
            with self.subTest(size=size):
                content = (bytes(range(255)) + b"\0") * (size // 256) + bytes(size % 256)
                source = self.alice_path.with_name("input-" + str(size))
                target = self.alice_path.with_name("output-" + str(size))
                source.write_bytes(content)
                report = transfer_file(source, target, self.profile)
                self.assertEqual(target.read_bytes(), content)
                self.assertEqual(report["rounds"], (size + block - 1) // block)
                self.assertEqual(report["wire_bytes"],
                                 (self.round_bytes + self.data_bytes) * report["rounds"])
                self.assertEqual(report["received_sha256"], hashlib.sha256(content).hexdigest())
                with self.assertRaises(FileExistsError):
                    transfer_file(source, target, self.profile)
                self.assertEqual(target.read_bytes(), content)


class Pilot1Tests(PilotCase, unittest.TestCase):
    profile = PILOT_1
    round_bytes, data_bytes, seed_bytes, text_bytes = 228, 44, 6208, 31
    file_sizes = (0, 1, 32, 33, 1025)


class Pilot2Tests(PilotCase, unittest.TestCase):
    profile = PILOT_2
    round_bytes, data_bytes, seed_bytes, text_bytes = 3204, 1036, 2160, 1022
    file_sizes = (0, 1, 1024, 1025, 5000)


class VeiledCase(PilotCase):
    """Checks shared by the profiles whose round tag is split across the routes."""

    def test_no_public_header_and_every_tag_share_is_checked(self):
        profile = self.profile
        cut = 4 + profile.raw
        for route, name in enumerate((8, 9, 10)[:profile.routes]):
            batch = self.a.start(name)
            self.assertEqual(batch.header, b"")
            self.assertEqual([len(frame) for frame in batch.routes],
                             [cut + profile.tag] * profile.routes)
            routes = list(batch.routes)
            changed = bytearray(routes[route])
            changed[cut + route] ^= 0x04
            routes[route] = bytes(changed)
            self.assertIsNone(self.b.receive_round(RoundFrames(b"", tuple(routes))))
        batch = self.a.start(11)
        with self.assertRaises(ValueError):     # A header frame is not part of this profile.
            self.b.receive_round(RoundFrames(wire_id(11) + bytes(profile.tag), batch.routes))
        short = tuple(route[:cut] for route in batch.routes)
        with self.assertRaises(ValueError):     # Frames without a tag share are not accepted.
            self.b.receive_round(RoundFrames(b"", short))
        self.assertTrue(self.a.confirm(self.b.receive_round(batch)))

    def read_routes_carry_the_same_bytes(self):
        # Veil.lean, flight_view_secrecy, on bytes: with the same masks and two different round
        # values, the frames of every route but the last are identical. Whoever reads those
        # routes in flight sees the masks alone; the value and its tag sit only in the sum of
        # all the frames.
        profile = self.profile
        size = profile.raw
        masks = public_bytes(500, (profile.routes - 1) * (size + profile.tag))
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        twin_path = Path(folder.name) / "alice.sqlite"
        provision(twin_path, "alice", public_bytes(0, profile.seed), profile=profile)
        twin = self.open_endpoint(twin_path)
        values = (public_bytes(7, size), public_bytes(9000, size))
        first, second = (
            alice.start(8, lambda width, value=value: value + masks)
            for alice, value in zip((self.a, twin), values))
        self.assertEqual(first.routes[:-1], second.routes[:-1])
        self.assertNotEqual(first.routes[-1], second.routes[-1])
        self.assertNotEqual(unveiled(profile, first)[0], unveiled(profile, second)[0])
        self.assertTrue(self.a.confirm(self.b.receive_round(first)))    # And the round works.


class Pilot3Tests(VeiledCase, unittest.TestCase):
    """The profile of Veil.lean: the round tag is split across the routes like the value."""

    profile = PILOT_3
    round_bytes, data_bytes, seed_bytes, text_bytes = 3216, 1036, 2160, 1022
    file_sizes = (0, 1, 1024, 1025, 5000)

    def test_tag_shares_add_up_to_the_round_tag_of_the_public_header_profile(self):
        # The two profiles differ only in how the round tag travels: with the same entropy the
        # value shares are the same bytes and the three tag shares add up to the IC-PILOT-2 tag.
        plain = expected_vectors(PILOT_2)["rounds"][0]
        batch = self.a.start(8, lambda size: public_bytes(10000, size))
        header, shares = unveiled(PILOT_3, batch)
        self.assertEqual((header.hex(), [route.hex() for route in shares]),
                         (plain["header"], plain["shares"]))

    def test_any_two_shares_have_the_same_distribution_for_every_value(self):
        # The splitting rule of a round value and of its tag, on two-bit strings: for each pair
        # of routes the multiset of what the pair shows, over all masks, is the same for every
        # value. The bytes for fixed masks differ unless the pair is routes 0 and 1.
        def shares(value, first, second):
            return first, second, value ^ first ^ second
        for pair in ((0, 1), (0, 2), (1, 2)):
            seen = [sorted((shares(value, a, b)[pair[0]], shares(value, a, b)[pair[1]])
                           for a in range(4) for b in range(4)) for value in range(4)]
            self.assertTrue(all(view == seen[0] for view in seen), pair)
            fixed = {(shares(value, 1, 2)[pair[0]], shares(value, 1, 2)[pair[1]])
                     for value in range(4)}
            self.assertEqual(len(fixed), 1 if pair == (0, 1) else 4, pair)

    def test_two_routes_carry_the_same_bytes_for_different_round_values(self):
        self.read_routes_carry_the_same_bytes()


class Pilot4Tests(VeiledCase, unittest.TestCase):
    """Two routes; the adversary of the model reads at most one of them in each attempt."""

    profile = PILOT_4
    round_bytes, data_bytes, seed_bytes, text_bytes = 2148, 1036, 2160, 1022
    file_sizes = (0, 1, 1024, 1025, 5000)

    def test_one_route_carries_the_same_bytes_for_different_round_values(self):
        self.read_routes_carry_the_same_bytes()

    def test_either_share_alone_has_the_same_distribution_for_every_value(self):
        # The splitting rule on two-bit strings: what one route shows, over all masks, is the
        # same multiset for every value; the two routes together give the value.
        def shares(value, mask):
            return mask, value ^ mask
        for route in (0, 1):
            seen = [sorted(shares(value, mask)[route] for mask in range(4))
                    for value in range(4)]
            self.assertTrue(all(view == seen[0] for view in seen), route)
        self.assertTrue(all(shares(value, mask)[0] ^ shares(value, mask)[1] == value
                            for value in range(4) for mask in range(4)))

    def test_same_round_value_and_tag_as_the_three_route_profile(self):
        # The same entropy and the same preloaded secret: the two value shares add up to the
        # round value of IC-PILOT-2 and the two tag shares to its public round tag.
        plain = expected_vectors(PILOT_2)["rounds"][0]
        batch = self.a.start(8, lambda size: public_bytes(10000, size))
        header, shares = unveiled(PILOT_4, batch)
        self.assertEqual(header.hex(), plain["header"])
        value, expected = bytes(PILOT_4.raw), bytes(PILOT_2.raw)
        for share in shares:
            value = xor_bytes(value, share[4:])
        for share in plain["shares"]:
            expected = xor_bytes(expected, bytes.fromhex(share)[4:])
        self.assertEqual(value, expected)

    def test_a_third_frame_or_a_single_frame_is_not_a_round_of_this_profile(self):
        batch = self.a.start(8)
        for routes in (batch.routes + batch.routes[:1], batch.routes[:1]):
            with self.assertRaises(ValueError):
                self.b.receive_round(RoundFrames(b"", routes))
        self.assertTrue(self.a.confirm(self.b.receive_round(batch)))

    def test_bounds_and_model_of_two_routes(self):
        # The theorems do not depend on the number of routes: the numbers are those of
        # IC-PILOT-3, the condition is "at most one of the two routes is read".
        million = 10 ** 6
        report = risk_report(PILOT_4, million, million, strict=True)
        three = risk_report(PILOT_3, million, million, strict=True)
        for key in ("failure", "secrecy_stopped", "secrecy_continued"):
            self.assertEqual(report[key], three[key], key)
        self.assertEqual(report["secrecy_continued_theorem"], "Carry.pilot4_carry")
        self.assertIn("all but one of the 2 routes", report["model"])
        self.assertIn("all but one of the 3 routes", three["model"])
        # A third less secret randomness for a round than with three routes.
        self.assertEqual((PILOT_4.fresh, PILOT_3.fresh), (2120, 3184))


class Pilot5Tests(VeiledCase, unittest.TestCase):
    """Three routes; tags, confirmation strings and masks of 128 bits."""

    profile = PILOT_5
    round_bytes, data_bytes, seed_bytes, text_bytes = 3344, 1044, 2272, 1022
    file_sizes = (0, 1, 1024, 1025, 5000)

    def test_two_routes_carry_the_same_bytes_for_different_round_values(self):
        self.read_routes_carry_the_same_bytes()

    def test_bounds_are_divided_by_two_to_the_128(self):
        million = 10 ** 6
        report = risk_report(PILOT_5, million, million, strict=True)
        self.assertEqual(report["failure"],
                         Fraction(6 * million, 2 ** 128) + Fraction(million, 2 ** 8702))
        self.assertEqual(report["secrecy_stopped"], Fraction(10 * million, 2 ** 128))
        self.assertEqual(report["secrecy_continued"], Fraction(22 * million, 2 ** 128))
        self.assertLess(report["secrecy_continued"], Fraction(1, 2 ** 103))
        self.assertEqual((report["failure_formula"], report["secrecy_stopped_formula"],
                          report["secrecy_continued_formula"],
                          report["secrecy_continued_theorem"]),
                         ("(5r + q)/2^128 + r/2^8702", "(9r + q)/2^128", "(19r + 3q)/2^128",
                          "Carry.pilot5_carry"))
        # With every name a session has spent on a round (fewer than 2^31), the bound is
        # still below 2^-92: the session ends on the names, not on the bound.
        most = 2 ** 31
        self.assertLess(risk_report(PILOT_5, most, most, strict=True)["secrecy_continued"],
                        Fraction(1, 2 ** 92))
        self.assertEqual(PILOT_5.fresh, 3296)

    def test_tag_of_128_bits_agrees_with_the_definition(self):
        source = random.Random(20261127)
        for size in (1, 5, 33):
            key = bytes(source.getrandbits(8) for _ in range(size + 16))
            message = bytes(source.getrandbits(8) for _ in range(size))
            pad = bytes(source.getrandbits(8) for _ in range(16))
            expected = toeplitz_by_definition(bits_of(key), bits_of(message), 128)
            masked = [bit ^ mask for bit, mask in zip(expected, bits_of(pad))]
            self.assertEqual(bits_of(ToeplitzHash(key, size, 16).tag(pad, message)), masked)
        with self.assertRaises(ValueError):     # A 64-bit mask is not a mask of this profile.
            ToeplitzHash(bytes(48), 32, 16).tag(bytes(8), bytes(32))

    def test_data_and_key_supply_use_the_long_tag(self):
        # A data key of this profile is the block pad and a 128-bit tag mask; a grant of key
        # supply is a block sealed with such a tag.
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        paths = [Path(folder.name) / (role + ".sqlite") for role in ("alice", "bob")]
        for path, role in zip(paths, ("alice", "bob")):
            provision(path, role, public_bytes(0, PILOT_5.seed), "alice-to-bob", PILOT_5)
        alice, bob = (self.open_endpoint(path) for path in paths)
        for name in (8, 9, 10):
            self.assertTrue(alice.confirm(bob.receive_round(alice.start(name))))
        message = public_bytes(77, PILOT_5.block)
        frame = alice.send_data(8, message)
        self.assertEqual((len(frame), bob.receive_data(frame)), (PILOT_5.data_bytes, message))
        issued, grants = alice.issue_keys(2)            # Key 9 is cut; key 10 carries the grant.
        self.assertEqual([len(grant) for grant in grants], [PILOT_5.data_bytes])
        self.assertEqual(bob.keys_by_id([identifier for identifier, _ in issued], grants),
                         [value for _, value in issued])


class Pilot6Tests(VeiledCase, unittest.TestCase):
    """Two routes and 128-bit fields. Test the same device contract as profiles 3 to 5."""

    profile = PILOT_6
    round_bytes, data_bytes, seed_bytes, text_bytes = 2236, 1044, 2272, 1022
    file_sizes = (0, 1, 1024, 1025, 5000)

    def test_two_route_wide_profile(self):
        self.assertEqual((PILOT_6.raw, PILOT_6.fresh, PILOT_6.share), (1088, 2192, 1104))
        self.read_routes_carry_the_same_bytes()
        self.assertEqual(risk_report(PILOT_6, 10, 10, strict=True)["secrecy_continued_theorem"],
                         "Carry.pilot5_carry")


class SessionTests(unittest.TestCase):
    """Limits of one session and the counter that ties a store to its device."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        self.seed = public_bytes(0, PILOT_3.seed)

    def pair(self, **limits):
        paths = [self.folder / (role + ".sqlite") for role in ("alice", "bob")]
        for path, role in zip(paths, ("alice", "bob")):
            provision(path, role, self.seed, profile=PILOT_3, **limits)
        return [self.open_endpoint(path) for path in paths]

    def open_endpoint(self, path, anchor=None):
        endpoint = Endpoint(path, anchor)
        self.addCleanup(endpoint.close)
        return endpoint

    def masks(self, endpoint):
        return [name for name, in endpoint.db.execute("SELECT name FROM masks ORDER BY name")]

    def test_receiver_limit_refuses_the_step_and_keeps_the_mask(self):
        # The receiver's tag checks are the steps the bound counts with `r`.
        alice, bob = self.pair(max_checks=1)
        first = alice.start(8)
        self.assertTrue(alice.confirm(bob.receive_round(first)))
        batch = alice.start(9)
        with self.assertRaises(SessionLimit):
            bob.receive_round(batch)
        self.assertIn(9, self.masks(bob))               # Nothing was spent by the refusal.
        self.assertEqual(bob.usage(), {"max_checks": 1, "max_answers": None, "checks": 1,
                                       "answers": 0, "counting": "performed"})
        self.assertIsNone(bob.receive_round(first))     # No mask left: not a check at all.

    def test_sender_limit_refuses_the_comparison_and_keeps_the_wait(self):
        # The sender's comparisons bound the early answers the bound counts with `q`.
        alice, bob = self.pair(max_answers=1)
        self.assertTrue(alice.confirm(bob.receive_round(alice.start(8))))
        ack = bob.receive_round(alice.start(9))
        with self.assertRaises(SessionLimit):
            alice.confirm(ack)
        self.assertIn(9, alice.pending)
        self.assertNotIn(18, self.masks(alice))         # No key was issued for round 9.
        self.assertFalse(alice.confirm(wire_id(10) + bytes(8)))     # Nobody waits: no count.
        self.assertEqual(alice.usage()["answers"], 1)

    def test_unlimited_session_counts_and_never_refuses(self):
        alice, bob = self.pair()
        for name in (8, 9, 10):
            self.assertTrue(alice.confirm(bob.receive_round(alice.start(name))))
        self.assertEqual((bob.usage()["checks"], alice.usage()["answers"]), (3, 3))

    def test_bounds_of_a_limited_session(self):
        million = 10 ** 6
        report = risk_report(PILOT_3, million, million, strict=True)
        self.assertEqual(report["failure"],
                         Fraction(6 * million, 2 ** 64) + Fraction(million, 2 ** 8446))
        self.assertEqual(report["secrecy_stopped"], Fraction(10 * million, 2 ** 64))
        self.assertEqual(report["secrecy_continued"], Fraction(22 * million, 2 ** 64))
        self.assertLess(report["failure"], Fraction(1, 2 ** 41))
        self.assertLess(report["secrecy_stopped"], Fraction(1, 2 ** 40))
        self.assertLess(report["secrecy_continued"], Fraction(1, 2 ** 39))
        self.assertTrue(report["limits_bound_the_indices"])
        # Counting only performed checks does not bound the indices of the model.
        self.assertFalse(risk_report(PILOT_3, million, million)["limits_bound_the_indices"])
        # Without both limits the indices are not fixed and no number is stated.
        open_ended = risk_report(PILOT_3, None, 5, strict=True)
        self.assertTrue(all(name not in open_ended for name in
                            ("failure", "secrecy_stopped", "secrecy_continued")))
        # The profile with a public round tag has its own observer model and no statement
        # about the content; the first profile has no numeric statement at all.
        second = risk_report(PILOT_2, million, million, strict=True)
        self.assertEqual(second["failure"], report["failure"])
        self.assertNotEqual(second["model"], report["model"])
        self.assertTrue("secrecy_stopped" not in second and "secrecy_note" in second)
        self.assertNotIn("failure", risk_report(PILOT_1, million, million, strict=True))
        with self.assertRaises(ValueError):
            provision(self.folder / "bad.sqlite", "bob", self.seed, profile=PILOT_3,
                      max_checks=-1)

    def test_strict_counting_charges_every_set_and_every_answer(self):
        # The model's `r` also counts a round of the adversary's own that finds no mask, and
        # its `q` an early answer nobody waits for. Strict counting charges both, so the
        # limits bound the indices; the default counting charges neither.
        alice, bob = self.pair(max_checks=3, max_answers=3, strict=True)
        first = alice.start(8)
        ack = bob.receive_round(first)
        self.assertIsNone(bob.receive_round(first))         # The mask is spent: still a set.
        self.assertEqual(bob.usage()["checks"], 2)
        self.assertTrue(alice.confirm(ack))
        self.assertFalse(alice.confirm(ack))                # Nobody waits: still an answer.
        self.assertFalse(alice.confirm(wire_id(11) + bytes(8)))
        self.assertEqual(alice.usage(), {"max_checks": 3, "max_answers": 3, "checks": 0,
                                         "answers": 3, "counting": "presented"})
        with self.assertRaises(SessionLimit):               # Junk has used the session up.
            alice.confirm(wire_id(12) + bytes(8))
        self.assertIsNone(bob.receive_round(first))
        with self.assertRaises(SessionLimit):
            bob.receive_round(alice.start(9))
        self.assertIn(9, self.masks(bob))                   # Refused whole: nothing spent.

    def test_restored_copy_of_a_store_is_refused(self):
        path, anchor = self.folder / "alice.sqlite", self.folder / "alice.anchor"
        provision(path, "alice", self.seed, profile=PILOT_3, anchor=anchor)
        first = self.open_endpoint(path, anchor)
        opened = int(anchor.read_text(encoding="ascii"))
        self.assertIsNotNone(first.next_parent())       # Reading changes nothing.
        self.assertEqual(int(anchor.read_text(encoding="ascii")), opened)
        snapshot = path.read_bytes()                    # Taken while masks 8..15 are unused.
        self.assertIsNotNone(first.start(8))            # One spend inside the same opening.
        self.assertEqual(int(anchor.read_text(encoding="ascii")), opened + 1)
        later = path.read_bytes()
        first.close()
        path.write_bytes(snapshot)                      # The older file comes back.
        with self.assertRaises(RuntimeError):
            Endpoint(path, anchor)
        path.write_bytes(later)                         # The current state is still usable,
        second = self.open_endpoint(path, anchor)
        self.assertIsNone(second.start(8))              # and the mask is spent for good.
        second.close()
        # A crash after the store was committed and before the counter followed leaves the
        # store one mark ahead; that state is accepted. Nothing left the step it was in.
        anchor.write_text(str(int(anchor.read_text(encoding="ascii")) - 1), encoding="ascii")
        self.open_endpoint(path, anchor).close()
        with self.assertRaises(FileExistsError):        # An anchor is never created twice.
            provision(self.folder / "other.sqlite", "alice", self.seed, profile=PILOT_3,
                      anchor=anchor)

    def test_keys_of_earlier_rounds_carry_blocks_without_any_round(self):
        # A reserve: rounds run in advance, and their data keys seal blocks later with no
        # route frames at all, each key once. The keys are ordinary keys of rounds.
        paths = [self.folder / (role + ".sqlite") for role in ("alice", "bob")]
        for path, role in zip(paths, ("alice", "bob")):
            provision(path, role, self.seed, "alice-to-bob", PILOT_3)
        alice, bob = [self.open_endpoint(path) for path in paths]
        for name in (8, 9, 10):
            self.assertTrue(alice.confirm(bob.receive_round(alice.start(name))))
        self.assertEqual((peek(paths[0])["keys_to_send_under"],
                          peek(paths[1])["keys_to_check_with"]), (3, 3))
        masks = self.masks(alice)
        first = alice.ready_chunk()
        self.assertEqual(first, 8)
        seq, frame = alice.send_block(first, False, b"one")
        self.assertIsNone(alice.send_block(first, True, b"again"))     # A key seals once.
        self.assertEqual(bob.receive_block(frame), "stored")
        self.assertEqual(bob.receive_block(frame), "no-key")
        alice.close()
        alice = self.open_endpoint(paths[0])            # The reserve survives a restart
        self.assertEqual(alice.ready_chunk(), 9)        # minus what was spent.
        _, frame = alice.send_block(alice.ready_chunk(), True, b"two")
        self.assertEqual(bob.receive_block(frame), "stored")
        target = self.folder / "out"
        target.mkdir()
        self.assertEqual([path.read_bytes() for path in bob.publish(target)], [b"onetwo"])
        self.assertEqual((peek(paths[0])["keys_to_send_under"], self.masks(alice)), (1, masks))
        with self.assertRaises(TypeError):              # No store is loaded with raw keys.
            provision(self.folder / "bad.sqlite", "bob", self.seed, profile=PILOT_3,
                      reserve=bytes(PILOT_3.block + 8))

    def test_keys_for_another_cipher_agree_and_leave_each_store_once(self):
        # One round gives one data key; cut into 256-bit keys it serves 32 of them. Alice
        # hands keys out with identifiers and with a grant: a control block, sealed under one
        # more data key, that names the data keys she cut. Bob cuts a data key only when a
        # grant names it, and returns the same keys by identifier.
        alice, bob = self.pair(direction="alice-to-bob")
        for name in (8, 9, 10, 11):
            self.assertTrue(alice.confirm(bob.receive_round(alice.start(name))))
        issued, grants = alice.issue_keys(33)           # Keys 8 and 9 are cut; the grant goes
        self.assertEqual((len(issued), len(grants), len({value for _, value in issued})),
                         (33, 1, 33))                   # under key 10.
        self.assertEqual(grants[0][:4], wire_id(10))
        self.assertTrue(all(len(value) == KEY_BYTES for _, value in issued))
        identifiers = [identifier for identifier, _ in issued]
        store = self.folder / "bob.sqlite"
        self.assertEqual(bob.keys_by_id(identifiers[:2]), [None, None])    # No grant yet:
        self.assertEqual(peek(store)["keys_to_check_with"], 4)             # nothing is cut.
        self.assertEqual(bob.keys_by_id(identifiers, grants), [value for _, value in issued])
        self.assertEqual(bob.keys_by_id(identifiers[:2], grants), [None, None])    # Once.
        self.assertEqual(alice.keys_by_id(identifiers[:1]), [None])        # Not her own.
        self.assertEqual(bob.issue_keys(1), ([], []))   # Bob sends under no key here.
        other = "0" * 16 + identifiers[0][16:]
        more, same = alice.issue_keys(1)                # One more of key 9: the same grant,
        self.assertEqual(same, grants)                  # which Bob has checked already.
        self.assertEqual(bob.keys_by_id([other, "nonsense", identifiers[32][:-2] + "01"]),
                         [None, None, more[0][1]])
        # The data keys are gone: nothing is left to seal a block with under 8, 9 or 10.
        self.assertEqual(alice.ready_chunk(), 11)
        self.assertIsNone(alice.send_block(8, True, b"x"))
        self.assertEqual((peek(self.folder / "alice.sqlite")
                          ["keys_for_another_cipher_cut_and_waiting"],
                          peek(store)["keys_to_check_with"]), (30, 1))
        # The last whole key can carry no grant for itself: nothing more is cut.
        left, none = alice.issue_keys(40)
        self.assertEqual((len(left), none, alice.ready_chunk()), (30, grants, 11))
        # Sessions in which both sides send, and profiles without control blocks, supply none.
        both = self.folder / "both.sqlite"
        provision(both, "alice", self.seed, "parity", PILOT_3)
        with self.assertRaises(ValueError):
            self.open_endpoint(both).issue_keys(1)

    def test_a_grant_of_key_supply_is_checked_by_its_tag(self):
        # A changed grant makes Bob cut nothing: he spends only the key that carried it, and
        # then the true grant finds no key either. The data key Alice cut stays whole at Bob;
        # the keys cut from it are simply not available there. A block that is not a grant,
        # and a grant given twice, cut nothing.
        alice, bob = self.pair(direction="alice-to-bob")
        for name in range(8, 14):
            self.assertTrue(alice.confirm(bob.receive_round(alice.start(name))))
        store = self.folder / "bob.sqlite"
        issued, grants = alice.issue_keys(1)            # Key 8 is cut; the grant under key 9.
        identifiers = [identifier for identifier, _ in issued]
        forged = grants[0][:-1] + bytes([grants[0][-1] ^ 1])
        self.assertEqual(bob.keys_by_id(identifiers, [forged]), [None])
        self.assertEqual(bob.keys_by_id(identifiers, grants), [None])
        self.assertEqual(peek(store)["keys_to_check_with"], 5)      # Only key 9 is spent.
        data = alice.send_data(10, public_bytes(9, PILOT_3.block))
        self.assertEqual(bob.keys_by_id(identifiers, [data]), [None])       # Not a grant.
        for junk in (b"", grants[0][:-1]):
            with self.assertRaises(ValueError):
                bob.keys_by_id(identifiers, [junk])
        self.assertEqual(peek(store)["keys_to_check_with"], 4)
        # Thirty-one keys of key 8 are still cut at Alice; the next key comes with the grant
        # that Bob could not use, and a request for more cuts key 11 under a grant of its own.
        more, second = alice.issue_keys(33)
        self.assertEqual((len(more), len(second), second[0], second[1][:4]),
                         (33, 2, grants[0], wire_id(12)))
        fetched = bob.keys_by_id([identifier for identifier, _ in more], second)
        self.assertEqual(fetched, [None] * 31 + [value for _, value in more[31:]])

    def rolling_pair(self, rounds, anchors=False, folder=None):
        folder = self.folder if folder is None else folder
        paths = [folder / (role + ".sqlite") for role in ("alice", "bob")]
        counters = [folder / (role + ".anchor") for role in ("alice", "bob")]
        for path, counter, role in zip(paths, counters, ("alice", "bob")):
            provision(path, role, self.seed, "alice-to-bob", PILOT_3, max_checks=9,
                      max_answers=9, strict=True, status=False,
                      anchor=counter if anchors else None)
        alice, bob = (self.open_endpoint(path, counter if anchors else None)
                      for path, counter in zip(paths, counters))
        for name in range(8, 8 + rounds):
            self.assertTrue(alice.confirm(bob.receive_round(alice.start(name))))
        return paths, alice, bob

    def test_next_session_is_seeded_from_unused_keys_of_this_one(self):
        # Seven rounds give seven data keys. One is cut for another cipher and one carries
        # the grant of that. Three whole ones make the 2,160-byte secret of the next session
        # and one more seals the ticket; the receipt is authenticated with pad bytes of the
        # three past the secret and opens the issuer's new store.
        paths, alice, bob = self.rolling_pair(7)
        with self.assertRaises(ValueError):             # In this version only Alice issues.
            bob.hand_over(self.folder / "x.sqlite")
        self.assertFalse((self.folder / "x.sqlite").exists())
        issued, grants = alice.issue_keys(2)                # Key 8 is cut, key 9 spent.
        self.assertEqual(bob.keys_by_id([name for name, _ in issued], grants),
                         [value for _, value in issued])
        store = sqlite3.connect(str(paths[0]))
        pads = b"".join(value[:PILOT_3.block] for value, in store.execute(
            "SELECT value FROM chunks WHERE name IN (10, 11, 12) ORDER BY name"))
        store.close()
        fresh = [self.folder / ("next-" + role + ".sqlite") for role in ("alice", "bob")]
        out = alice.hand_over(fresh[0])
        self.assertEqual((out["state"], out["identifiers"], len(out["document"])),
                         ("handed_out", ["%s-%08x" % (alice.session.hex(), name)
                                         for name in (10, 11, 12)], PILOT_3.data_bytes))
        got = bob.take_over(out["document"], fresh[1])
        self.assertEqual((got["state"], got["identifiers"], got["new_session"]),
                         ("taken", out["identifiers"], out["new_session"]))
        for path in fresh:                              # The same secret on both sides.
            store = sqlite3.connect(str(path))
            data_key, = store.execute("SELECT data_key FROM config").fetchone()
            store.close()
            self.assertEqual(data_key, pads[:PILOT_3.data_key])
        # The old session is over on both sides: no round, no block, no data key is cut
        # and no frame is checked.
        with self.assertRaises(SessionClosed):
            alice.start(13)
        with self.assertRaises(SessionClosed):
            alice.send_data(14, public_bytes(5, PILOT_3.block))
        with self.assertRaises(SessionClosed):
            bob.receive_data(wire_id(14) + bytes(PILOT_3.block + PILOT_3.tag))
        for path, keys in zip(paths, (("keys_to_send_under", 1), ("keys_to_check_with", 1))):
            report = peek(path)
            self.assertEqual((report["session_state"], report[keys[0]],
                              report["transition"]["role"]),
                             ("closed_by_rollover", keys[1],
                              "issuer" if keys[0] == "keys_to_send_under" else "taker"))
        self.assertEqual(peek(paths[0])["keys_for_another_cipher_cut_and_waiting"], 30)
        # Keys that were cut before the rollover are still handed out and fetched: Bob cut
        # key 8 by the grant he accepted before he closed. Nothing more is cut, and a grant
        # that comes after the closing is not checked.
        late, same = alice.issue_keys(40)
        self.assertEqual((len(late), same, peek(paths[0])["keys_to_send_under"]),
                         (30, grants, 1))
        self.assertEqual(bob.keys_by_id([name for name, _ in late[:2]]),
                         [value for _, value in late[:2]])
        self.assertEqual((bob.keys_by_id(["%s-%08x-00" % (bob.session.hex(), 14)],
                                         [wire_id(14) + bytes(PILOT_3.block + PILOT_3.tag)]),
                          peek(paths[1])["keys_to_check_with"]), ([None], 1))
        # The issuer's new store waits for the receipt; a wrong tag uses up one check.
        first, second = (self.open_endpoint(path) for path in fresh)
        self.assertEqual((peek(fresh[0])["session_state"], peek(fresh[1])["session_state"],
                          peek(fresh[0])["receipt_checks_left"], peek(fresh[1])["rollover_depth"]),
                         ("waits_for_receipt", "open", 8, 1))
        with self.assertRaises(SessionClosed):
            first.start(8)
        wrong = bytes([got["document"][0] ^ 1]) + got["document"][1:]
        self.assertEqual(first.open_with_receipt(wrong, alice.session),
                         {"state": "waiting_for_receipt", "attempts_left": 7})
        with self.assertRaises(ValueError):             # Another transition: not checked.
            first.open_with_receipt(got["document"], bytes(range(8)))
        self.assertEqual(first.open_with_receipt(got["document"], alice.session)["state"], "opened")
        self.assertEqual(peek(fresh[0])["session_state"], "open")
        self.assertTrue(first.confirm(second.receive_round(first.start(8))))
        message = public_bytes(3, PILOT_3.block)
        self.assertEqual(second.receive_data(first.send_data(8, message)), message)
        self.assertEqual(alice.session_limits(), (9, 9))

    def test_ticket_of_a_rollover_is_checked_by_its_tag(self):
        # The ticket is a control block of the old session. A changed frame, a frame that
        # came after its key was spent, and a data frame are refused: Bob spends only the key
        # that carried the frame and stays open. An application cannot have a control block
        # sealed, so a data frame never passes for a ticket.
        paths, alice, bob = self.rolling_pair(6)
        withheld = alice.send_data(8, public_bytes(4, PILOT_3.block))   # Never delivered.
        forged_text = CONTROL_PREFIX + bytes(PILOT_3.block - len(CONTROL_PREFIX))
        with self.assertRaises(ValueError):
            alice.send_data(13, forged_text)
        new = self.folder / "b2.sqlite"
        out = alice.hand_over(self.folder / "a2.sqlite")    # Keys 9, 10, 11; ticket under 12.
        forged = out["document"][:-1] + bytes([out["document"][-1] ^ 1])
        self.assertEqual(bob.take_over(forged, new)["state"], "ticket_refused")
        self.assertEqual(bob.take_over(out["document"], new)["reason"],
                         "the key of the ticket is not here: unknown, or spent by an earlier "
                         "check")
        self.assertEqual(bob.take_over(withheld, new)["reason"],
                         "the block is not a ticket of this session and version")
        for junk in (b"", out["document"][:-1], bytes(len(out["document"]))):
            with self.assertRaises(ValueError):
                bob.take_over(junk, new)
        self.assertFalse(new.exists() or staged(new).exists())
        report = peek(paths[1])
        self.assertEqual((report["session_state"], report["keys_to_check_with"]),
                         ("open", 4))                       # Keys 9, 10, 11 and 13 remain.
        # A ticket that names a key Bob no longer holds: nothing but its own key is spent.
        other = self.folder / "second"
        other.mkdir()
        paths, alice, bob = self.rolling_pair(4, folder=other)
        out = alice.hand_over(other / "a2.sqlite")          # Keys 8, 9, 10; ticket under 11.
        store = sqlite3.connect(str(paths[1]))
        store.execute("DELETE FROM chunks WHERE name=9")
        store.commit()
        store.close()
        refused = bob.take_over(out["document"], other / "b2.sqlite")
        self.assertEqual((refused["state"], refused["final"], refused["reason"]),
                         ("ticket_refused", True,
                          "a key the ticket names is not here whole and unused"))
        report = peek(paths[1])
        self.assertEqual((report["session_state"], report["keys_to_check_with"]),
                         ("open", 2))                       # Keys 8 and 10 remain.
        self.assertFalse((other / "b2.sqlite").exists())
        # Profiles without a theorem about the rollover do not roll over.
        plain = self.folder / "plain.sqlite"
        provision(plain, "alice", bytes(PILOT_2.seed), "alice-to-bob", PILOT_2)
        with self.assertRaises(ValueError):
            self.open_endpoint(plain).hand_over(self.folder / "plain-2.sqlite")
        # Nor does a session in which both sides send: in the model Alice sends under every
        # data key.
        both = self.folder / "both.sqlite"
        provision(both, "alice", self.seed, "parity", PILOT_3)
        with self.assertRaises(ValueError):
            self.open_endpoint(both).hand_over(self.folder / "both-2.sqlite")
        self.assertFalse((self.folder / "both-2.sqlite").exists())

    def test_receipt_made_from_another_mask_does_not_open(self):
        # Bob's copy of the last named key differs in its last pad byte, which is a byte of
        # the receipt masks: he still takes the ticket, but his receipt does not open Alice's
        # new store. After eight wrong receipts the store gives up.
        paths, alice, bob = self.rolling_pair(4)
        store = sqlite3.connect(str(paths[1]))
        value, = store.execute("SELECT value FROM chunks WHERE name=10").fetchone()
        offset = PILOT_3.block - 1
        store.execute("UPDATE chunks SET value=? WHERE name=10",
                      (value[:offset] + bytes([value[offset] ^ 1]) + value[offset + 1:],))
        store.commit()
        store.close()
        out = alice.hand_over(self.folder / "a2.sqlite")
        got = bob.take_over(out["document"], self.folder / "b2.sqlite")
        self.assertEqual(got["state"], "taken")
        first = self.open_endpoint(self.folder / "a2.sqlite")
        for left in range(7, -1, -1):
            result = first.open_with_receipt(got["document"], alice.session)
            self.assertEqual(result["attempts_left"], left)
        self.assertEqual(result["state"], "needs_new_provisioning")
        self.assertEqual(peek(self.folder / "a2.sqlite")["session_state"], "abandoned")
        with self.assertRaises(SessionClosed):
            first.start(8)

    def test_receipt_is_cut_from_pad_bytes_that_nothing_else_uses(self):
        # The pads of the named keys are cut into the secret, the key of the receipt and its
        # masks; the three share no byte and together are all the pads. The receipt is a
        # function of the first two added bit by bit to the masks, as in Ticket.maskedRho.
        # The profile with 128-bit tags needs four parts, the others three.
        for profile, shape in ((PILOT_3, (3, 3, 880)), (PILOT_4, (3, 3, 880)),
                               (PILOT_5, (3, 4, 720)), (PILOT_6, (3, 4, 720))):
            with self.subTest(profile=profile.name):
                self.assertEqual(receipt_shape(profile), shape)
                count, parts, size = shape
                pads = public_bytes(11, count * profile.block)
                seed, key, masks = receipt_cut(profile, pads)
                self.assertEqual((seed + key + masks, len(seed), len(key), len(masks)),
                                 (pads, profile.seed, size + profile.tag, parts * profile.tag))
                texts = receipt_parts(profile, "alice", bytes(8), bytes(range(8)), seed)
                self.assertEqual(([len(text) for text in texts], b"".join(texts)[27:27 + len(seed)]),
                                 ([size] * parts, seed))
                receipt = receipt_tags(profile, key, masks, texts)
                plain = receipt_tags(profile, key, bytes(len(masks)), texts)
                self.assertEqual((len(receipt), xor_bytes(receipt, masks)), (len(masks), plain))
                with self.assertRaises(ValueError):
                    receipt_cut(profile, pads[:-1])
        # The store that waits for the receipt keeps exactly the key and the masks.
        paths, alice, bob = self.rolling_pair(4)
        store = sqlite3.connect(str(paths[0]))
        pads = b"".join(value[:PILOT_3.block] for value, in store.execute(
            "SELECT value FROM chunks WHERE name IN (8, 9, 10) ORDER BY name"))
        store.close()
        alice.hand_over(self.folder / "a2.sqlite")
        store = sqlite3.connect(str(self.folder / "a2.sqlite"))
        kept = store.execute("SELECT key, masks, old_session FROM opening").fetchone()
        store.close()
        self.assertEqual(kept, receipt_cut(PILOT_3, pads)[1:] + (alice.session,))

    def test_made_up_identifiers_make_the_other_side_cut_nothing(self):
        # Bob's side is asked for keys under identifiers Alice never issued. Without a grant
        # it cuts no data key and returns nothing, so the pads of keys 8, 9 and 10 stay
        # where they are and the rollover that names them goes through.
        paths, alice, bob = self.rolling_pair(5)
        asked = ["%s-%08x-%02x" % (bob.session.hex(), name, part)
                 for name in (8, 9, 10) for part in range(PILOT_3.block // 32)]
        self.assertEqual(bob.keys_by_id(asked), [None] * len(asked))
        self.assertEqual(peek(paths[1])["keys_to_check_with"], 5)
        out = alice.hand_over(self.folder / "a2.sqlite")
        self.assertEqual(out["identifiers"][0][-8:], "00000008")
        got = bob.take_over(out["document"], self.folder / "b2.sqlite")
        first = self.open_endpoint(self.folder / "a2.sqlite")
        self.assertEqual((got["state"],
                          first.open_with_receipt(got["document"], alice.session)["state"]),
                         ("taken", "opened"))

    def test_an_identifier_written_another_way_names_no_key(self):
        # SPEC.md, section 13: a key identifier is exactly 16, 8 and 2 lowercase hexadecimal
        # digits. The same numbers written another way fetch nothing and leave the key where
        # it is, so it is still fetched under its own identifier.
        paths, alice, bob = self.rolling_pair(3)
        pairs, grants = alice.issue_keys(1)
        identifier, key = pairs[0]
        label = identifier.split("-")[0]
        forms = [label + "-0x000008-00", label + "-+0000008-00", label + "-0000_008-00",
                 label + "-00000008-+0", label + "-00000008-0", label + "-00000008-000",
                 identifier + "\n", " " + identifier, label + "-00000008-20"]
        self.assertEqual(bob.keys_by_id(forms, grants), [None] * len(forms))
        self.assertEqual(bob.keys_by_id([identifier]), [key])

    def test_receipt_compares_the_whole_new_secret(self):
        # Bob's copy of one named key differs from Alice's in one byte: in the data-hash key,
        # in the round-hash key, in the last root mask, in the key of the receipt or in its
        # masks. He takes the ticket and makes his new store from his copy, and in every case
        # his receipt does not open Alice's new store. A receipt of the wrong length is
        # refused without using up a check.
        offsets = {"data-hash key": (8, 5), "round-hash key": (9, 476),
                   "last root mask": (10, 102), "receipt key": (10, 452),
                   "receipt masks": (10, 1010)}
        for where, (name, offset) in sorted(offsets.items()):
            with self.subTest(where=where):
                folder = self.folder / where.replace(" ", "-")
                folder.mkdir()
                paths, alice, bob = self.rolling_pair(4, folder=folder)
                store = sqlite3.connect(str(paths[1]))
                value, = store.execute("SELECT value FROM chunks WHERE name=?",
                                       (name,)).fetchone()
                store.execute("UPDATE chunks SET value=? WHERE name=?",
                              (value[:offset] + bytes([value[offset] ^ 1]) + value[offset + 1:],
                               name))
                store.commit()
                store.close()
                out = alice.hand_over(folder / "a2.sqlite")
                got = bob.take_over(out["document"], folder / "b2.sqlite")
                self.assertEqual((got["state"], len(got["document"])), ("taken", 3 * PILOT_3.tag))
                first = self.open_endpoint(folder / "a2.sqlite")
                with self.assertRaises(ValueError):
                    first.open_with_receipt(got["document"][:PILOT_3.tag], alice.session)
                self.assertEqual(first.open_with_receipt(got["document"], alice.session),
                                 {"state": "waiting_for_receipt", "attempts_left": 7})
                for closing in (first, alice, bob):
                    closing.close()

    def test_a_ticket_that_did_not_get_through_is_sealed_again(self):
        # A frame of the adversary's reaches Bob under the name of the key that carries the
        # ticket, and Bob spends that key on it. Alice's old session stays closed; she seals
        # the ticket again under her next whole key, for the same keys and the same new
        # store, and the transition completes. Nothing makes her old session open again.
        paths, alice, bob = self.rolling_pair(6)
        out = alice.hand_over(self.folder / "a2.sqlite")    # Keys 8, 9, 10; ticket under 11.
        junk = out["document"][:4] + bytes(len(out["document"]) - 4)
        refused = bob.take_over(junk, self.folder / "b2.sqlite")
        self.assertEqual((refused["state"], refused["final"]), ("ticket_refused", False))
        self.assertEqual(bob.take_over(out["document"], self.folder / "b2.sqlite")["reason"],
                         "the key of the ticket is not here: unknown, or spent by an earlier "
                         "check")
        again = alice.hand_over(again=True)                 # The same ticket under key 12.
        self.assertEqual((again["state"], again["identifiers"], again["new_session"],
                          again["new_store"], again["document"][:4]),
                         ("handed_out", out["identifiers"], out["new_session"],
                          out["new_store"], wire_id(12)))
        self.assertNotEqual(again["document"], out["document"])
        self.assertEqual(alice.hand_over()["document"], again["document"])
        with self.assertRaises(ValueError):                 # One transition, one place.
            alice.hand_over(self.folder / "elsewhere.sqlite")
        report = peek(paths[0])
        self.assertEqual((report["session_state"], report["keys_to_send_under"]),
                         ("closed_by_rollover", 1))
        with self.assertRaises(SessionClosed):
            alice.send_data(13, public_bytes(5, PILOT_3.block))
        got = bob.take_over(again["document"], self.folder / "b2.sqlite")
        self.assertEqual(got["state"], "taken")
        first = self.open_endpoint(self.folder / "a2.sqlite")
        self.assertEqual(first.open_with_receipt(got["document"], alice.session)["state"],
                         "opened")
        with self.assertRaises(SessionClosed):              # The new store is open.
            alice.hand_over(again=True)
        self.assertEqual(peek(paths[0])["keys_to_send_under"], 1)

    def test_a_ticket_sealed_again_after_the_first_was_taken_gets_the_same_receipt(self):
        # Bob took the first ticket, and his receipt was lost on the way. Alice does not know
        # and seals the ticket again. Bob's session has one transition: given either ticket
        # he returns its receipt, and that receipt opens Alice's new store. When Alice has no
        # whole key left, nothing is sealed and nothing changes.
        paths, alice, bob = self.rolling_pair(5)
        out = alice.hand_over(self.folder / "a2.sqlite")    # Keys 8, 9, 10; ticket under 11.
        got = bob.take_over(out["document"], self.folder / "b2.sqlite")
        again = alice.hand_over(again=True)                 # Under key 12, the last one.
        self.assertIsNone(alice.hand_over(again=True))
        self.assertEqual(alice.hand_over()["document"], again["document"])
        for ticket in (again["document"], out["document"]):
            repeat = bob.take_over(ticket, self.folder / "b2.sqlite")
            self.assertEqual((repeat["state"], repeat["document"], repeat["digest"]),
                             ("taken", got["document"], got["digest"]))
        first = self.open_endpoint(self.folder / "a2.sqlite")
        self.assertEqual(first.open_with_receipt(got["document"], alice.session)["state"],
                         "opened")
        # A store that made no rollover has no ticket to seal again, and Bob seals none.
        other = self.folder / "second"
        other.mkdir()
        paths, alice, bob = self.rolling_pair(4, folder=other)
        with self.assertRaises(ValueError):
            alice.hand_over(again=True)
        alice.hand_over(other / "a2.sqlite")
        bob.take_over(alice.hand_over()["document"], other / "b2.sqlite")
        with self.assertRaises(SessionClosed):
            bob.hand_over(again=True)

    def test_a_sweep_that_is_interrupted_is_done_again(self):
        # The power fails inside the cleaning itself, before the staging file is deleted. The
        # record of where it is stays in the old store, and the next open deletes the file.
        import oem_pilot
        paths, alice, bob = self.rolling_pair(4)
        new = self.folder / "a2.sqlite"

        def power_fails(*arguments):
            oem_pilot.staged = power_fails              # The cleaning fails too.
            raise KeyboardInterrupt("power failure")
        alice._remember = power_fails
        try:
            with self.assertRaises(KeyboardInterrupt):
                alice.hand_over(new)
        finally:
            oem_pilot.staged = staged
        alice.close()
        store = sqlite3.connect(str(paths[0]))
        recorded, = store.execute("SELECT count(*) FROM intent").fetchone()
        store.close()
        self.assertEqual((recorded, staged(new).exists()), (1, True))
        alice = self.open_endpoint(paths[0])
        self.assertFalse(staged(new).exists())
        report = peek(paths[0])
        self.assertEqual((report["session_state"], report["keys_to_send_under"]), ("open", 4))
        self.assertEqual(alice.hand_over(new)["state"], "handed_out")

    def test_a_store_that_waits_for_a_receipt_of_an_earlier_kit_is_not_opened(self):
        # A new store written by kit 5.11 keeps one receipt mask and no receipt key; one
        # written by kit 5.12 keeps tag masks and the digest of the ticket. This kit checks
        # neither receipt, shows such a store as locked, and seals no ticket again for it.
        layouts = {"5.11": ("mask BLOB NOT NULL, old_session BLOB NOT NULL, digest BLOB NOT"
                            " NULL, attempts_left INTEGER NOT NULL", 3),
                   "5.12": ("key BLOB NOT NULL, masks BLOB NOT NULL, old_session BLOB NOT NULL,"
                            " digest BLOB NOT NULL, attempts_left INTEGER NOT NULL", 4)}
        for kit, (columns, blobs) in sorted(layouts.items()):
            with self.subTest(kit=kit):
                folder = self.folder / kit
                folder.mkdir()
                paths, alice, bob = self.rolling_pair(5, folder=folder)
                alice.hand_over(folder / "a2.sqlite")
                store = sqlite3.connect(str(folder / "a2.sqlite"))
                store.execute("DROP TABLE opening")
                store.execute("CREATE TABLE opening (id INTEGER PRIMARY KEY CHECK(id=1), %s)"
                              % columns)
                store.execute("INSERT INTO opening VALUES (1, %s 8)" % ("?, " * blobs),
                              (bytes(8),) * blobs)
                store.commit()
                store.close()
                self.assertEqual(peek(folder / "a2.sqlite")["session_state"],
                                 "locked_by_an_earlier_version")
                first = self.open_endpoint(folder / "a2.sqlite")
                with self.assertRaises(ValueError):
                    first.open_with_receipt(bytes(3 * PILOT_3.tag), alice.session)
                first.close()
                with self.assertRaises(SessionClosed):
                    alice.hand_over(again=True)
                self.assertEqual(peek(paths[0])["keys_to_send_under"], 1)

    def test_staging_files_of_a_step_that_did_not_commit_are_deleted(self):
        # The power fails after Alice wrote her new store under its staging name and before
        # her old store committed the spending. When the old store is opened again the
        # staging files are deleted, the keys are still there and the session is open; a
        # rollover to another place then works.
        paths, alice, bob = self.rolling_pair(4, anchors=True)
        new, anchor = self.folder / "a2.sqlite", self.folder / "a2.anchor"

        def power_fails(*arguments):
            raise KeyboardInterrupt("power failure")
        alice._sweep = lambda: None                     # A dead process cleans up nothing.
        alice._remember = power_fails
        with self.assertRaises(KeyboardInterrupt):
            alice.hand_over(new, anchor)
        self.assertTrue(staged(new).exists() and staged(anchor).exists())
        alice.close()
        alice = self.open_endpoint(paths[0], self.folder / "alice.anchor")
        self.assertFalse(staged(new).exists() or staged(anchor).exists())
        report = peek(paths[0])
        self.assertEqual((report["session_state"], report["keys_to_send_under"]), ("open", 4))
        other, other_anchor = self.folder / "elsewhere.sqlite", self.folder / "elsewhere.anchor"
        out = alice.hand_over(other, other_anchor)
        self.assertEqual((out["state"], new.exists(), other.exists()), ("handed_out", False, True))
        got = bob.take_over(out["document"], self.folder / "b2.sqlite", self.folder / "b2.anchor")
        self.assertEqual(got["state"], "taken")

    def test_taker_refuses_before_spending_without_anchor_or_in_the_wrong_role(self):
        paths, alice, bob = self.rolling_pair(4, anchors=True)
        with self.assertRaises(ValueError):                # Alice does not take tickets.
            alice.take_over(bytes(PILOT_3.data_bytes), self.folder / "x.sqlite",
                            self.folder / "x.anchor")
        out = alice.hand_over(self.folder / "a2.sqlite", self.folder / "a2.anchor")
        with self.assertRaises(ValueError):                # The new store needs an anchor.
            bob.take_over(out["document"], self.folder / "b2.sqlite")
        self.assertEqual((peek(paths[1])["session_state"], peek(paths[1])["keys_to_check_with"]),
                         ("open", 4))                       # The carrier is not spent.
        got = bob.take_over(out["document"], self.folder / "b2.sqlite", self.folder / "b2.anchor")
        self.assertEqual(got["state"], "taken")

    def test_rollover_keeps_the_anchor_policy_and_spends_nothing_when_refused(self):
        paths, alice, bob = self.rolling_pair(4, anchors=True)
        before = peek(paths[0])["keys_to_send_under"]
        with self.assertRaises(ValueError):                # The new store needs an anchor.
            alice.hand_over(self.folder / "a2.sqlite")
        with self.assertRaises(ValueError):                # Not the old store's anchor.
            alice.hand_over(self.folder / "a2.sqlite", self.folder / "alice.anchor")
        with self.assertRaises(OSError):                   # No such folder: nothing written.
            alice.hand_over(self.folder / "missing" / "a2.sqlite", self.folder / "a2.anchor")
        report = peek(paths[0])
        self.assertEqual((report["session_state"], report["keys_to_send_under"]),
                         ("open", before))
        self.assertEqual(sorted(path.name for path in self.folder.iterdir()),
                         ["alice.anchor", "alice.sqlite", "bob.anchor", "bob.sqlite"])
        out = alice.hand_over(self.folder / "a2.sqlite", self.folder / "a2.anchor")
        got = bob.take_over(out["document"], self.folder / "b2.sqlite", self.folder / "b2.anchor")
        for name in ("a2", "b2"):
            with self.assertRaises(RuntimeError):          # Each new store needs its anchor.
                Endpoint(self.folder / (name + ".sqlite"))
        first = self.open_endpoint(self.folder / "a2.sqlite", self.folder / "a2.anchor")
        second = self.open_endpoint(self.folder / "b2.sqlite", self.folder / "b2.anchor")
        self.assertEqual(first.open_with_receipt(got["document"], alice.session)["state"], "opened")
        self.assertTrue(first.confirm(second.receive_round(first.start(8))))

    def test_interrupted_rollover_is_finished_with_the_same_documents(self):
        # A restart after the old store committed but before the new store got its final
        # name: running the step again finishes it and gives the same ticket and receipt.
        paths, alice, bob = self.rolling_pair(4, anchors=True)
        names = {side: (self.folder / (side + "2.sqlite"), self.folder / (side + "2.anchor"))
                 for side in ("a", "b")}
        out = alice.hand_over(*names["a"])
        for path in names["a"]:
            path.rename(staged(path))                       # As if the rename never ran.
        self.assertEqual(peek(paths[0])["session_state"], "closed_by_rollover")
        again = alice.hand_over(*names["a"])
        self.assertEqual((again["state"], again["document"]), ("handed_out", out["document"]))
        self.assertTrue(all(path.exists() for path in names["a"]))
        got = bob.take_over(out["document"], *names["b"])
        names["b"][0].rename(staged(names["b"][0]))
        repeat = bob.take_over(out["document"], *names["b"])
        self.assertEqual((repeat["state"], repeat["document"]), ("taken", got["document"]))
        other = bob.take_over(out["document"][:-1] + b"\x00", *names["b"])
        self.assertEqual(other["document"], got["document"])    # One transition, one receipt.
        first = self.open_endpoint(names["a"][0], names["a"][1])
        self.assertEqual(first.open_with_receipt(got["document"], alice.session)["state"], "opened")
        # A new store that is lost after the spending cannot be made again: the keys are gone.
        other = self.folder / "lost"
        other.mkdir()
        paths, alice, bob = self.rolling_pair(4, folder=other)
        out = alice.hand_over(other / "a2.sqlite")
        (other / "a2.sqlite").unlink()
        self.assertEqual(alice.hand_over(other / "a2.sqlite")["state"],
                         "needs_new_provisioning")
        self.assertFalse((other / "a2.sqlite").exists())
        lost = alice.hand_over(again=True)                  # Nothing is sealed for a store
        self.assertEqual((lost["state"], lost["document"], peek(paths[0])["keys_to_send_under"]),
                         ("needs_new_provisioning", out["document"], 0))     # that is lost.
        bob.abandon()
        self.assertEqual(peek(paths[1])["session_state"], "abandoned")
        with self.assertRaises(SessionClosed):
            bob.take_over(out["document"], other / "b2.sqlite")

    def test_a_store_of_an_earlier_version_does_not_roll_over(self):
        # A store without a control version, and a store of kits 5.11 and 5.12 (control
        # version 1): neither rolls over nor supplies keys with this kit. Their sessions may
        # hold keys cut by a bare identifier or a session opened again after a cancellation.
        for case, statement in (("none", "DELETE FROM options WHERE name='control'"),
                                ("one", "UPDATE options SET value=1 WHERE name='control'")):
            with self.subTest(control=case):
                folder = self.folder / case
                folder.mkdir()
                paths, alice, bob = self.rolling_pair(4, folder=folder)
                alice.close()
                store = sqlite3.connect(str(paths[0]))
                store.execute(statement)
                store.commit()
                store.close()
                old = self.open_endpoint(paths[0])
                with self.assertRaises(ValueError):
                    old.hand_over(folder / "a2.sqlite")
                with self.assertRaises(ValueError):
                    old.issue_keys(1)
                report = peek(paths[0])
                self.assertEqual((report["session_state"], report["keys_to_send_under"]),
                                 ("open", 4))
                message = public_bytes(8, PILOT_3.block)    # Rounds and data still work.
                self.assertEqual(bob.receive_data(old.send_data(8, message)), message)

    def test_a_store_with_keys_loaded_without_rounds_takes_no_step(self):
        # Kits before 5.13 could load ready data keys under names from 2^31. No theorem
        # covers a session that holds them: this kit reads such a store and takes no round,
        # data, key or rollover step with it.
        paths, alice, bob = self.rolling_pair(4)
        alice.close()
        store = sqlite3.connect(str(paths[0]))
        store.execute("INSERT INTO chunks VALUES (?, ?)",
                      (1 << 31, public_bytes(7, PILOT_3.block + PILOT_3.tag)))
        store.commit()
        store.close()
        old = self.open_endpoint(paths[0])
        for step in (lambda: old.start(12), lambda: old.issue_keys(1),
                     lambda: old.send_data(8, public_bytes(8, PILOT_3.block)),
                     lambda: old.send_block(8, True, b"x"),
                     lambda: old.hand_over(self.folder / "a2.sqlite")):
            with self.assertRaises(SessionClosed):
                step()
        report = peek(paths[0])
        self.assertEqual((report["keys_loaded_without_rounds"], report["keys_to_send_under"]),
                         (1, 5))
        self.assertFalse((self.folder / "a2.sqlite").exists())

    def test_rollover_cut_matches_lean(self):
        # Transfer.cutDB, cutKB and cutPB in Lean cut three pads as this bench does: the first
        # bytes of the pads, data-hash key, round-hash key, eight masks. Same tags, same
        # masks, for 64-bit and for 128-bit tags.
        vectors = json.loads((HERE / "vectors-rollover.json").read_text(encoding="utf-8"))
        for key, profile in (("layout3", PILOT_3), ("layout5", PILOT_5), ("layout6", PILOT_6)):
            with self.subTest(profile=profile.name):
                vector = vectors[key]
                self.assertEqual(vector["profile"], profile.name)
                seed = b"".join(bytes.fromhex(pad) for pad in vector["pads"])[:profile.seed]
                data_key = seed[:profile.data_key]
                round_key = seed[profile.data_key:profile.data_key + profile.round_key]
                start, tag = profile.data_key + profile.round_key, profile.tag
                masks = [seed[start + tag * i:start + tag * (i + 1)].hex() for i in range(8)]
                zero = bytes(tag)
                self.assertEqual(ToeplitzHash(data_key, profile.block, tag).tag(
                    zero, bytes.fromhex(vector["message"])).hex(), vector["data_tag"])
                self.assertEqual(ToeplitzHash(round_key, profile.raw, tag).tag(
                    zero, bytes.fromhex(vector["raw"])).hex(), vector["round_tag"])
                self.assertEqual(masks, vector["masks"])
                # The receipt of this bench is Ticket.maskedRho in Lean: Toeplitz tags of the
                # fields and the secret under the pad bits past the secret, added to the last
                # pad bits.
                pads = b"".join(bytes.fromhex(pad) for pad in vector["pads"])
                secret, receipt_key, receipt_masks = receipt_cut(profile, pads)
                texts = receipt_parts(profile, "alice", bytes.fromhex(vector["old_session"]),
                                      bytes.fromhex(vector["new_session"]), secret)
                self.assertEqual((secret, receipt_shape(profile)[1:],
                                  receipt_tags(profile, receipt_key, receipt_masks,
                                               texts).hex()),
                                 (seed, (vector["receipt_parts"], vector["receipt_part_bytes"]),
                                  vector["receipt"]))
                # The store the rollover writes holds exactly these keys and masks.
                path = self.folder / (key + ".sqlite")
                provision(path, "bob", seed, "alice-to-bob", profile)
                store = sqlite3.connect(str(path))
                keys = store.execute("SELECT data_key, round_key FROM config").fetchone()
                stored = [value.hex() for value, in store.execute(
                    "SELECT value FROM masks ORDER BY name")]
                store.close()
                self.assertEqual((keys[0], keys[1], stored), (data_key, round_key, masks))

    def test_rollover_rule_matches_lean(self):
        # The rule of Rule.lean, computed by Lean from the ledger of the devices: rounds run
        # under the names 9, 8, 18, 16, 19 in that order, and the keys named for the next
        # session are the three smallest names among the keys Alice's device holds, with the
        # next one carrying the ticket. A round whose confirmation Alice never processed
        # gives her no key, although Bob holds it: the rule names other keys.
        vectors = json.loads((HERE / "vectors-rollover.json").read_text(encoding="utf-8"))
        for index, vector in enumerate(vectors["rule"]):
            with self.subTest(case=index):
                folder = self.folder / ("rule-%d" % index)
                folder.mkdir()
                paths = [folder / (role + ".sqlite") for role in ("alice", "bob")]
                for path, role in zip(paths, ("alice", "bob")):
                    provision(path, role, self.seed, "alice-to-bob", PILOT_3)
                alice, bob = (self.open_endpoint(path) for path in paths)
                for name in vector["rounds"]:
                    answer = bob.receive_round(alice.start(name))
                    if name in vector["confirmed"]:
                        self.assertTrue(alice.confirm(answer))
                out = alice.hand_over(folder / "a2.sqlite")
                named = [int(identifier[-8:], 16) for identifier in out["identifiers"]]
                carrier = int.from_bytes(out["document"][:4], "big")
                self.assertEqual((named, [carrier]), (vector["named"], vector["carrier"]))
                self.assertEqual(bob.take_over(out["document"], folder / "b2.sqlite")["state"],
                                 "taken")
                for endpoint in (alice, bob):
                    endpoint.close()

    def test_anchored_store_opens_only_with_its_anchor(self):
        path, anchor = self.folder / "bob.sqlite", self.folder / "bob.anchor"
        provision(path, "bob", self.seed, profile=PILOT_3, anchor=anchor)
        plain = self.folder / "plain.sqlite"
        provision(plain, "bob", self.seed, profile=PILOT_3)
        for store, counter in ((path, None), (path, self.folder / "missing.anchor"),
                               (plain, anchor)):
            with self.assertRaises(RuntimeError):
                Endpoint(store, counter)
        anchor.write_text("not a number", encoding="ascii")
        with self.assertRaises(RuntimeError):
            Endpoint(path, anchor)

    def test_second_copy_of_a_store_expires_the_first_handle(self):
        path, anchor = self.folder / "alice.sqlite", self.folder / "alice.anchor"
        provision(path, "alice", self.seed, profile=PILOT_3, anchor=anchor)
        first = self.open_endpoint(path, anchor)
        clone = self.folder / "clone.sqlite"
        clone.write_bytes(path.read_bytes())            # A standby unit gets the same store.
        standby = self.open_endpoint(clone, anchor)
        with self.assertRaises(RuntimeError):
            first.start(8)                              # Only the unit that opened last runs.
        self.assertIsNotNone(standby.start(8))


class PoolTests(unittest.TestCase):
    """Secret random bytes collected ahead of time and used once."""

    def test_bytes_leave_the_pool_once_and_a_short_pool_gives_nothing(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "pool.sqlite"
            pool = EntropyPool(path)
            self.assertEqual(pool.add(public_bytes(0, 5000)), 5000)
            self.assertEqual(pool.add(public_bytes(5000, 1500)), 6500)
            self.assertEqual(pool.take(2120), public_bytes(0, 2120))
            pool.close()
            pool = EntropyPool(path)        # A restart does not bring the bytes back.
            self.assertEqual(pool.left(), 4380)
            self.assertEqual(pool.take(2120), public_bytes(2120, 2120))
            self.assertEqual(pool.take(2120), public_bytes(4240, 2120))    # Across two fills.
            with self.assertRaises(EntropyShort):
                pool.take(2120)
            self.assertEqual(pool.left(), 140)      # The refusal took nothing.
            pool.close()

    def test_round_drawn_from_the_pool_and_no_round_from_a_short_pool(self):
        # The pool is the only source of the round's secret bytes: with the reference bytes
        # in it the round is the reference round, and a pool that cannot cover a round
        # leaves the mask unspent.
        with tempfile.TemporaryDirectory() as folder:
            stores = [Path(folder) / (role + ".sqlite") for role in ("alice", "bob")]
            for path, role in zip(stores, ("alice", "bob")):
                provision(path, role, public_bytes(0, PILOT_4.seed), profile=PILOT_4)
            alice, bob = Endpoint(stores[0]), Endpoint(stores[1])
            pool = EntropyPool(Path(folder) / "pool.sqlite")
            try:
                pool.add(public_bytes(10000, PILOT_4.fresh + 100))
                batch = alice.start(8, pool.take)
                self.assertEqual([route.hex() for route in batch.routes],
                                 expected_vectors(PILOT_4)["rounds"][0]["shares"])
                self.assertTrue(alice.confirm(bob.receive_round(batch)))
                with self.assertRaises(EntropyShort):
                    alice.start(9, pool.take)
                self.assertEqual(pool.left(), 100)
                masks = [name for name, in alice.db.execute("SELECT name FROM masks")]
                self.assertIn(9, masks)
            finally:
                pool.close()
                alice.close()
                bob.close()


def toeplitz_by_definition(key_bits, message_bits, width):
    """Tag bit p is the sum over i of message bit i times key bit p + i, modulo 2."""
    return [sum(m & key_bits[p + i] for i, m in enumerate(message_bits)) % 2
            for p in range(width)]


def bits_of(data):
    return [(byte >> (7 - k)) & 1 for byte in data for k in range(8)]


class HashTests(unittest.TestCase):
    def test_lean_example(self):
        # Toeplitz.hash_example: message 101, key 1011, two tag bits 0 and 1.
        self.assertEqual(toeplitz_by_definition([1, 0, 1, 1], [1, 0, 1], 2), [0, 1])

    def test_toeplitz_windows_agree_with_the_definition(self):
        source = random.Random(20261126)
        for size in (1, 2, 5, 33):
            for _ in range(8):
                key = bytes(source.getrandbits(8) for _ in range(size + 8))
                message = bytes(source.getrandbits(8) for _ in range(size))
                pad = bytes(source.getrandbits(8) for _ in range(8))
                expected = toeplitz_by_definition(bits_of(key), bits_of(message), 64)
                masked = [bit ^ mask for bit, mask in zip(expected, bits_of(pad))]
                self.assertEqual(bits_of(ToeplitzHash(key, size).tag(pad, message)), masked)
                # The last stored key bit is never read.
                other = key[:-1] + bytes([key[-1] ^ 1])
                self.assertEqual(ToeplitzHash(other, size).tag(pad, message),
                                 ToeplitzHash(key, size).tag(pad, message))

    def test_tag_difference_is_linear_in_the_message(self):
        source = random.Random(4)
        key = bytes(source.getrandbits(8) for _ in range(24))
        hashed = ToeplitzHash(key, 16)
        x, y = (bytes(source.getrandbits(8) for _ in range(16)) for _ in range(2))
        both = bytes(a ^ b for a, b in zip(x, y))
        zero = bytes(8)
        combined = bytes(a ^ b for a, b in zip(hashed.tag(zero, x), hashed.tag(zero, y)))
        self.assertEqual(hashed.tag(zero, both), combined)

    def test_key_and_message_widths_are_checked(self):
        for family, width in ((ToeplitzHash, 40), (MatrixHash, 2048)):
            with self.assertRaises(ValueError):
                family(bytes(width - 1), 32)
            hashed = family(bytes(width), 32)
            with self.assertRaises(ValueError):
                hashed.tag(bytes(8), bytes(31))
            with self.assertRaises(ValueError):
                hashed.tag(bytes(7), bytes(32))

    def test_store_of_one_profile_is_not_read_as_another(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "store.sqlite"
            provision(path, "alice", bytes(PILOT_2.seed), profile=PILOT_2)
            db = sqlite3.connect(str(path))
            db.execute("UPDATE config SET profile=?", (PILOT_1.name,))
            db.commit()
            db.close()
            with self.assertRaises(ValueError):
                Endpoint(path)


if __name__ == "__main__":
    if "--from-lean" in sys.argv:
        sys.argv.remove("--from-lean")
        fresh = json.load(sys.stdin)
        stored = {"profiles": [expected_vectors(PROFILES[name]) for name in sorted(PROFILES)],
                  "records": json.loads((HERE / "vectors-records.json").read_text("utf-8")),
                  "rollover": json.loads((HERE / "vectors-rollover.json").read_text("utf-8"))}
        if fresh != stored:
            raise SystemExit("Fresh Lean output differs from the vectors stored in pilot/")
    unittest.main(verbosity=2)
