"""Local two-endpoint evaluation of the IC pilot profiles. Python 3.8+."""

import argparse
import hashlib
import hmac
import json
import os
import re
import secrets
import sqlite3
import tempfile
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

from stream_rules import answer_action, at_least, receive_action


FIRST_ROOT = 8
PARENT_LIMIT = 1 << 31
ID_LIMIT = 1 << 32
KEY_BYTES = 32                 # One key handed to another cipher: 256 bits.
BLOCK_HEADER = 6   # Records.encode: four bytes of block number, two of flag and body length
# Control blocks. Every block a device seals for its own control begins with these six bytes;
# no other sealing operation of the device accepts a block that begins so (`send_data` refuses
# it, and a record block cannot: its bytes 4 and 5 would be a body length above the block).
CONTROL_PREFIX = b"IC-CTL"
# The version a store records at provisioning and writes into its control blocks. Version 1
# was kits 5.11 and 5.12: their stores neither roll over nor supply keys with this kit.
CONTROL_VERSION = 2
# Purposes 1 to 4 were the tickets and the receipts of kits 5.11 and 5.12, whose receipts were
# cut differently; blocks with them are refused.
PURPOSE_TICKET, PURPOSE_RECEIPT, PURPOSE_GRANT = 5, 6, 7
ROLLOVER_CODES = {"IC-PILOT-3": 3, "IC-PILOT-4": 4, "IC-PILOT-5": 5, "IC-PILOT-6": 6}
ROLE_CODES = {"alice": 1, "bob": 2}
RECEIPT_ATTEMPTS = 8           # receipt checks a waiting store allows before it gives up
RECEIPT_HEAD = len(CONTROL_PREFIX) + 5 + 16    # the prefix, five codes, two session labels
GRANT_NAMES = 250              # data keys that one grant of key supply may name
KEY_ID = re.compile("([0-9a-f]{16})-([0-9a-f]{8})-([0-9a-f]{2})")   # SPEC.md, section 13


@dataclass(frozen=True)
class Profile:
    """Widths of one wire profile. Tags, confirmations and masks all have `tag` bytes."""

    name: str
    block: int       # payload bytes protected by one confirmed round
    toeplitz: bool   # hash family of both tags
    veiled: bool = False   # the round tag travels as XOR shares, with no public header
    routes: int = 3  # route frames of one attempt; the model lets all but one be read
    tag: int = 8     # bytes of a tag, a confirmation string and a mask

    @property
    def raw(self):
        # One round value: data pad, data-tag mask, confirmation, two child masks.
        return self.block + 4 * self.tag

    @property
    def data_key(self):
        return self.block + self.tag if self.toeplitz else self.block * 64

    @property
    def round_key(self):
        return self.raw + self.tag if self.toeplitz else self.raw * 64

    @property
    def seed(self):
        return self.data_key + self.round_key + 8 * self.tag

    @property
    def share(self):
        # Payload of one route frame: a share of the round value and, in a veiled profile,
        # a share of the round tag.
        return self.raw + self.tag if self.veiled else self.raw

    @property
    def round_bytes(self):
        # The route frames, the public header (absent in a veiled profile), the confirmation.
        return (self.routes * (4 + self.share) + (0 if self.veiled else 4 + self.tag)
                + 4 + self.tag)

    @property
    def data_bytes(self):
        return 4 + self.block + self.tag

    @property
    def fresh(self):
        # Secret random bytes the sender draws for one attempt.
        return (self.routes * self.raw
                + ((self.routes - 1) * self.tag if self.veiled else 0))


PILOT_1 = Profile("IC-PILOT-1", 32, False)
PILOT_2 = Profile("IC-PILOT-2", 1024, True)
PILOT_3 = Profile("IC-PILOT-3", 1024, True, True)
# Two routes, of which the adversary may read one: a leased line and a mobile operator.
PILOT_4 = Profile("IC-PILOT-4", 1024, True, True, routes=2)
# Tags of 128 bits: the bounds are divided by 2^128 instead of 2^64.
PILOT_5 = Profile("IC-PILOT-5", 1024, True, True, tag=16)
PILOT_6 = Profile("IC-PILOT-6", 1024, True, True, routes=2, tag=16)
PROFILES = {profile.name: profile
            for profile in (PILOT_1, PILOT_2, PILOT_3, PILOT_4, PILOT_5, PILOT_6)}
PROFILE = PILOT_1.name
SEED_BYTES = PILOT_1.seed


def wire_id(name):
    if not FIRST_ROOT <= name < ID_LIMIT:
        raise ValueError("ID outside single-session profile")
    return name.to_bytes(4, "big")


def parse_frame(frame, payload_size):
    if len(frame) != 4 + payload_size:
        raise ValueError("unexpected frame length")
    name = int.from_bytes(frame[:4], "big")
    if name < FIRST_ROOT:
        raise ValueError("reserved ID")
    return name, frame[4:]


def children(name):
    if not FIRST_ROOT <= name < PARENT_LIMIT:
        raise ValueError("no encodable children for this attempt")
    return 2 * name, 2 * name + 1


def xor_bytes(left, right):
    if len(left) != len(right):
        raise ValueError("XOR field widths differ")
    return (int.from_bytes(left, "big") ^ int.from_bytes(right, "big")).to_bytes(len(left), "big")


if hasattr(int, "bit_count"):
    def parity(value):
        return value.bit_count() & 1
else:
    def parity(value):
        return bin(value).count("1") & 1


class MatrixHash:
    """AuthRound.bitHash: one 64-bit key column per message bit."""

    def __init__(self, key, size):
        if len(key) != 64 * size:
            raise ValueError("matrix key width differs from profile")
        self.size = size
        self.columns = tuple(int.from_bytes(key[i:i + 8], "big") for i in range(0, len(key), 8))

    def tag(self, pad, value):
        # The most significant bit of the first byte is consumed first.
        if len(pad) != 8 or len(value) != self.size:
            raise ValueError("message or tag-mask width differs from profile")
        acc = int.from_bytes(pad, "big")
        for byte_index, byte in enumerate(value):
            for bit in range(8):
                if byte & (0x80 >> bit):
                    acc ^= self.columns[8 * byte_index + bit]
        return acc.to_bytes(8, "big")


class ToeplitzHash:
    """Toeplitz.hash: a message of L bits and a key of L + W - 1 bits give a W-bit tag.

    Tag bit p, most significant first, is the parity of the message ANDed with the key window
    that starts at key bit p. The stored key has L + W bits; its last bit is never read. `W`
    is 64 unless the profile says otherwise.
    """

    def __init__(self, key, size, width=8):
        if len(key) != size + width:
            raise ValueError("Toeplitz key width differs from profile")
        self.size, self.width = size, width
        whole = int.from_bytes(key, "big")
        mask = (1 << (8 * size)) - 1
        bits = 8 * width
        self.windows = tuple((whole >> (bits - p)) & mask for p in range(bits))

    def tag(self, pad, value):
        if len(pad) != self.width or len(value) != self.size:
            raise ValueError("message or tag-mask width differs from profile")
        message = int.from_bytes(value, "big")
        acc = 0
        for window in self.windows:
            acc = (acc << 1) | parity(message & window)
        return (acc ^ int.from_bytes(pad, "big")).to_bytes(self.width, "big")


def encode_block(size, seq, last, body):
    """Records.encode: number, end-of-record flag, body length, body, zero padding."""
    if not 0 <= seq < ID_LIMIT or len(body) > size - BLOCK_HEADER or len(body) >= 1 << 15:
        raise ValueError("block does not fit the protected text")
    word = (0x8000 if last else 0) | len(body)
    return (seq.to_bytes(4, "big") + word.to_bytes(2, "big") + body
            + bytes(size - BLOCK_HEADER - len(body)))


def decode_block(size, text):
    """Records.decode: None for a wrong width, an oversized body or nonzero padding."""
    if len(text) != size or size < BLOCK_HEADER:
        return None
    word = int.from_bytes(text[4:6], "big")
    length = word & 0x7FFF
    if length > size - BLOCK_HEADER or any(text[BLOCK_HEADER + length:]):
        return None
    return (int.from_bytes(text[:4], "big"), bool(word & 0x8000),
            text[BLOCK_HEADER:BLOCK_HEADER + length])


def released(blocks):
    """Records.released: complete records from blocks in arrival order.

    The first block seen for a number is used. Blocks are taken in order 0, 1, 2, ... up to
    the first missing number; bodies are joined up to each end-of-record flag.
    """
    first = {}
    for seq, last, body in blocks:
        first.setdefault(seq, (last, body))
    records, current, index = [], b"", 0
    while index in first:
        last, body = first[index]
        current += body
        if last:
            records.append(current)
            current = b""
        index += 1
    return records


@dataclass(frozen=True)
class Material:
    chunk: bytes
    ack: bytes
    first: bytes
    second: bytes

    @classmethod
    def from_raw(cls, raw, block=32, tag=8):
        if len(raw) != block + 4 * tag:
            raise ValueError("round value width differs from profile")
        return cls(raw[:block + tag], raw[block + tag:block + 2 * tag],
                   raw[block + 2 * tag:block + 3 * tag], raw[block + 3 * tag:])


@dataclass(frozen=True)
class RoundFrames:
    header: bytes
    routes: tuple


class SessionLimit(RuntimeError):
    """A provisioned limit of this session is used up; the work goes on in a fresh session."""


MODEL_READS_IN_FLIGHT = ("one session with a preloaded shared secret, one direction; the "
                         "adversary names all but one of the %d routes at most when an "
                         "attempt is sent, reads their frames at once and may use them in "
                         "any later step")
MODEL_UNOBSERVED = ("one session with a preloaded shared secret, one direction; the adversary "
                    "does not observe an attempt before its delivery and leaves at least one "
                    "route of each delivered attempt unread")
# The special form of Carry.toeplitz_carry stated for each profile.
CARRY_THEOREMS = {PILOT_3.name: "Carry.pilot3_carry", PILOT_4.name: "Carry.pilot4_carry",
                  PILOT_5.name: "Carry.pilot5_carry", PILOT_6.name: "Carry.pilot5_carry"}


def risk_report(profile, max_checks, max_answers, strict=False):
    """What the Lean model states for one session of `profile`, and for which numbers.

    The bounds are functions of two indices of the model strategy: `r`, the deliveries of
    attempts and rounds of the adversary's own presented to the receiver, and `q`, the
    confirmations brought to the sender before the receiver has processed the attempt. A
    session limit bounds an index only with `strict` counting, where the device counts every
    complete round set and every confirmation frame it is given; with the default counting
    it counts only the checks and comparisons it actually makes, and a set under a spent
    mask or an answer nobody waits for costs the model an index but the device nothing.

    Fractions are under "failure", "secrecy_stopped" and "secrecy_continued"; a missing
    key means the model states no such bound for the profile or for unlimited indices.
    """
    from fractions import Fraction
    report = {"profile": profile.name, "max_checks": max_checks, "max_answers": max_answers,
              "counting": "presented" if strict else "performed",
              "indices": "r = max_checks, q = max_answers, as bounds on the model strategy"}
    if not profile.toeplitz:
        report["note"] = "the model states no numeric bound for this profile"
        return report
    exponent, bits = 8 * profile.raw - 2, 8 * profile.tag
    report["model"] = (MODEL_READS_IN_FLIGHT % profile.routes if profile.veiled
                       else MODEL_UNOBSERVED)
    report["failure_event"] = ("the published records are not a prefix of the stream, or the "
                               "bad outcome of the game, or an early confirmation matched")
    report["failure_formula"] = "(5r + q)/2^%d + r/2^%d" % (bits, exponent)
    report["failure_theorem"] = "Veil.toeplitz_veil" if profile.veiled else "Await.toeplitz_await"
    if profile.veiled:
        report["secrecy_event"] = ("difference, between two streams of the same number of "
                                   "blocks, of the probability of a verdict on the log of "
                                   "the game, including what the strategy announces of its "
                                   "readings in flight")
        report["secrecy_stopped_formula"] = "(9r + q)/2^%d" % bits
        report["secrecy_stopped_theorem"] = "Carry.toeplitz_fraction"
        report["secrecy_stopped_scope"] = ("the game that stops when an early confirmation "
                                           "matches or the receiver accepts a round of the "
                                           "adversary's own")
        report["secrecy_continued_formula"] = "(19r + 3q)/2^%d" % bits
        report["secrecy_continued_theorem"] = CARRY_THEOREMS.get(
            profile.name, "Carry.toeplitz_carry")
        report["secrecy_continued_scope"] = ("the same game followed, after those two events, "
                                             "by any bounded function of the stopping step "
                                             "and the state before it, both directions; "
                                             "steps before them are the model's")
    else:
        report["secrecy_note"] = ("not stated for this profile: the secrecy theorems are "
                                  "proven for the profiles whose round tag is split across "
                                  "the routes (IC-PILOT-3, IC-PILOT-4, IC-PILOT-5, IC-PILOT-6)")
    if max_checks is None or max_answers is None:
        report["numbers"] = "none: without both session limits r and q are not fixed"
        return report
    report["limits_bound_the_indices"] = bool(strict)
    if not strict:
        report["numbers"] = ("for the model indices only: with counting of performed steps "
                             "the limits do not bound r and q; provision with strict counting")
    r, q = max_checks, max_answers
    report["failure"] = Fraction(5 * r + q, 2 ** bits) + Fraction(r, 2 ** exponent)
    if profile.veiled:
        report["secrecy_stopped"] = Fraction(9 * r + q, 2 ** bits)
        report["secrecy_continued"] = Fraction(19 * r + 3 * q, 2 ** bits)
    return report


@contextmanager
def transaction(db):
    db.execute("BEGIN IMMEDIATE")
    try:
        yield
        db.commit()
    except BaseException:
        db.rollback()
        raise


class EntropyShort(RuntimeError):
    """The entropy pool holds fewer bytes than were asked for; nothing was taken."""


class EntropyPool:
    """Secret random bytes collected ahead of time and used once.

    A slow source fills the pool while the link is idle; rounds draw from it later. A byte
    leaves the pool durably before it is returned, so a crash or a restart never hands the
    same byte out twice. The pool is never stretched: when it holds less than a round needs,
    the round is not started. The pool is secret material at rest, like a store.
    """

    def __init__(self, path):
        self.db = sqlite3.connect(str(path), isolation_level=None)
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.execute("PRAGMA secure_delete=ON")
        with transaction(self.db):
            self.db.execute("CREATE TABLE IF NOT EXISTS pool"
                            " (id INTEGER PRIMARY KEY AUTOINCREMENT, bytes BLOB NOT NULL)")

    def add(self, data):
        if data:
            with transaction(self.db):
                self.db.execute("INSERT INTO pool (bytes) VALUES (?)", (bytes(data),))
        return self.left()

    def left(self):
        return self.db.execute(
            "SELECT coalesce(sum(length(bytes)), 0) FROM pool").fetchone()[0]

    def take(self, count):
        """Exactly `count` bytes, removed from the pool before they are returned."""
        taken, need = [], count
        with transaction(self.db):
            for row, value in self.db.execute(
                    "SELECT id, bytes FROM pool ORDER BY id").fetchall():
                if need == 0:
                    break
                part = value[:need]
                taken.append(part)
                need -= len(part)
                if len(part) == len(value):
                    self.db.execute("DELETE FROM pool WHERE id=?", (row,))
                else:
                    self.db.execute("UPDATE pool SET bytes=? WHERE id=?",
                                    (value[len(part):], row))
            if need:
                raise EntropyShort("entropy pool holds %d bytes fewer than needed" % need)
        return b"".join(taken)

    def close(self):
        self.db.close()


def next_label(identifiers):
    """Public label of the session whose secret is made of the keys with these identifiers."""
    return hashlib.sha256("\n".join(identifiers).encode("ascii")).digest()[:8]


class _Undo(Exception):
    """Leave a store step without committing it."""


class SessionClosed(RuntimeError):
    """The store takes no protocol step: a rollover has ended its session, the session was
    made by a rollover and still waits for the other side's receipt, or it was abandoned."""


def write_durably(path, text):
    """Write a small file and force it to the disk before the caller goes on."""
    with Path(path).open("x", encoding="ascii") as handle:
        handle.write(text)
        handle.flush()
        os.fsync(handle.fileno())


def move_once(source, target):
    """Give a file its final name without ever replacing an existing file."""
    # All callers stage in the destination directory. Windows rename refuses
    # an existing target. POSIX rename would replace it, so keep link/unlink there.
    if os.name == "nt":
        os.rename(str(source), str(target))
    else:
        os.link(str(source), str(target))
        os.unlink(str(source))


def control_block(size, purpose, fields):
    """A control block: the reserved prefix, the version, the purpose, the fields, zeros."""
    text = CONTROL_PREFIX + bytes([CONTROL_VERSION, purpose]) + fields
    if len(text) > size:
        raise ValueError("control fields do not fit the block")
    return text + bytes(size - len(text))


def receipt_shape(profile):
    """How a receipt is cut from the pads of the keys named for the next session: how many
    keys there are, how many parts the receipt has and how many bytes one part has.

    The pads are longer than the secret. Of their spare bytes, past the secret, the last
    `parts * tag` are the one-time masks of the receipt and the ones before them are its
    Toeplitz key: a part of `size` bytes needs `size + tag` key bytes. The number of parts
    is the smallest for which the parts hold the fields of the transition and the secret.
    """
    count = -(-profile.seed // profile.block)
    spare = count * profile.block - profile.seed
    for parts in range(1, spare // profile.tag):
        size = spare - (parts + 1) * profile.tag
        if size > 0 and parts * size >= RECEIPT_HEAD + profile.seed:
            return count, parts, size
    raise ValueError("the keys of this profile leave no room for a receipt")


def receipt_cut(profile, pads):
    """The pads of the named keys, in the order of their names, cut into the new secret,
    the Toeplitz key of the receipt and its one-time masks. No byte is in two of them."""
    count, parts, _ = receipt_shape(profile)
    if len(pads) != count * profile.block:
        raise ValueError("the pads differ from the profile")
    masks = len(pads) - parts * profile.tag
    return pads[:profile.seed], pads[profile.seed:masks], pads[masks:]


def receipt_parts(profile, issuer, old_session, new_session, secret):
    """What a receipt compares: the fields of the transition, then the whole new secret,
    zeros after it, cut into parts. Both sides build it from what they hold."""
    taker = "bob" if issuer == "alice" else "alice"
    _, parts, size = receipt_shape(profile)
    text = (CONTROL_PREFIX + bytes([CONTROL_VERSION, PURPOSE_RECEIPT, ROLLOVER_CODES[profile.name],
                                    ROLE_CODES[issuer], ROLE_CODES[taker]])
            + old_session + new_session + secret)
    if (len(secret) != profile.seed or len(old_session) != 8 or len(new_session) != 8
            or len(text) > parts * size):
        raise ValueError("the receipt does not cover this secret")
    text += bytes(parts * size - len(text))
    return [text[size * index:size * (index + 1)] for index in range(parts)]


def receipt_tags(profile, key, masks, parts):
    """One Toeplitz tag per part, all under the key `key`; part `j` is masked with the
    `j`-th mask. The receipt is these tags one after another: a function of the secret and
    the key, added bit by bit to masks that are used nowhere else."""
    _, count, size = receipt_shape(profile)
    hasher, tag = ToeplitzHash(key, size, profile.tag), profile.tag
    if len(masks) != count * tag or len(parts) != count:
        raise ValueError("receipt masks or parts differ from the profile")
    return b"".join(hasher.tag(masks[tag * index:tag * (index + 1)], part)
                    for index, part in enumerate(parts))


def staged(path):
    """Where a new store or a new anchor is written before the old store commits its spending."""
    path = Path(path)
    return path.with_name(path.name + ".staged")


def provision(path, role, seed, direction="parity", profile=PILOT_1, session=bytes(8),
              max_checks=None, max_answers=None, anchor=None, strict=False, status=True,
              opening=None, depth=0, *, whole_batches=False, rotation_starts=None, session_cap=None,
              stream=False, managed=False):
    """Create one fresh store. Existing stores must be reopened; never reseeded.

    `session` is a public eight-byte label shared by the two stores of one session.
    `max_checks` bounds the round tag checks the store will ever make as a receiver and
    `max_answers` the confirmation comparisons it will make as a sender; `None` is no limit.
    With `strict` the store counts every complete round set and every confirmation frame it
    is given, whether or not a check or a comparison follows; only then do the limits bound
    the indices `r` and `q` of the model. `anchor` names a new file that stands for a
    monotonic counter kept outside the store; such a store opens only together with it.
    `status=False` makes a session whose receiver sends no publication count.
    `opening=(key, masks, old_session)` makes a store that takes no protocol step until
    `Endpoint.open_with_receipt` accepts the other side's receipt: the side that hands keys
    out for a rollover waits for it. `key` is the Toeplitz key of the receipt and `masks`
    its one-time masks, both cut from the pads of the named keys (`receipt_cut`). Every
    store records the control version and how many rollovers lie between it and the first
    provisioning (`depth`).
    """
    if (role not in ("alice", "bob") or len(seed) != profile.seed or len(session) != 8
            or direction not in ("parity", "alice-to-bob")
            or any(limit is not None and (not isinstance(limit, int) or limit < 0)
                   for limit in (max_checks, max_answers))):
        raise ValueError("invalid provisioning input")
    if type(managed) is not bool or (managed and not stream):
        raise ValueError("managed state requires stream mode")
    if type(stream) is not bool or (stream and session_cap is None):
        raise ValueError("stream mode requires a bounded chain")
    if session_cap is not None and (type(session_cap) is not int or rotation_starts is None
                                    or not 0 <= depth < session_cap < 2**63):
        raise ValueError("a bounded chain requires a start cap and an available session")
    if rotation_starts is not None and (not whole_batches or type(rotation_starts) is not int
                                        or not 4 <= rotation_starts < 2**63):
        raise ValueError("rotation-first stores require a start cap of at least four")
    if whole_batches and (profile != PILOT_6 or direction != "alice-to-bob" or not strict
                          or status or anchor is None or max_checks is None or max_answers is None
                          or len(session) != 8 or session == bytes(8)):
        raise ValueError("batch stores require profile 6, a label, strict limits and an anchor")
    if stream and (int.from_bytes(session, "big") + session_cap - depth > 2**64
                   or int.from_bytes(session, "big") <= depth):
        raise ValueError("invalid stream label interval")
    path = Path(path)
    with path.open("xb"):
        pass
    db = None
    try:
        db = sqlite3.connect(str(path), isolation_level=None)
        db.execute("PRAGMA synchronous=FULL")
        db.execute("PRAGMA secure_delete=ON")
        with transaction(db):
            db.execute("CREATE TABLE config (id INTEGER PRIMARY KEY CHECK(id=1), profile TEXT,"
                       " role TEXT, direction TEXT, generation INTEGER,"
                       " round_key BLOB, data_key BLOB, session BLOB,"
                       " consumed INTEGER, published INTEGER, digest BLOB)")
            db.execute("CREATE TABLE masks (name INTEGER PRIMARY KEY, value BLOB NOT NULL)")
            db.execute("CREATE TABLE chunks (name INTEGER PRIMARY KEY, value BLOB NOT NULL)")
            # Sender: wire frames of the blocks already sealed. Receiver: verified blocks
            # that are not yet part of a published record.
            db.execute("CREATE TABLE outbox (seq INTEGER PRIMARY KEY, last INTEGER NOT NULL,"
                       " frame BLOB NOT NULL)")
            db.execute("CREATE TABLE inbox (seq INTEGER PRIMARY KEY, last INTEGER NOT NULL,"
                       " body BLOB NOT NULL)")
            # Provisioning order: data-hash key, round-hash key, then eight root masks.
            masks = profile.data_key + profile.round_key
            db.execute("INSERT INTO config VALUES (1, ?, ?, ?, 0, ?, ?, ?, 0, 0, NULL)",
                       (profile.name, role, direction, seed[profile.data_key:masks],
                        seed[:profile.data_key], session))
            for i in range(8):
                offset = masks + profile.tag * i
                db.execute("INSERT INTO masks VALUES (?, ?)",
                           (8 + i, seed[offset:offset + profile.tag]))
            # Events the model's bound counts, and how many of them this session may spend.
            db.execute("CREATE TABLE limits (id INTEGER PRIMARY KEY CHECK(id=1),"
                       " max_checks INTEGER, max_answers INTEGER,"
                       " checks INTEGER NOT NULL, answers INTEGER NOT NULL)")
            db.execute("INSERT INTO limits VALUES (1, ?, ?, 0, 0)", (max_checks, max_answers))
            # `mark` counts the opens and the steps that changed the store; the anchor file
            # repeats it after every such step.
            db.execute("CREATE TABLE options (name TEXT PRIMARY KEY, value INTEGER NOT NULL)")
            db.executemany("INSERT INTO options VALUES (?, ?)",
                           [("anchor", int(anchor is not None)), ("mark", 0),
                            ("strict", int(bool(strict))), ("status", int(bool(status))),
                            ("closed", 0), ("locked", int(opening is not None)),
                            ("abandoned", 0), ("control", CONTROL_VERSION),
                            ("depth", depth), ("released", 0)])
            if whole_batches:
                # Marker 2 prevents older batch readers from bypassing the reservation.
                db.execute("INSERT INTO options VALUES ('whole_batches', ?)",
                           (4 if stream else 3 if session_cap is not None else
                            1 if rotation_starts is None else 2,))
                if stream:
                    if managed:
                        db.execute("CREATE TABLE recovery (name INTEGER PRIMARY KEY,"
                                   " first BLOB NOT NULL, second BLOB NOT NULL)")
                    identity = secrets.token_hex(16)
                    db.execute("CREATE TABLE stream_identity (id INTEGER PRIMARY KEY CHECK(id=1),"
                               " identity TEXT NOT NULL)")
                    db.execute("INSERT INTO stream_identity VALUES (1, ?)", (identity,))
                    db.execute("CREATE TABLE stream_repairs (seq INTEGER PRIMARY KEY,"
                               " target INTEGER NOT NULL)")
                    # 0 open, 1 frozen for one ticket, 2 awaiting trusted activation notice.
                    phase = 2 if depth and role == "bob" else 0
                    db.executemany("INSERT INTO options VALUES (?, ?)",
                                   [("stream_phase", phase), ("outstanding", 0)])
                if session_cap is not None:
                    db.executemany("INSERT INTO options VALUES (?, ?)",
                                   [("session_cap", session_cap), ("last_accepted", 0)])
                if rotation_starts is not None:
                    db.executemany("INSERT INTO options VALUES (?, ?)",
                                   [("max_starts", rotation_starts), ("starts", 0)])
            if opening is not None:
                # The one-time key and masks of the receipt and the session it must name.
                db.execute("CREATE TABLE opening (id INTEGER PRIMARY KEY CHECK(id=1),"
                           " key BLOB NOT NULL, masks BLOB NOT NULL,"
                           " old_session BLOB NOT NULL, attempts_left INTEGER NOT NULL)")
                db.execute("INSERT INTO opening VALUES (1, ?, ?, ?, ?)",
                           tuple(opening) + (RECEIPT_ATTEMPTS,))
            # Keys cut from data keys for another device's cipher, until they are handed out,
            # and, on the side that hands them out, the grants that name their data keys.
            db.execute("CREATE TABLE supplied (name INTEGER NOT NULL, part INTEGER NOT NULL,"
                       " value BLOB NOT NULL, PRIMARY KEY (name, part))")
            db.execute("CREATE TABLE grants (name INTEGER PRIMARY KEY, frame BLOB NOT NULL)")
        if anchor is not None:
            write_durably(anchor, _anchor_text(identity if stream else None, 0))
    except BaseException:
        if db is not None:
            db.close()
        path.unlink()
        raise
    else:
        db.close()


def peek(path):
    """What a store still holds, read without opening it as an endpoint.

    Nothing is spent and no running handle is fenced. `keys_to_send_under` counts the
    one-time data keys this side may seal a block with; each carries at most
    `file_bytes_per_key` bytes of a file.
    """
    db = sqlite3.connect(Path(path).resolve().as_uri() + "?mode=ro", uri=True)
    try:
        name, role, direction = db.execute(
            "SELECT profile, role, direction FROM config WHERE id=1").fetchone()
        keys = [key for key, in db.execute("SELECT name FROM chunks ORDER BY name")]
        masks, = db.execute("SELECT count(*) FROM masks WHERE name < ?",
                            (PARENT_LIMIT,)).fetchone()
        tables = {table for table, in db.execute(
            "SELECT name FROM sqlite_master WHERE type='table'")}
        cut, = (db.execute("SELECT count(*) FROM supplied").fetchone()
                if "supplied" in tables else (0,))
        options = (dict(db.execute("SELECT name, value FROM options"))
                   if "options" in tables else {})
        move = (db.execute("SELECT role, new_session, new_store, new_anchor FROM transition"
                           " WHERE id=1").fetchone() if "transition" in tables else None)
        columns = ({column for _, column, *_ in db.execute("PRAGMA table_info(opening)")}
                   if "opening" in tables else set())
        # A store that waits for a receipt of an earlier kit keeps another layout here.
        left = (db.execute("SELECT attempts_left FROM opening WHERE id=1").fetchone()
                if "key" in columns and "digest" not in columns else None)
        label, = db.execute("SELECT session FROM config WHERE id=1").fetchone()
    finally:
        db.close()
    profile = PROFILES[name]
    mine = [key for key in keys
            if (role == "alice") == (direction == "alice-to-bob" or key % 2 == 0)]
    capacity = profile.block - BLOCK_HEADER
    return {"profile": profile.name, "role": role, "mode": direction,
            "keys_to_send_under": len(mine), "keys_to_check_with": len(keys) - len(mine),
            "keys_loaded_without_rounds": sum(1 for key in keys if key >= PARENT_LIMIT),
            "file_bytes_per_key": capacity,
            "file_bytes_this_side_can_send": len(mine) * capacity,
            "keys_for_another_cipher_per_data_key": profile.block // KEY_BYTES,
            "keys_for_another_cipher_cut_and_waiting": cut,
            # Keys that left this store in answers of key supply, counted in the step that
            # deleted them: handed out on Alice's side, fetched on Bob's.
            "keys_for_another_cipher_released": options.get("released", 0),
            "round_masks_left": masks,
            "session": label.hex(),
            "session_state": ("abandoned" if options.get("abandoned", 0) else
                              "closed_by_rollover" if options.get("closed", 0) else
                              "locked_by_an_earlier_version"
                              if options.get("locked", 0) and left is None else
                              "waits_for_receipt" if options.get("locked", 0) else "open"),
            "rollover_depth": options.get("depth", 0),
            "closed_by_rollover": bool(options.get("closed", 0)),
            "waits_for_receipt": bool(options.get("locked", 0)),
            "receipt_checks_left": None if left is None else left[0],
            "control_version": options.get("control", 0),
            "transition": None if move is None else {
                "role": move[0], "new_session": move[1].hex(), "new_store": move[2],
                "new_anchor": move[3]}}


def _anchor_text(identity, mark):
    return str(mark) if identity is None else "stream1:%s:%d" % (identity, mark)


def _anchor_id(db):
    identity, = db.execute("SELECT identity FROM stream_identity WHERE id=1").fetchone()
    if (type(identity) is not str or len(identity) != 32
            or any(x not in "0123456789abcdef" for x in identity)):
        raise RuntimeError("invalid stream identity")
    return identity


def _read_mark(path, identity):
    try:
        text = path.read_text(encoding="ascii")
        if identity is None:
            return int(text)
        mark = int(text.split(":")[-1])
        if not 0 <= mark < 2**63 or text != _anchor_text(identity, mark):
            raise ValueError
        return mark
    except (OSError, ValueError):
        raise RuntimeError("missing, mismatched or invalid anchor") from None


def _publish_mark(path, identity, mark):
    # A fixed scratch name could alias another provisioned file.
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent,
                                     encoding="ascii", delete=False) as handle:
        staging = Path(handle.name)
        handle.write(_anchor_text(identity, mark))
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(str(staging), str(path))


def recover_stream_anchor(store, anchor, *, role, session, depth):
    """Offline only. All owners must be stopped. Never return an interrupted result."""
    path = Path(anchor)
    db = sqlite3.connect(Path(store).resolve().as_uri() + "?mode=rw", uri=True,
                         isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        db.execute("PRAGMA secure_delete=ON")
        with transaction(db):
            if db.execute("PRAGMA integrity_check").fetchall() != [("ok",)]:
                raise RuntimeError("store integrity check failed")
            opts = dict(db.execute("SELECT name, value FROM options"))
            config = db.execute("SELECT role, session, profile FROM config WHERE id=1").fetchone()
            target = opts.get("mark")
            if (opts.get("whole_batches") != 4 or opts.get("anchor") != 1
                    or type(role) is not str or role not in ("alice", "bob")
                    or type(session) is not bytes or len(session) != 8
                    or config != (role, session, PILOT_6.name)
                    or type(depth) is not int or depth != opts.get("depth")
                    or type(target) is not int or not 1 <= target < 2**63
                    or not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' "
                                      "AND name='stream_identity'").fetchone()):
                raise RuntimeError("not the expected recoverable stream store")
            identity = _anchor_id(db)
            if _read_mark(path, identity) != target - 1:
                raise RuntimeError("recovery requires exactly one missing anchor update")
            # Fence even a handle whose write raised after its SQLite commit.
            db.execute("UPDATE config SET generation=generation+1 WHERE id=1")
            db.execute("INSERT INTO stream_repairs (target) VALUES (?)", (target,))
        # The durable repair record is an intent. A crash here allows a logged retry.
        with transaction(db):
            if (db.execute("SELECT value FROM options WHERE name='mark'").fetchone() != (target,)
                    or _read_mark(path, identity) != target - 1):
                raise RuntimeError("store changed during recovery")
            _publish_mark(path, identity, target)
        return target
    finally:
        db.close()


class Endpoint:
    """One owner per store. A successful reopen fences older handles."""

    _batch_only = False

    def __init__(self, path, anchor=None, *, minimum=0):
        self.db = sqlite3.connect(Path(path).resolve().as_uri() + "?mode=rw", uri=True,
                                  isolation_level=None)
        self.pending = {}  # Managed streams reload only unresolved control sends.
        # The anchor stands for a monotonic counter outside the store. The store keeps a
        # mark that grows with every open and every step that changes it, and the anchor
        # repeats the mark once the step is committed. A store whose mark is behind its
        # anchor is a restored copy; a handle whose mark is not the anchor's has been
        # overtaken by another copy. A result leaves a step only after both were written.
        self.anchor = None if anchor is None else Path(anchor)
        self.mark = None
        try:
            self.db.execute("PRAGMA synchronous=FULL")
            self.db.execute("PRAGMA secure_delete=ON")
            with transaction(self.db):
                row = self.db.execute("SELECT profile, role, generation, round_key, data_key,"
                                      " direction, session FROM config WHERE id=1").fetchone()
                profile = None if row is None else PROFILES.get(row[0])
                if (profile is None or row[1] not in ("alice", "bob")
                        or len(row[3]) != profile.round_key or len(row[4]) != profile.data_key
                        or row[5] not in ("parity", "alice-to-bob")):
                    raise ValueError("unsupported endpoint store")
                self.profile = profile
                self.role = row[1]
                self.generation = row[2] + 1
                if profile.toeplitz:
                    self.round_hash = ToeplitzHash(row[3], profile.raw, profile.tag)
                    self.data_hash = ToeplitzHash(row[4], profile.block, profile.tag)
                else:
                    self.round_hash = MatrixHash(row[3], profile.raw)
                    self.data_hash = MatrixHash(row[4], profile.block)
                self.direction = row[5]
                self.session = row[6]
                tables = {name for name, in self.db.execute(
                    "SELECT name FROM sqlite_master WHERE type='table'")}
                self.limited = "limits" in tables
                options = (dict(self.db.execute("SELECT name, value FROM options"))
                           if "options" in tables else {})
                mode = options.get("whole_batches", 0)
                self.rotation_starts = options.get("max_starts")
                self.session_cap = options.get("session_cap")
                self.stream = mode == 4
                self.managed = self.stream and "recovery" in tables
                self.anchor_id = (_anchor_id(self.db) if self.stream and
                                  "stream_identity" in tables else None)
                if mode in (3, 4):
                    if (type(self.session_cap) is not int or type(options.get("depth")) is not int
                            or not 0 <= options["depth"] < self.session_cap < 2**63
                            or type(options.get("last_accepted")) is not int
                            or not 0 <= options["last_accepted"] < PARENT_LIMIT):
                        raise ValueError("invalid chain ledger")
                elif self.session_cap is not None or "last_accepted" in options:
                    raise ValueError("inconsistent chain marker")
                if self.stream:
                    phase, pending = options.get("stream_phase"), options.get("outstanding")
                    label = int.from_bytes(self.session, "big")
                    if (type(phase) is not int or phase not in (0, 1, 2)
                            or (self.role == "alice" and phase != 0)
                            or (phase == 2 and not options["depth"])
                            or type(pending) is not int or not (pending == 0 or
                                (self.role == "alice" and FIRST_ROOT <= pending < PARENT_LIMIT))
                            or not options["depth"] < label
                            or label + self.session_cap - options["depth"] > 2**64):
                        raise ValueError("invalid stream ledger")
                elif "stream_phase" in options or "outstanding" in options:
                    raise ValueError("inconsistent stream marker")
                if mode in (2, 3, 4):
                    if (type(self.rotation_starts) is not int or not 4 <= self.rotation_starts < 2**63
                            or type(options.get("starts")) is not int
                            or not 0 <= options["starts"] <= self.rotation_starts):
                        raise ValueError("invalid rotation start ledger")
                elif self.rotation_starts is not None or "starts" in options:
                    raise ValueError("inconsistent batch marker")
                if mode not in ((1, 2, 3, 4) if self._batch_only else (0,)):
                    raise ValueError("incompatible store interface")
                self.strict = bool(options.get("strict", 0))
                self.status = bool(options.get("status", 1))
                self.closed = bool(options.get("closed", 0))
                self.locked = bool(options.get("locked", 0))
                self.abandoned = bool(options.get("abandoned", 0))
                self.control = options.get("control", 0)
                self.depth = options.get("depth", 0)
                # Data keys that an earlier kit loaded without rounds, under names no round
                # can produce. No theorem covers a session that holds them.
                self.loaded, = self.db.execute("SELECT count(*) FROM chunks WHERE name >= ?",
                                               (PARENT_LIMIT,)).fetchone()
                if options.get("anchor", 0) and self.anchor is None:
                    raise RuntimeError("this store was provisioned with an anchor and opens "
                                       "only together with it")
                if self.anchor is not None and not options.get("anchor", 0):
                    raise RuntimeError("this store was provisioned without an anchor")
                if self.managed and self.role == "alice":
                    for i, first, second in self.db.execute("SELECT * FROM recovery"):
                        if (i != pending or not 8 <= i <= 11 or self.pending
                                or len(first) != 4 + profile.share or len(second) != len(first)
                                or first[:4] != wire_id(i) or second[:4] != wire_id(i)):
                            raise RuntimeError("invalid pending control send")
                        raw = xor_bytes(first[4:4+profile.raw], second[4:4+profile.raw])
                        self.pending[i] = Material.from_raw(raw, profile.block, profile.tag)
                if self.anchor is not None:
                    if (type(minimum) is not int or minimum < 0 or type(options["mark"]) is not int
                            or not at_least(options["mark"], minimum)):
                        raise PermissionError("device mark predates controller checkpoint")
                    anchored = self._anchored()
                    if self.stream and anchored != options["mark"]:
                        raise RuntimeError("stream store and external mark differ")
                    if anchored > options["mark"]:
                        raise RuntimeError("store is older than its anchor: a restored copy "
                                           "is refused, provision a fresh session")
                    self.mark = options["mark"] + 1
                    self.db.execute("UPDATE options SET value=? WHERE name='mark'",
                                    (self.mark,))
                self.db.execute("UPDATE config SET generation=? WHERE id=1", (self.generation,))
            if self.mark is not None:
                self._write_anchor()
            self._sweep()
        except BaseException:
            self.db.close()
            raise

    def _anchored(self):
        return _read_mark(self.anchor, self.anchor_id)

    def _write_anchor(self):
        _publish_mark(self.anchor, self.anchor_id, self.mark)

    def close(self):
        self.pending.clear()
        self.db.close()

    @contextmanager
    def _step(self):
        changed = False
        with transaction(self.db):
            generation, = self.db.execute("SELECT generation FROM config WHERE id=1").fetchone()
            if generation != self.generation:
                raise RuntimeError("endpoint has restarted; this handle has expired")
            if self.mark is not None:
                stored, = self.db.execute(
                    "SELECT value FROM options WHERE name='mark'").fetchone()
                if stored != self.mark or self._anchored() != self.mark:
                    raise RuntimeError("another copy of this store was opened; this handle "
                                       "has expired")
            before = self.db.total_changes
            yield
            changed = self.mark is not None and self.db.total_changes != before
            if changed:
                self.db.execute("UPDATE options SET value=? WHERE name='mark'",
                                (self.mark + 1,))
        if changed:
            # The store is committed; the counter outside it follows before the caller gets
            # the result of the step.
            self.mark += 1
            self._write_anchor()

    def _live(self):
        """Round, data-frame and key steps stop at a rollover. A session that gave its keys
        to the next one takes none of them, and a session made by a rollover takes none
        before the receipt. Reading the store and publishing verified records go on."""
        self._kept()
        if self.closed:
            raise SessionClosed("this session was closed by a rollover")

    def _kept(self):
        """What also stops the handing of keys that were cut before a rollover closed the
        session: a store that was given up, one that waits for a receipt, and one that holds
        keys an earlier kit loaded without rounds."""
        if self.abandoned:
            raise SessionClosed("this session was abandoned: provision a new one")
        if self.locked:
            raise SessionClosed("this session is not open yet: it waits for the receipt of "
                                "the other side's rollover")
        if self.loaded:
            raise SessionClosed("this store holds data keys that an earlier kit loaded "
                                "without rounds; this kit takes no step with it: provision "
                                "a new pair")

    def _spend(self, used, limit):
        """Count one bounded event of the session, or refuse it once the limit is reached."""
        if not self.limited:
            return
        count, bound = self.db.execute("SELECT %s, %s FROM limits WHERE id=1"
                                       % (used, limit)).fetchone()
        if bound is not None and count >= bound:
            raise SessionLimit("session limit reached: " + limit)
        self.db.execute("UPDATE limits SET %s=? WHERE id=1" % used, (count + 1,))

    def usage(self):
        """Limits of the session and what has been spent: checks at Bob, answers at Alice."""
        if not self.limited:
            return None
        with self._step():
            row = self.db.execute("SELECT max_checks, max_answers, checks, answers"
                                  " FROM limits WHERE id=1").fetchone()
        report = dict(zip(("max_checks", "max_answers", "checks", "answers"), row))
        report["counting"] = "presented" if self.strict else "performed"
        return report

    def _take_mask(self, name):
        row = self.db.execute("SELECT value FROM masks WHERE name=?", (name,)).fetchone()
        if row is not None:
            self.db.execute("DELETE FROM masks WHERE name=?", (name,))
            return row[0]
        return None

    def _take_chunk(self, name, *, purpose="data"):
        if self.stream:
            if not ((purpose == "local" and 12 <= name < PARENT_LIMIT)
                    or (purpose == "ticket" and 8 <= name <= 11)):
                raise SessionClosed("invalid use of a stream block")
        elif self.session_cap is not None and self.depth + 1 < self.session_cap:
            if purpose != "ticket" or not 8 <= name <= 11:
                raise SessionClosed("only ticket operations are allowed in a control session")
        row = self.db.execute("SELECT value FROM chunks WHERE name=?", (name,)).fetchone()
        if row is not None:
            self.db.execute("DELETE FROM chunks WHERE name=?", (name,))
            return row[0]
        return None

    def _grant(self, name, material):
        left, right = children(name)
        self.db.executemany("INSERT INTO masks VALUES (?, ?)",
                            [(left, material.first), (right, material.second)])
        self.db.execute("INSERT INTO chunks VALUES (?, ?)", (name, material.chunk))

    def _spend_start(self):
        # Part of the same transaction as removing the parent. A timeout never refunds it.
        result = self.db.execute("UPDATE options SET value=value+1 "
                                 "WHERE name='starts' AND value<?", (self.rotation_starts,))
        if result.rowcount != 1:
            raise SessionLimit("start limit reached")

    def start(self, name, random_bytes=secrets.token_bytes):
        if self.role != "alice":
            raise ValueError("only Alice starts rounds")
        self._live()
        children(name)  # Check the cap before consuming the parent or emitting any frame.
        prefix = wire_id(name)
        size = self.profile.raw
        with self._step():
            pad = self._take_mask(name)
            if pad is None:
                return None
            if self.rotation_starts is not None:
                self._spend_start()
            if self.stream:
                cur = self.db.execute("UPDATE options SET value=? WHERE name='outstanding' "
                                      "AND value=0", (name,))
                if cur.rowcount != 1:
                    raise SessionClosed("unresolved stream attempt")
            count, wide = self.profile.routes, self.profile.tag
            width = self.profile.fresh
            sample = random_bytes(width)
            if len(sample) != width:
                raise ValueError("round entropy input has the wrong width")
            # The round value, then one random share for every route but the last; the last
            # share makes the sum equal to the value.
            raw = sample[:size]
            shares = [sample[index * size:(index + 1) * size] for index in range(1, count)]
            last = raw
            for share in shares:
                last = xor_bytes(last, share)
            shares.append(last)
            tag = self.round_hash.tag(pad, raw)
            if self.profile.veiled:
                # Nothing readable on all routes but one depends on the round value or on
                # its tag: the tag is split with fresh masks exactly as the round value is.
                start = count * size
                parts = [sample[start + index * wide:start + (index + 1) * wide]
                         for index in range(count - 1)]
                rest = tag
                for part in parts:
                    rest = xor_bytes(rest, part)
                parts.append(rest)
                frames = RoundFrames(b"", tuple(prefix + share + part
                                                for share, part in zip(shares, parts)))
            else:
                frames = RoundFrames(prefix + tag, tuple(prefix + share for share in shares))
            material = Material.from_raw(raw, self.profile.block, wide)
            if self.managed and name < 12:
                self.db.execute("INSERT INTO recovery VALUES (?,?,?)", (name, *frames.routes))
        self.pending[name] = material
        return frames

    def _stream_receive(self, name, routes, claimed_tag):
        # The caller has parsed one complete set and entered the device transaction.
        floor, = self.db.execute(
            "SELECT value FROM options WHERE name='last_accepted'").fetchone()
        left, = self.db.execute("SELECT max_checks-checks FROM limits WHERE id=1").fetchone()
        action = receive_action(floor, left, name, 1, 1)
        if action == 0:
            raise SessionLimit("session limit reached: max_checks")
        self.db.execute("UPDATE limits SET checks=checks+1 WHERE id=1")
        if action == 1:
            return None
        row = self.db.execute("SELECT value FROM masks WHERE name=?", (name,)).fetchone()
        raw = xor_bytes(routes[0][1], routes[1][1])
        valid = row is not None and hmac.compare_digest(self.round_hash.tag(row[0], raw), claimed_tag)
        action = receive_action(floor, left, name, int(row is not None), int(valid))
        if action >= 2:
            self._take_mask(name)
        if action != 3:
            return None
        material = Material.from_raw(raw, self.profile.block, self.profile.tag)
        self._grant(name, material)
        self.db.execute("UPDATE options SET value=? WHERE name='last_accepted'", (name,))
        ack = wire_id(name) + material.ack
        if self.managed and name < 12:
            self.db.execute("INSERT INTO recovery VALUES (?,?,?)", (name, ack, b""))
        return ack

    def _stream_answer(self, name, echo):
        left, = self.db.execute("SELECT max_answers-answers FROM limits WHERE id=1").fetchone()
        if not answer_action(left, 0):
            raise SessionLimit("session limit reached: max_answers")
        self.db.execute("UPDATE limits SET answers=answers+1 WHERE id=1")
        material = self.pending.get(name)
        match = material is not None and hmac.compare_digest(echo, material.ack)
        action = answer_action(left, int(material is not None), int(match))
        if action >= 2:
            self.pending.pop(name)
            if self.managed and name < 12:
                self.db.execute("DELETE FROM recovery WHERE name=?", (name,))
        if action != 3:
            return False
        cur = self.db.execute("UPDATE options SET value=0 WHERE name='outstanding' AND value=?",
                              (name,))
        if cur.rowcount != 1:
            raise SessionClosed("stream attempt changed")
        self._grant(name, material)
        return True

    def receive_round(self, frames):
        if self.role != "bob":
            raise ValueError("only Bob receives rounds")
        self._live()
        if len(frames.routes) != self.profile.routes:
            raise ValueError("one complete frame from each ordered route is required")
        size = self.profile.raw
        if self.profile.veiled:
            if frames.header:
                raise ValueError("this profile has no public round header")
            routes = [parse_frame(route, self.profile.share) for route in frames.routes]
            name = routes[0][0]
            claimed_tag = bytes(self.profile.tag)
            for _, payload in routes:
                claimed_tag = xor_bytes(claimed_tag, payload[size:])
            routes = [(route_name, payload[:size]) for route_name, payload in routes]
        else:
            name, claimed_tag = parse_frame(frames.header, self.profile.tag)
            routes = [parse_frame(route, size) for route in frames.routes]
        children(name)
        if any(route_name != name for route_name, _ in routes):
            raise ValueError("inconsistent round identifiers")
        with self._step():
            if self.stream and self.db.execute(
                    "SELECT value FROM options WHERE name='stream_phase'").fetchone()[0]:
                raise SessionClosed("stream receiver is not active")
            if self.stream:
                return self._stream_receive(name, routes, claimed_tag)
            if self.strict:
                # Strict counting: every complete set given to the receiver is one unit of
                # the model's `r`, whether or not a mask is left to check it with.
                self._spend("checks", "max_checks")
            if self.session_cap is not None:
                last, = self.db.execute(
                    "SELECT value FROM options WHERE name='last_accepted'").fetchone()
                if name <= last:
                    # A late frame still spends a check, but cannot open an older slot.
                    return None
            pad = self._take_mask(name)
            if pad is None:
                # An ordinary refusal: the strict check above stays spent, nothing else
                # changes and no ACK is formed. The receiver keeps serving other names.
                return None
            # One tag check of the model's bound; at the limit the step is refused whole and
            # the mask stays where it was.
            if not self.strict:
                self._spend("checks", "max_checks")
            raw = bytes(size)
            for _, payload in routes:
                raw = xor_bytes(raw, payload)
            if not hmac.compare_digest(self.round_hash.tag(pad, raw), claimed_tag):
                return None
            material = Material.from_raw(raw, self.profile.block, self.profile.tag)
            self._grant(name, material)
            if self.session_cap is not None:
                self.db.execute("UPDATE options SET value=? WHERE name='last_accepted'", (name,))
            return wire_id(name) + material.ack

    def confirm(self, frame):
        if self.role != "alice":
            raise ValueError("only Alice receives confirmations")
        self._live()
        name, echo = parse_frame(frame, self.profile.tag)
        with self._step():
            if self.stream:
                return self._stream_answer(name, echo)
            if self.strict:
                # Strict counting: every confirmation frame given to the sender is one unit
                # of the model's `q`, whether or not anybody waits for it.
                self._spend("answers", "max_answers")
            if name not in self.pending:
                return False
            # One comparison of the model's bound; at the limit nothing is compared.
            if not self.strict:
                self._spend("answers", "max_answers")
            material = self.pending.pop(name)
            match = hmac.compare_digest(echo, material.ack)
            if match:
                self._grant(name, material)
        return match

    def _sends(self, name):
        alice_sends = self.direction == "alice-to-bob" or name % 2 == 0
        return (self.role == "alice") == alice_sends

    # Key supply: agreed keys for another device's cipher. Alice cuts whole data keys into
    # keys of KEY_BYTES and hands them out with identifiers. Bob cuts a data key only when a
    # grant names it: a control block that Alice seals under one more data key, like any
    # block. An identifier that was made up or changed on the way therefore makes Bob cut
    # nothing, and a grant is accepted only by its one-time tag. Identifiers themselves are
    # not authenticated: within a data key that a grant covers, Bob returns whichever of its
    # keys an identifier names. Every key leaves each store once. The keys never travel:
    # identifiers and grants do, and both are public.

    def _supplies(self):
        if self.stream or (self.session_cap is not None and self.depth + 1 < self.session_cap):
            raise SessionClosed("grants disabled in this session")
        if (self.profile.name not in ROLLOVER_CODES or self.control < CONTROL_VERSION
                or self.direction != "alice-to-bob"):
            raise ValueError("key supply is defined for IC-PILOT-3, IC-PILOT-4, IC-PILOT-5 and IC-PILOT-6, "
                             "in sessions of mode alice-to-bob whose stores may reserve "
                             "control blocks")
        self.db.execute("CREATE TABLE IF NOT EXISTS grants (name INTEGER PRIMARY KEY,"
                        " frame BLOB NOT NULL)")

    def _released(self, count):
        """Count keys that leave this store for another cipher, in the step that deletes
        them. After an interruption an operator compares this count with the complete
        answers it holds: a difference is keys that were spent. The count does not say
        whether a reader took any of them."""
        if count:
            row = self.db.execute("SELECT value FROM options WHERE name='released'").fetchone()
            self.db.execute("INSERT OR REPLACE INTO options VALUES ('released', ?)",
                            ((0 if row is None else row[0]) + count,))

    def _cut(self, name):
        chunk = self._take_chunk(name)
        if chunk is None:
            return False
        pad = chunk[:self.profile.block]
        self.db.executemany("INSERT INTO supplied VALUES (?, ?, ?)",
                            [(name, part, pad[part * KEY_BYTES:(part + 1) * KEY_BYTES])
                             for part in range(len(pad) // KEY_BYTES)])
        return True

    def _grant_keys(self, names, carrier):
        """Alice: cut the data keys `names` and seal the grant that names them under the
        data key `carrier`."""
        block = self.profile.block
        text = control_block(block, PURPOSE_GRANT, bytes(
            [ROLLOVER_CODES[self.profile.name], ROLE_CODES[self.role]])
            + self.session + bytes([len(names)])
            + b"".join(name.to_bytes(4, "big") for name in names))
        key = self._take_chunk(carrier)
        cipher = xor_bytes(text, key[:block])
        frame = wire_id(carrier) + cipher + self.data_hash.tag(key[block:], cipher)
        for name in names:
            self._cut(name)
            self.db.execute("INSERT INTO grants VALUES (?, ?)", (name, frame))

    def _issue(self, count):
        per_key = self.profile.block // KEY_BYTES
        cut, = self.db.execute("SELECT count(*) FROM supplied").fetchone()
        while cut < count and not self.closed:
            whole = [name for name, in self.db.execute("SELECT name FROM chunks ORDER BY name")
                     if self._sends(name) and (self.rotation_starts is None or name > 10)]
            batch = min(-(-(count - cut) // per_key), GRANT_NAMES, len(whole) - 1)
            if batch < 1:
                break           # A grant needs a key to cut and one more to carry it.
            self._grant_keys(whole[:batch], whole[batch])
            cut += batch * per_key
        issued, grants = [], []
        for name, part, value in self.db.execute(
                "SELECT name, part, value FROM supplied ORDER BY name, part LIMIT ?",
                (count,)).fetchall():
            self.db.execute("DELETE FROM supplied WHERE name=? AND part=?", (name, part))
            issued.append(("%s-%08x-%02x" % (self.session.hex(), name, part), value))
            row = self.db.execute("SELECT frame FROM grants WHERE name=?", (name,)).fetchone()
            if row is not None and row[0] not in grants:
                grants.append(row[0])
        self.db.execute("DELETE FROM grants WHERE name NOT IN (SELECT name FROM supplied)")
        self._released(len(issued))
        return issued, grants

    def issue_keys(self, count=1):
        """Alice: hand out `count` fresh keys, or fewer if the store has too few whole data
        keys left. Returns the (identifier, key) pairs and the grants that let the other
        side cut the same keys: the grants go to it together with the identifiers. After a
        rollover has closed the session no data key is cut any more; keys that were cut
        before are still handed out."""
        if count < 0:
            raise ValueError("key count must not be negative")
        self._kept()
        with self._step():
            self._supplies()
            if self.role != "alice":
                return [], []           # In this mode Bob sends under no key.
            return self._issue(count)

    def _read_grant(self, frame):
        """Bob: check a grant by its tag and cut the data keys it names. The key that carried
        the frame is spent by the check, whatever its result."""
        block = self.profile.block
        carrier, payload = frame
        chunk = None if self._sends(carrier) else self._take_chunk(carrier)
        if chunk is None:
            return              # Not for this side, unknown, or taken already.
        cipher, claimed = payload[:block], payload[block:]
        if not hmac.compare_digest(self.data_hash.tag(chunk[block:], cipher), claimed):
            return
        text = xor_bytes(cipher, chunk[:block])
        head = len(CONTROL_PREFIX)
        fields = text[head + 2:]
        count = fields[10]
        names = [int.from_bytes(fields[11 + 4 * index:15 + 4 * index], "big")
                 for index in range(min(count, GRANT_NAMES))]
        if (text[:head] != CONTROL_PREFIX or text[head] != CONTROL_VERSION
                or text[head + 1] != PURPOSE_GRANT
                or fields[0] != ROLLOVER_CODES[self.profile.name]
                or fields[1] != ROLE_CODES["alice"] or fields[2:10] != self.session
                or not 1 <= count <= GRANT_NAMES or any(fields[11 + 4 * count:])
                or names != sorted(set(names)) or any(self._sends(name) for name in names)):
            return
        return names

    def _accept(self, frame):
        for name in self._read_grant(frame) or ():
            self._cut(name)     # A key that is not here whole is skipped.

    def _fetch(self, identifiers):
        found = []
        for identifier in identifiers:
            value = None
            # Exactly the form the other side prints: 16, 8 and 2 lowercase hex digits.
            fields = KEY_ID.fullmatch(identifier) if isinstance(identifier, str) else None
            if fields is not None and fields.group(1) == self.session.hex():
                name, part = int(fields.group(2), 16), int(fields.group(3), 16)
                if not self._sends(name):
                    row = self.db.execute("SELECT value FROM supplied WHERE name=? AND"
                                          " part=?", (name, part)).fetchone()
                    if row is not None:
                        self.db.execute("DELETE FROM supplied WHERE name=? AND part=?",
                                        (name, part))
                        value = row[0]
            found.append(value)
        self._released(sum(value is not None for value in found))
        return found

    def keys_by_id(self, identifiers, grants=()):
        """Bob: the keys the other side handed out under these identifiers. `grants` are the
        grants that came with them; a grant is checked once and need not be given again.
        None for an identifier that no accepted grant covers, that is unknown here, belongs
        to another session or was fetched already. After a rollover has closed the session
        no grant is checked any more: a closed session checks no frame. Keys that were cut
        before are still returned."""
        frames = [parse_frame(bytes(frame), self.profile.block + self.profile.tag)
                  for frame in grants]
        self._kept()
        with self._step():
            self._supplies()
            if not self.closed:
                for frame in frames:
                    self._accept(frame)
            return self._fetch(identifiers)

    # Session rollover (SPEC.md, section 13.1). The preloaded secret of the next session is
    # made of whole unused data keys of this one. Alice, the issuer, seals a ticket, a control
    # block that names them, under one more such key; Bob, the taker, accepts it only if its
    # one-time tag is right and its fields name this transition. Bob answers with a receipt:
    # Toeplitz tags over the fields of the transition and the whole new secret. The pads of
    # the named keys are cut into three pieces that share no byte: the secret, the key of
    # these tags and their one-time masks; no interface hands any of them out. Alice's new
    # store opens only with that receipt. Her old session stays closed: if the ticket did
    # not reach Bob, she seals it again under her next whole key, for the same keys and the
    # same new store. Each side records where its new store will be, writes it under a
    # staging name, and only then commits the spending; a staging file of a step that did
    # not commit is deleted when the old store is opened again. The old store keeps a record
    # from which the same transition is finished after a restart. No path makes a spent key
    # usable again.

    def session_limits(self):
        with self._step():
            return self.db.execute(
                "SELECT max_checks, max_answers FROM limits WHERE id=1").fetchone()

    def _tables(self):
        return {name for name, in self.db.execute(
            "SELECT name FROM sqlite_master WHERE type='table'")}

    def _seed_keys(self, issuer):
        if self.profile.name not in ROLLOVER_CODES:
            raise ValueError("rollover is defined for IC-PILOT-3, IC-PILOT-4, IC-PILOT-5 and IC-PILOT-6")
        if self.control < CONTROL_VERSION:
            raise ValueError("this store was provisioned by an earlier version, whose partner "
                             "may not reserve control blocks; provision a new pair")
        if self.direction != "alice-to-bob":
            raise ValueError("rollover is defined for sessions of mode alice-to-bob, in which "
                             "Alice sends under every data key, as in the model")
        if (self.role == "alice") != issuer:
            raise ValueError("in this version Alice hands the keys out and Bob takes them")
        return -(-self.profile.seed // self.profile.block)

    def _record(self):
        if "transition" not in self._tables():
            return None
        row = self.db.execute("SELECT role, new_session, identifiers, document, digest,"
                              " new_store, new_anchor FROM transition WHERE id=1").fetchone()
        if row is None:
            return None
        return {"role": row[0], "new_session": row[1], "identifiers": row[2].split(),
                "document": row[3], "digest": row[4], "new_store": row[5],
                "new_anchor": row[6]}

    def _sweep(self):
        """Delete what a rollover step that did not commit wrote under staging names. The
        files go first and the record of where they are goes last, so a sweep that was
        itself interrupted is done again at the next open."""
        with self._step():
            if "intent" not in self._tables():
                return
            row = self.db.execute("SELECT new_store, new_anchor FROM intent WHERE id=1"
                                  ).fetchone()
            committed = self._record() is not None
        if row is None:
            return
        if not committed:
            for path in row:
                if path is not None and staged(path).exists():
                    staged(path).unlink()
        with self._step():
            self.db.execute("DELETE FROM intent")

    def _paths(self, new_store, new_anchor):
        """Refuse, before anything is spent, a new store that would lose the anchor policy or
        meet an existing file; record where the new files will be written."""
        if self.anchor is not None and new_anchor is None:
            raise ValueError("this store opens only with an anchor; the new store needs one "
                             "too (--new-anchor)")
        new_store = Path(os.path.abspath(str(new_store)))
        new_anchor = None if new_anchor is None else Path(os.path.abspath(str(new_anchor)))
        if self.anchor is not None and new_anchor == Path(os.path.abspath(str(self.anchor))):
            raise ValueError("the new store needs an anchor of its own")
        if new_anchor is not None and len({
                new_store, new_anchor, staged(new_store), staged(new_anchor)}) != 4:
            raise ValueError("new store, anchor and staging paths must be distinct")
        for path in (new_store, new_anchor):
            if path is not None and (path.exists() or staged(path).exists()):
                raise FileExistsError("the new store or its anchor already exists: %s" % path)
        with self._step():
            self.db.execute("CREATE TABLE IF NOT EXISTS intent (id INTEGER PRIMARY KEY"
                            " CHECK(id=1), new_store TEXT NOT NULL, new_anchor TEXT)")
            self.db.execute("INSERT OR REPLACE INTO intent VALUES (1, ?, ?)",
                            (str(new_store), None if new_anchor is None else str(new_anchor)))
        return new_store, new_anchor

    def _new_store(self, new_store, new_anchor, seed, label, opening=None):
        """Write the new store and its anchor under staging names."""
        limits = self.db.execute(
            "SELECT max_checks, max_answers FROM limits WHERE id=1").fetchone()
        provision(staged(new_store), self.role, seed, self.direction, self.profile, label,
                  limits[0], limits[1], None if new_anchor is None else staged(new_anchor),
                  self.strict, self.status, opening=opening, depth=self.depth + 1,
                  whole_batches=self._batch_only, rotation_starts=self.rotation_starts,
                  session_cap=self.session_cap, stream=self.stream, managed=self.managed)

    def _remember(self, role, label, identifiers, document, digest, new_store, new_anchor):
        self.db.execute("CREATE TABLE IF NOT EXISTS transition (id INTEGER PRIMARY KEY"
                        " CHECK(id=1), role TEXT NOT NULL, new_session BLOB NOT NULL,"
                        " identifiers TEXT NOT NULL, document BLOB NOT NULL,"
                        " digest BLOB NOT NULL, new_store TEXT NOT NULL, new_anchor TEXT)")
        if self.managed:
            self.db.execute("DELETE FROM recovery")
        self.db.execute("INSERT INTO transition VALUES (1, ?, ?, ?, ?, ?, ?, ?)",
                        (role, label, " ".join(identifiers), document, digest,
                         str(new_store), None if new_anchor is None else str(new_anchor)))
        self.db.execute("DELETE FROM intent")
        self.db.execute("INSERT OR REPLACE INTO options VALUES ('closed', 1)")

    def _finish(self, record):
        """Give the new store and its anchor their final names; report where it stands."""
        store = Path(record["new_store"])
        anchor = None if record["new_anchor"] is None else Path(record["new_anchor"])
        for path in (anchor, store):
            if path is not None and staged(path).exists():
                if path.exists():
                    if not staged(path).samefile(path):
                        raise FileExistsError("conflicting target for a staged transition")
                    staged(path).unlink()
                else:
                    move_once(staged(path), path)
        if not store.exists() or (anchor is not None and not anchor.exists()):
            return "needs_new_provisioning"
        seen = peek(store)
        if (seen["session"] != record["new_session"].hex() or seen["role"] != self.role
                or seen["profile"] != self.profile.name):
            raise RuntimeError("the file at the recorded place is another store: %s" % store)
        if seen["session_state"] == "abandoned":
            return "needs_new_provisioning"
        return "handed_out" if record["role"] == "issuer" else "taken"

    def _result(self, record, state):
        return {"state": state, "role": record["role"],
                "identifiers": record["identifiers"], "new_session": record["new_session"],
                "document": record["document"], "digest": record["digest"],
                "new_store": record["new_store"], "new_anchor": record["new_anchor"],
                "depth": self.depth + 1}

    def _successor(self, identifiers):
        if self.stream:
            if self.depth + 1 >= self.session_cap:
                raise SessionLimit("terminal stream session")
            return (int.from_bytes(self.session, "big") + 1).to_bytes(8, "big")
        return next_label(identifiers)

    def _ticket(self, label, names, carrier, key, issuer=None):
        """The ticket frame: a control block that names the transition, sealed under the data
        key `carrier` like any block."""
        block = self.profile.block
        text = control_block(block, PURPOSE_TICKET, bytes(
            [ROLLOVER_CODES[self.profile.name], ROLE_CODES[issuer or self.role]])
            + self.session + label + bytes([len(names)])
            + b"".join(name.to_bytes(4, "big") for name in names))
        cipher = xor_bytes(text, key[:block])
        return wire_id(carrier) + cipher + self.data_hash.tag(key[block:], cipher)

    def _whole(self):
        return [(name, value) for name, value in self.db.execute(
            "SELECT name, value FROM chunks ORDER BY name") if self._sends(name)]

    def hand_over(self, new_store=None, new_anchor=None, again=False):
        """Alice, the issuer: start the next session from her smallest whole unused data keys.

        The pads of `c` keys, in the order of their names, are cut into the secret, the key
        of the receipt and its masks (`receipt_cut`); the last two are kept, in the new
        store, for the receipt check. One more key carries the ticket.
        The new store is written, locked, before this store commits the spending; the
        spending, the ticket and the closing of this session are one step. Run again after a
        restart, it finishes the same transition and returns the same ticket. Returns None
        when the store has too few whole keys, and then nothing is spent.

        With `again` the ticket of the transition already made is sealed once more, under the
        next whole key of this closed session: for a ticket that did not reach the other
        side, or whose key the other side spent on another frame. The named keys, the new
        store and the receipt stay the same. Returns None when no whole key is left; when
        the new store is lost or given up, nothing is sealed and the result says that the
        pair needs new provisioning."""
        with self._step():
            record = self._record()
        if self.session_cap is not None and (again or self.depth + 1 >= self.session_cap):
            raise SessionLimit("bounded session cannot issue this ticket")
        if self.stream:
            with self._step():
                if self.db.execute("SELECT value FROM options WHERE name='outstanding'").fetchone()[0]:
                    raise SessionClosed("unresolved stream position")
        if record is not None:
            if record["role"] != "issuer":
                raise SessionClosed("this session was closed by taking a ticket")
            self._same_place(record, new_store, new_anchor)
            state = self._finish(record)
            if again:
                return self._again(record, state)
            return self._result(record, state)
        if again:
            raise ValueError("this store has made no rollover: there is no ticket to seal "
                             "again")
        if new_store is None:
            raise ValueError("the store of the next session is not named")
        self._live()
        count = self._seed_keys(issuer=True)
        with self._step():
            rows = self._whole()
        if len(rows) < count + 1:
            return None
        new_store, new_anchor = self._paths(new_store, new_anchor)
        try:
            with self._step():
                rows = self._whole()
                if len(rows) < count + 1:
                    self.db.execute("DELETE FROM intent")
                    return None
                names = [name for name, _ in rows[:count]]
                if self.rotation_starts is not None and names != [8, 9, 10]:
                    raise ValueError("reserved rotation prefix unavailable")
                seed, key, masks = receipt_cut(self.profile, b"".join(
                    value[:self.profile.block] for _, value in rows[:count]))
                carrier, carrier_key = rows[count]
                if self.session_cap is not None and carrier != 11:
                    raise ValueError("missing designated carrier")
                identifiers = ["%s-%08x" % (self.session.hex(), name) for name in names]
                label = self._successor(identifiers)
                ticket = self._ticket(label, names, carrier, carrier_key)
                self._new_store(new_store, new_anchor, seed, label,
                                opening=(key, masks, self.session))
                for name, _ in rows[:count + 1]:
                    self._take_chunk(name, purpose="ticket")
                self._remember("issuer", label, identifiers, ticket,
                               hashlib.sha256(ticket).digest(), new_store, new_anchor)
        except BaseException:
            self._sweep()
            raise
        self.closed = True
        with self._step():
            record = self._record()
        return self._result(record, self._finish(record))

    @staticmethod
    def _same_place(record, new_store, new_anchor):
        """A session has one transition, and its new store has one place."""
        for given, kept in ((new_store, record["new_store"]),
                            (new_anchor, record["new_anchor"])):
            if given is not None and os.path.abspath(str(given)) != kept:
                raise ValueError("this store has already rolled over, to %s; run the step "
                                 "again with that place" % record["new_store"])

    def _again(self, record, state):
        if self.abandoned:
            raise SessionClosed("this session was abandoned: provision a new one")
        if state == "needs_new_provisioning":
            return self._result(record, state)      # The new store is lost or given up.
        if peek(record["new_store"])["session_state"] != "waits_for_receipt":
            raise SessionClosed("the new store does not wait for a receipt of this kit: no "
                                "ticket is sealed again")
        with self._step():
            rows = self._whole()
            if not rows:
                return None
            carrier, key = rows[0]
            names = [int(identifier[-8:], 16) for identifier in record["identifiers"]]
            ticket = self._ticket(record["new_session"], names, carrier, key)
            self._take_chunk(carrier)
            self.db.execute("UPDATE transition SET document=?, digest=? WHERE id=1",
                            (ticket, hashlib.sha256(ticket).digest()))
            record = self._record()
        return self._result(record, state)

    def take_over(self, ticket, new_store, new_anchor=None):
        """Bob, the taker: check the ticket and build the same secret from the keys it names.

        In one step: the key that carries the ticket is deleted and the tag checked; the
        ticket is accepted only if the tag is right and it is a control block of this version
        that names the issuer's role, this session, the profile, the new label of its keys
        and `c` strictly ascending keys this side receives under, all of them here. If not,
        only the carrying key is spent and this session stays open; the result is
        `ticket_refused`, and it is `final` when a named key is missing, so that no ticket
        sealed again for the same keys can pass. Otherwise the new store is written under a
        staging name, the
        named keys are deleted, the transition is recorded with the receipt and this session
        is closed, in that step. A session has one transition: run again after it was taken,
        with the same ticket or with one sealed again for it, the step finishes that
        transition and returns its receipt, and the ticket given is not looked at."""
        ticket = bytes(ticket)      # The frame checked below is the frame that is recorded.
        with self._step():
            record = self._record()
        if self.session_cap is not None and self.depth + 1 >= self.session_cap:
            raise SessionLimit("terminal session cannot take a ticket")
        if self.stream:
            with self._step():
                if self.db.execute(
                        "SELECT value FROM options WHERE name='stream_phase'").fetchone()[0] != 1:
                    raise SessionClosed("receiver must be frozen")
        if record is not None:
            if record["role"] != "taker":
                raise SessionClosed("this session was closed by handing its keys out")
            self._same_place(record, new_store, new_anchor)
            return self._result(record, self._finish(record))
        self._live()
        count = self._seed_keys(issuer=False)
        block = self.profile.block
        carrier, payload = parse_frame(ticket, block + self.profile.tag)
        if self._sends(carrier):
            raise ValueError("this side sends under the key of that ticket: it is not for it")
        new_store, new_anchor = self._paths(new_store, new_anchor)
        other = "bob" if self.role == "alice" else "alice"
        def refused(reason, final=False):
            # Only the carrying key is spent; nothing was written under a staging name.
            # `final`: no ticket sealed again for the same keys can pass either.
            self.db.execute("DELETE FROM intent")
            return {"state": "ticket_refused", "role": "taker", "reason": reason,
                    "final": final}

        try:
            with self._step():
                if self.session_cap is not None and carrier != 11:
                    return refused("wrong carrier for this transition")
                if self.rotation_starts is not None and carrier <= 10:
                    return refused("reserved rotation prefix")
                chunk = self._take_chunk(carrier, purpose="ticket")
                if chunk is None:
                    return refused("the key of the ticket is not here: unknown, or spent by "
                                   "an earlier check")
                if self.stream:
                    expected = self._ticket(self._successor([]), [8, 9, 10], 11, chunk,
                                            issuer="alice")
                    if not hmac.compare_digest(expected, ticket):
                        return refused("noncanonical stream ticket", True)
                cipher, claimed = payload[:block], payload[block:]
                if not self.stream and not hmac.compare_digest(
                        self.data_hash.tag(chunk[block:], cipher), claimed):
                    return refused("the tag of the ticket is wrong")
                text = xor_bytes(cipher, chunk[:block])
                head = len(CONTROL_PREFIX)
                fields = text[head + 2:]
                names = [int.from_bytes(fields[19 + 4 * index:23 + 4 * index], "big")
                         for index in range(count)]
                identifiers = ["%s-%08x" % (self.session.hex(), name) for name in names]
                label = self._successor(identifiers)
                if (text[:head] != CONTROL_PREFIX or text[head] != CONTROL_VERSION
                        or text[head + 1] != PURPOSE_TICKET
                        or fields[0] != ROLLOVER_CODES[self.profile.name]
                        or fields[1] != ROLE_CODES[other] or fields[2:10] != self.session
                        or fields[10:18] != label or fields[18] != count
                        or any(fields[19 + 4 * count:])
                        or names != sorted(set(names)) or any(self._sends(n) for n in names)):
                    return refused("the block is not a ticket of this session and version")
                if self.rotation_starts is not None and names != [8, 9, 10]:
                    return refused("unexpected rotation prefix")
                chunks = [self.db.execute("SELECT value FROM chunks WHERE name=?",
                                          (name,)).fetchone() for name in names]
                if any(row is None for row in chunks):
                    return refused("a key the ticket names is not here whole and unused",
                                   final=True)
                seed, key, masks = receipt_cut(self.profile, b"".join(
                    row[0][:block] for row in chunks))
                receipt = receipt_tags(self.profile, key, masks, receipt_parts(
                    self.profile, other, self.session, label, seed))
                self._new_store(new_store, new_anchor, seed, label)
                for name in names:
                    self._take_chunk(name, purpose="ticket")
                self._remember("taker", label, identifiers, receipt,
                               hashlib.sha256(ticket).digest(), new_store, new_anchor)
        except BaseException:
            self._sweep()
            raise
        self.closed = True
        with self._step():
            record = self._record()
        return self._result(record, self._finish(record))

    def _held_secret(self):
        """The secret this store holds, in the order it was provisioned: data-hash key,
        round-hash key, the eight root masks."""
        data_key, round_key = self.db.execute(
            "SELECT data_key, round_key FROM config WHERE id=1").fetchone()
        masks = [value for value, in self.db.execute(
            "SELECT value FROM masks WHERE name BETWEEN 8 AND 15 ORDER BY name")]
        return data_key + round_key + b"".join(masks) if len(masks) == 8 else None

    def open_with_receipt(self, tag, old_session):
        """Alice's new store: open it with Bob's receipt.

        The store builds the receipt parts from what it holds — the fields of the transition
        and its whole secret — and compares the tags under the key and the masks it kept. A
        wrong receipt uses up one of `RECEIPT_ATTEMPTS` checks; when none is left the store
        is abandoned. A receipt that names another old session or has the wrong length is
        refused without a check. Returns the state."""
        tag, old_session = bytes(tag), bytes(old_session)
        if self.abandoned:
            return {"state": "needs_new_provisioning",
                    "reason": "this session was abandoned"}
        if self.closed:
            raise SessionClosed("this session was closed by a rollover")
        with self._step():
            tables = self._tables()
            columns = ({column for _, column, *_ in self.db.execute("PRAGMA table_info(opening)")}
                       if "opening" in tables else set())
            if "opening" in tables and ("key" not in columns or "digest" in columns):
                raise ValueError("this store waits for a receipt of an earlier kit, which cut "
                                 "it differently; finish that rollover with the kit that "
                                 "began it, or give this store up and provision a new pair")
            row = (self.db.execute("SELECT key, masks, old_session, attempts_left"
                                   " FROM opening WHERE id=1").fetchone()
                   if "opening" in tables else None)
            if row is None:
                if self.locked:
                    raise ValueError("this store was made by an earlier version and has no "
                                     "receipt check; provision a new pair")
                return {"state": "opened", "attempts_left": None}
            key, masks, old, left = row
            if old_session != old:
                raise ValueError("the receipt names another transition")
            if len(tag) != len(masks):
                raise ValueError("a receipt of this profile has %d bytes" % len(masks))
            secret = self._held_secret()
            expected = (None if secret is None else receipt_tags(
                self.profile, key, masks,
                receipt_parts(self.profile, self.role, old, self.session, secret)))
            if expected is not None and hmac.compare_digest(expected, tag):
                self.db.execute("DELETE FROM opening")
                self.db.execute("INSERT OR REPLACE INTO options VALUES ('locked', 0)")
                state, left = "opened", None
            else:
                left -= 1
                self.db.execute("UPDATE opening SET attempts_left=? WHERE id=1", (left,))
                state = "waiting_for_receipt"
                if left <= 0:
                    self.db.execute("DELETE FROM opening")
                    self.db.executemany("INSERT OR REPLACE INTO options VALUES (?, 1)",
                                        [("abandoned",), ("closed",)])
                    state = "needs_new_provisioning"
        if state == "opened":
            self.locked = False
        elif state == "needs_new_provisioning":
            self.abandoned = self.closed = True
        return {"state": state, "attempts_left": left}

    def abandon(self):
        """Give up this store for good: no further protocol step, the receipt key and masks
        are deleted (an ordinary delete; the file stays secret material at rest), and staging
        files of a rollover that did not commit are deleted. A new session is then provisioned
        independently."""
        self._sweep()
        with self._step():
            if "opening" in self._tables():
                self.db.execute("DELETE FROM opening")
            self.db.executemany("INSERT OR REPLACE INTO options VALUES (?, 1)",
                                [("abandoned",), ("closed",)])
        self.abandoned = self.closed = True

    def next_parent(self):
        with self._step():
            return self.db.execute("SELECT min(name) FROM masks WHERE name < ?",
                                   (PARENT_LIMIT,)).fetchone()[0]

    def send_data(self, name, message):
        message = bytes(message)    # The block checked below is the block that is sealed.
        prefix = wire_id(name)
        block = self.profile.block
        if len(message) != block or not self._sends(name):
            raise ValueError("wrong sender or message width")
        if message.startswith(CONTROL_PREFIX):
            raise ValueError("blocks that begin with %r are reserved for control"
                             % CONTROL_PREFIX)
        self._live()
        with self._step():
            chunk = self._take_chunk(name)
            if chunk is None:
                return None
            cipher = xor_bytes(message, chunk[:block])
            return prefix + cipher + self.data_hash.tag(chunk[block:], cipher)

    def receive_data(self, frame):
        block = self.profile.block
        name, payload = parse_frame(frame, block + self.profile.tag)
        if self._sends(name):
            raise ValueError("wrong recipient")
        self._live()
        with self._step():
            chunk = self._take_chunk(name)
            if chunk is None:
                return None
            cipher, claimed_tag = payload[:block], payload[block:]
            if hmac.compare_digest(self.data_hash.tag(chunk[block:], cipher), claimed_tag):
                text = xor_bytes(cipher, chunk[:block])
                # A control block is not application data; the key is spent all the same.
                return None if text.startswith(CONTROL_PREFIX) else text
            return None


    # Record stream (Records.lean): ordered blocks with an end-of-record flag.

    @property
    def capacity(self):
        return self.profile.block - BLOCK_HEADER

    def ready_chunk(self):
        """Smallest name of a data key this endpoint may still send under, or None."""
        with self._step():
            for name, in self.db.execute("SELECT name FROM chunks ORDER BY name"):
                if self._sends(name):
                    return name
        return None

    def progress(self):
        """Blocks sealed so far, blocks of the unfinished record among them, its digest."""
        with self._step():
            count, = self.db.execute("SELECT count(*) FROM outbox").fetchone()
            closed, = self.db.execute("SELECT max(seq) FROM outbox WHERE last=1").fetchone()
            digest, = self.db.execute("SELECT digest FROM config WHERE id=1").fetchone()
        return count, count - (0 if closed is None else closed + 1), digest

    def records_closed(self):
        """Records whose last block this sender has sealed."""
        with self._step():
            count, = self.db.execute("SELECT count(*) FROM outbox WHERE last=1").fetchone()
        return count

    def outbox(self):
        with self._step():
            return [frame for frame, in self.db.execute("SELECT frame FROM outbox ORDER BY seq")]

    def send_block(self, name, last, body, digest=None):
        """Seal the next block of the stream under data key `name`; keep its wire frame."""
        prefix = wire_id(name)
        block = self.profile.block
        if not self._sends(name):
            raise ValueError("wrong sender")
        self._live()
        with self._step():
            seq, = self.db.execute("SELECT count(*) FROM outbox").fetchone()
            text = encode_block(block, seq, last, body)
            chunk = self._take_chunk(name)
            if chunk is None:
                return None
            cipher = xor_bytes(text, chunk[:block])
            frame = prefix + cipher + self.data_hash.tag(chunk[block:], cipher)
            self.db.execute("INSERT INTO outbox VALUES (?, ?, ?)", (seq, int(last), frame))
            self.db.execute("UPDATE config SET digest=? WHERE id=1", (None if last else digest,))
            return seq, frame

    def receive_block(self, frame):
        """Verify one data frame and keep its block. The data key is spent in the same step."""
        block = self.profile.block
        name, payload = parse_frame(frame, block + self.profile.tag)
        if self._sends(name):
            raise ValueError("wrong recipient")
        self._live()
        with self._step():
            chunk = self._take_chunk(name)
            if chunk is None:
                return "no-key"
            cipher, claimed_tag = payload[:block], payload[block:]
            if not hmac.compare_digest(self.data_hash.tag(chunk[block:], cipher), claimed_tag):
                return "rejected"
            parsed = decode_block(block, xor_bytes(cipher, chunk[:block]))
            if parsed is None:
                return "malformed"
            seq, last, body = parsed
            consumed, = self.db.execute("SELECT consumed FROM config WHERE id=1").fetchone()
            if seq < consumed:
                return "duplicate"
            cursor = self.db.execute("INSERT OR IGNORE INTO inbox VALUES (?, ?, ?)",
                                     (seq, int(last), body))
            return "stored" if cursor.rowcount else "duplicate"

    def published(self):
        with self._step():
            return self.db.execute("SELECT published FROM config WHERE id=1").fetchone()[0]

    def publish(self, directory):
        """Write every complete record that is next in order to a new file; return the paths.

        A record is complete when all blocks from the first unpublished one up to an
        end-of-record flag are present. The file appears under its final name only after it
        is written in full; the store forgets the blocks after that.
        """
        directory = Path(directory)
        paths = []
        while True:
            with self._step():
                consumed, number = self.db.execute(
                    "SELECT consumed, published FROM config WHERE id=1").fetchone()
                parts, index, complete = [], consumed, False
                for seq, last, body in self.db.execute(
                        "SELECT seq, last, body FROM inbox WHERE seq >= ? ORDER BY seq",
                        (consumed,)):
                    if seq != index:
                        break
                    parts.append(body)
                    index += 1
                    if last:
                        complete = True
                        break
            if not complete:
                return paths
            content = b"".join(parts)
            target = directory / ("record-%06d.bin" % number)
            if target.exists():
                if target.read_bytes() != content:
                    raise RuntimeError("a different file already exists at " + str(target))
            else:
                with tempfile.NamedTemporaryFile(dir=str(directory), delete=False) as writer:
                    staging = Path(writer.name)
                    writer.write(content)
                    writer.flush()
                    os.fsync(writer.fileno())
                try:
                    move_once(staging, target)
                except BaseException:
                    staging.unlink(missing_ok=True)
                    raise
            with self._step():
                self.db.execute("UPDATE config SET consumed=?, published=? WHERE id=1",
                                (index, number + 1))
                self.db.execute("DELETE FROM inbox WHERE seq < ?", (index,))
            paths.append(target)


def pack_text(text, block=32):
    data = text.encode("utf-8")
    prefix = 1 if block <= 256 else 2
    if len(data) > block - prefix:
        raise ValueError("demo text must fit in %d UTF-8 bytes" % (block - prefix))
    return len(data).to_bytes(prefix, "big") + data.ljust(block - prefix, b"\x00")


def unpack_text(block):
    prefix = 1 if len(block) <= 256 else 2
    size = int.from_bytes(block[:prefix], "big")
    return block[prefix:prefix + size].decode("utf-8")


def demo(message, profile=PILOT_1):
    block = pack_text(message, profile.block)
    seed = secrets.token_bytes(profile.seed)
    with tempfile.TemporaryDirectory() as folder:
        paths = [Path(folder) / (role + ".sqlite") for role in ("alice", "bob")]
        for path, role in zip(paths, ("alice", "bob")):
            provision(path, role, seed, profile=profile)
        alice, bob = (Endpoint(path) for path in paths)
        try:
            first = alice.start(8)
            delayed = bob.receive_round(first)
            forgotten = bob.receive_round(alice.start(9))
            bob.close()
            bob = Endpoint(paths[1])
            if delayed is None or not alice.confirm(delayed):
                raise RuntimeError("delayed confirmation failed")
            alice.close()
            alice = Endpoint(paths[0])
            if forgotten is None or alice.confirm(forgotten) or alice.confirm(delayed):
                raise RuntimeError("a closed confirmation issued a key")
            child = alice.start(17)
            answer = bob.receive_round(child)
            if answer is None or not alice.confirm(answer):
                raise RuntimeError("child round failed")
            outgoing = alice.send_data(8, block)
            received = bob.receive_data(outgoing)
            if received != block or bob.receive_data(outgoing) is not None:
                raise RuntimeError("first delivery or duplicate handling failed")
            returning = bob.send_data(17, received)
            recovered = alice.receive_data(returning)
            if recovered != block or alice.receive_data(returning) is not None:
                raise RuntimeError("return delivery or duplicate handling failed")
            one_round = len(first.header) + sum(map(len, first.routes)) + len(delayed)
            return {"profile": profile.name, "message": unpack_text(recovered),
                    "sent_id": wire_id(8).hex(), "reply_id": wire_id(17).hex(),
                    "endpoints_reopened": 2, "messages_delivered": 2, "data_duplicates_ignored": 2,
                    "closed_acks_ignored": 2, "bytes_per_confirmed_round": one_round,
                    "bytes_per_data_frame": len(outgoing), "preprovisioned_secret_bytes": len(seed)}
        finally:
            alice.close()
            bob.close()


def transfer_file(source, destination, profile=PILOT_1):
    """Deliver blocks locally and publish a complete verified copy under a new name."""
    destination = Path(destination)
    if destination.exists():
        raise FileExistsError("output path already exists: " + str(destination))
    count = rounds = wire_bytes = 0
    size = profile.block
    sent_digest, received_digest = hashlib.sha256(), hashlib.sha256()
    with Path(source).open("rb") as reader, tempfile.TemporaryDirectory() as folder:
        seed = secrets.token_bytes(profile.seed)
        a_path, b_path = Path(folder) / "a.sqlite", Path(folder) / "b.sqlite"
        provision(a_path, "alice", seed, "alice-to-bob", profile)
        provision(b_path, "bob", seed, "alice-to-bob", profile)
        a, b = Endpoint(a_path), Endpoint(b_path)
        staging = None
        try:
            with tempfile.NamedTemporaryFile(dir=str(destination.parent), delete=False) as writer:
                staging = Path(writer.name)
                for block in iter(lambda: reader.read(size), b""):
                    parent = a.next_parent()
                    if parent is None:
                        raise RuntimeError("no usable parent remains in this session")
                    frames = a.start(parent)
                    ack = b.receive_round(frames)
                    if ack is None or not a.confirm(ack):
                        raise RuntimeError("file round was not confirmed")
                    packet = a.send_data(parent, block.ljust(size, b"\x00"))
                    plain = b.receive_data(packet)
                    if plain != block.ljust(size, b"\x00"):
                        raise RuntimeError("file block did not verify")
                    delivered = plain[:len(block)]
                    writer.write(delivered)
                    sent_digest.update(block)
                    received_digest.update(delivered)
                    count += len(delivered)
                    rounds += 1
                    wire_bytes += (sum(map(len, frames.routes)) + len(frames.header) + len(ack)
                                   + len(packet))
                writer.flush()
                os.fsync(writer.fileno())
            if sent_digest.digest() != received_digest.digest():
                raise RuntimeError("file digests differ")
            # Atomic no-clobber publication in the destination directory.
            move_once(staging, destination)
            staging = None
        finally:
            a.close()
            b.close()
            if staging is not None:
                staging.unlink()
    return {"profile": profile.name, "file_bytes": count, "rounds": rounds,
            "wire_bytes": wire_bytes, "preprovisioned_secret_bytes": profile.seed,
            "source_sha256": sent_digest.hexdigest(), "received_sha256": received_digest.hexdigest()}


def main():
    parser = argparse.ArgumentParser(description="Single-host IC OEM evaluation")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--message", default="OEM acceptance")
    choice.add_argument("--file", type=Path, help="send a file through local Alice and Bob")
    parser.add_argument("--output", type=Path, help="new path for the fully verified file")
    parser.add_argument("--profile", choices=sorted(PROFILES), default=PILOT_3.name,
                        help="wire profile (default: %(default)s)")
    args = parser.parse_args()
    if bool(args.file) != bool(args.output):
        parser.error("--file and --output must be specified together")
    profile = PROFILES[args.profile]
    try:
        report = (transfer_file(args.file, args.output, profile) if args.file
                  else demo(args.message, profile))
        print(json.dumps(report, ensure_ascii=True, indent=2))
    except (OSError, ValueError, RuntimeError, sqlite3.Error) as exc:
        parser.exit(1, str(exc) + "\n")


if __name__ == "__main__":
    main()
