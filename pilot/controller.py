"""Single-owner, local two-device evaluation controller. See CONTROLLER.md.

The caller is a trusted service. Bind the principal from authenticated context.
Never expose the Core handles, paths, admin methods or request constructor as RPCs.
"""
from dataclasses import dataclass
from functools import wraps

import site_ledger
from stream_rules import batch_ok
import hmac
from pathlib import Path
import secrets
import sqlite3

from core import Core, LocalBatch, LocalRequest, NotReady, StreamPosition, WIDTH, create
from oem_pilot import GRANT_NAMES, KEY_BYTES, PILOT_6, PARENT_LIMIT, transaction


@dataclass(frozen=True)
class Request:
    pair: str
    client: str
    purpose: str
    epoch: int
    serial: int


def _files(root, depth, role):
    base = root / ("%s-%d" % (role, depth))
    return base.with_suffix(".sqlite"), base.with_suffix(".anchor")


def _identities(a, b, label, depth):
    for device, role in ((a, "alice"), (b, "bob")):
        ep = device._ep
        if (not ep.managed or ep.role != role or ep.session != label or ep.depth != depth
                or not ep.anchor_id):
            raise PermissionError("wrong store")
    return a._ep.anchor_id, b._ep.anchor_id


def _marks(a, b):
    return a._ep.mark, b._ep.mark


def _guard(operation):
    """For current-epoch commands, publish both marks before returning any result."""
    @wraps(operation)
    def guarded(self, req, *args, **kwargs):
        result = operation(self, req, *args, **kwargs)
        self._publish(req.serial)
        return result
    return guarded


def provision_pair(root, client, purpose, label, *, limit, starts, sessions, registry=None):
    """Admin only. New dedicated directory, preallocated non-overlapping label range."""
    if any(type(s) is not str or not s.strip() for s in (client, purpose)):
        raise ValueError("expected client and purpose")
    root = Path(root).resolve()
    root.mkdir(mode=0o700)
    pair = secrets.token_hex(16)
    if registry is not None:
        pair = "site-" + pair
        registry = site_ledger.location(root, registry)
        site_ledger.reserve(registry, pair, label, sessions)
    secret = secrets.token_bytes(PILOT_6.seed)
    for role in ("alice", "bob"):
        create(*_files(root, 0, role), role, secret, label, limit=limit,
               rotation_starts=starts, session_cap=sessions, stream=True, managed=True)
    with Core(*_files(root, 0, "alice")) as a, Core(*_files(root, 0, "bob")) as b:
        pins = _identities(a, b, label, 0)
        marks = _marks(a, b)
    db = sqlite3.connect(root / "policy.sqlite", isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        db.execute("PRAGMA secure_delete=ON")
        with transaction(db):
            db.execute("CREATE TABLE binding (id INTEGER PRIMARY KEY CHECK(id=1),"
                       " pair TEXT, client TEXT, purpose TEXT, epoch INTEGER, serial INTEGER,"
                       " revoked INTEGER, label BLOB, sender TEXT, receiver TEXT)")
            db.execute("INSERT INTO binding VALUES (1,?,?,?,0,0,0,?,?,?)",
                       (pair, client, purpose, label, *pins))
            db.execute("CREATE TABLE checkpoint (id INTEGER PRIMARY KEY CHECK(id=1),"
                       " sender INTEGER NOT NULL, receiver INTEGER NOT NULL)")
            db.execute("INSERT INTO checkpoint VALUES (1,?,?)", marks)
            db.execute("CREATE TABLE history (id INTEGER PRIMARY KEY CHECK(id=1),"
                       " prior TEXT NOT NULL, pending TEXT NOT NULL)")
            initial = secrets.token_hex(32)
            db.execute("INSERT INTO history VALUES (1,?,?)", (pair, initial))
        site_ledger.witness(registry, pair, 0, 0, marks, publish=True,
                            expected=(pair,), successor=initial)
    finally:
        db.close()
    return pair


class Controller:
    """One serialized local actor for one pair. No network-facing control input."""

    def __init__(self, root, pair, *, registry=None):
        self._root = Path(root).resolve()
        self._policy = sqlite3.connect((self._root / "policy.sqlite").as_uri() + "?mode=rw",
                                       uri=True, isolation_level=None)
        self._a = self._b = None
        try:
            self._policy.execute("PRAGMA synchronous=FULL")
            self._policy.execute("PRAGMA secure_delete=ON")
            saved, _, _, depth, serial, revoked, label, left, right = self._row()
            if type(pair) is not str or pair != saved:
                raise PermissionError("pair unavailable")
            if pair.startswith("site-") != (registry is not None):
                raise PermissionError("wrong site registry mode")
            self._registry = None if registry is None else site_ledger.location(self._root, registry)
            marks = self._floor()
            if revoked:
                try:
                    site_ledger.witness(self._registry, pair, depth, serial, marks, revoke=True)
                except (OSError, sqlite3.Error, PermissionError) as exc:
                    raise PermissionError("locally revoked, site update pending") from exc
                raise PermissionError("pair revoked")
            self._label = label
            self._owner = secrets.token_hex(32)
            self._disabled = False
            self._stamp = site_ledger.witness(self._registry, pair, depth, serial, marks,
                                               owner=self._owner, claim=True,
                                               expected=self._history())
            self._a = Core(*_files(self._root, depth, "alice"), minimum=marks[0])
            self._b = Core(*_files(self._root, depth, "bob"), minimum=marks[1])
            if _identities(self._a, self._b, label, depth) != (left, right):
                raise PermissionError("pair binding changed")
            self._pair, self._depth = pair, depth
            self._publish(serial)
        except BaseException:
            self.close()
            raise

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def close(self):
        for c in (self._a, self._b, self._policy):
            if c is not None:
                c.close()

    def _row(self):
        return self._policy.execute("SELECT pair,client,purpose,epoch,serial,revoked,"
                                    "label,sender,receiver FROM binding WHERE id=1").fetchone()

    def _floor(self):
        if not self._policy.execute("SELECT 1 FROM sqlite_master WHERE type='table' "
                                    "AND name='checkpoint'").fetchone():
            raise PermissionError("unversioned policy, provision a new pair")
        marks = self._policy.execute("SELECT sender,receiver FROM checkpoint WHERE id=1").fetchone()
        if not marks or any(type(n) is not int or n < 1 for n in marks):
            raise PermissionError("invalid controller checkpoint")
        return marks

    def _history(self):
        if self._registry is None:
            return ()
        row = self._policy.execute("SELECT prior,pending FROM history WHERE id=1").fetchone()
        if not row or not all(type(x) is str and x for x in row):
            raise PermissionError("invalid site history")
        return row

    def _stage(self):
        if self._disabled:
            raise PermissionError("controller disabled")
        if self._registry is None:
            return None
        if self._stamp not in self._history():
            raise PermissionError("stale local history")
        pending = secrets.token_hex(32)
        self._policy.execute("UPDATE history SET prior=?, pending=? WHERE id=1",
                             (self._stamp, pending))
        return pending

    def _commit(self, epoch, serial, marks, pending, names=()):
        site_ledger.witness(self._registry, self._pair, epoch, serial, marks,
                            publish=True, owner=self._owner, expected=(self._stamp,),
                            successor=pending, names=names,
                            label=self._label if names else None)
        self._stamp = pending

    def _publish(self, serial, names=()):
        marks = _marks(self._a, self._b)
        with transaction(self._policy):
            row = self._row()
            if (row[0] != self._pair or row[3:6] != (self._depth, serial, 0)
                    or any(now < old for now, old in zip(marks, self._floor()))):
                raise PermissionError("stale controller")
            self._policy.execute("UPDATE checkpoint SET sender=?,receiver=? WHERE id=1", marks)
            pending = self._stage()
        self._commit(self._depth, serial, marks, pending, names)

    def revoke(self):
        """Admin only. Permanently disable this client and pair, including after reopen."""
        self._disabled = True
        local_error = site_error = None
        try:
            with transaction(self._policy):
                updated = self._policy.execute(
                    "UPDATE binding SET revoked=1 WHERE id=1 AND pair=?", (self._pair,))
                if updated.rowcount != 1:
                    raise PermissionError("missing local binding")
        except Exception as exc:
            local_error = exc
        if self._registry is not None:
            try:
                # Retirement uses only the pinned identity, even from an older epoch.
                site_ledger.witness(self._registry, self._pair, self._depth, 0, (0, 0),
                                    revoke=True)
            except Exception as exc:
                site_error = exc
        if local_error is not None:
            status = ("no registry" if self._registry is None else
                      "site update pending" if site_error is not None else "site revoked")
            raise RuntimeError("local revocation unconfirmed, " + status) from local_error
        if site_error is not None:
            raise RuntimeError("locally revoked, site update pending") from site_error

    def _fail(self, reason):
        try:
            self.revoke()
        except Exception as exc:
            raise RuntimeError(reason + "; verify revocation: " + str(exc)) from exc
        raise RuntimeError(reason)

    def _authorize(self, req):
        if self._disabled:
            raise PermissionError("controller disabled")
        with transaction(self._policy):
            pair, client, purpose, epoch, serial, revoked, label, left, right = self._row()
            if (revoked or self._pair != pair or self._depth != epoch
                    or type(req) is not Request or type(req.epoch) is not int
                    or type(req.serial) is not int or not 0 < req.serial < 2**63
                    or any(type(x) is not str for x in (req.client, req.purpose, req.pair))
                    or req != Request(pair, client, purpose, epoch, serial + 1)
                    or _identities(self._a, self._b, label, epoch) != (left, right)):
                raise PermissionError("request refused")
            site_ledger.witness(self._registry, pair, epoch, serial, self._floor(),
                                owner=self._owner, expected=(self._stamp,))
            # Validate handle generations before reserving a serial.
            self._a.status()
            self._b.status()
            self._policy.execute("UPDATE binding SET serial=? WHERE id=1", (req.serial,))

    def status(self):
        """Admin only. Includes the last reserved serial, even if a command failed."""
        return self._row()[4], self._a.status(), self._b.status()

    @_guard
    def start(self, req):
        self._authorize(req)
        return self._a.start()

    @_guard
    def receive(self, req, frames):
        self._authorize(req)
        if self._a.status()["state"] == "closed":
            raise NotReady("offer already committed")
        return self._b.receive(frames)

    @_guard
    def finish(self, req, ack):
        self._authorize(req)
        return self._a.finish(ack)

    def settle(self, req, position, *, retire_pair=False):
        self._authorize(req)
        current = self._a.status()["outstanding"]
        if (type(position) is not StreamPosition or type(position.name) is not int
                or type(position.session) is not bytes or type(position.generation) is not int
                or position != current):
            raise PermissionError("not the outstanding name")
        if current.name < 12:
            if retire_pair is not True:
                raise NotReady("recover the control send or confirm retirement with retire_pair=True")
            self.revoke()
            return "retired"
        if retire_pair is not False:
            raise ValueError("application settlement does not retire the pair")
        self._a.settle(self._b.fence(current))
        self._publish(req.serial)

    @_guard
    def recover_prefix(self, req):
        """Return a saved ACK or the same two frames for the original routes only."""
        self._authorize(req)
        pos = self._a.status()["outstanding"]
        if pos is None or pos.name >= 12 or pos.name not in self._a._ep.pending:
            raise NotReady("no live control send")
        with self._b._ep._step():
            row = self._b._ep.db.execute("SELECT first FROM recovery WHERE name=?",
                                         (pos.name,)).fetchone()
            if row:
                return row[0]
            if not self._b._ep.db.execute("SELECT 1 FROM masks WHERE name=?",
                                          (pos.name,)).fetchone():
                raise NotReady("control mask lost, retirement required")
        with self._a._ep._step():
            frames = self._a._ep.db.execute("SELECT first,second FROM recovery WHERE name=?",
                                             (pos.name,)).fetchone()
            if not frames:
                raise NotReady("missing control send")
            return frames

    def _select(self, names):
        if (type(names) is not tuple or not 1 <= len(names) <= GRANT_NAMES
                or any(type(n) is not int or not 12 <= n < PARENT_LIMIT for n in names)):
            raise ValueError("invalid block selection")
        if self._b.status()["state"] != "open":
            raise NotReady("receiver unavailable")
        ep = self._a._ep
        with ep._step():
            eligible = tuple(r[0] for r in ep.db.execute(
                "SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?", (len(names),)))
        if names != eligible:
            raise PermissionError("expected the next credited names")
    def _matches(self, batch, names):
        if type(batch) is not LocalBatch or type(batch.request) is not LocalRequest:
            return False
        request = batch.request
        if (type(request.session) is not bytes or type(request.generation) is not int
                or type(request.names) is not tuple or any(type(n) is not int for n in request.names)
                or request != LocalRequest(self._label, self._depth, names)):
            return False
        expected = tuple(f"{self._label.hex()}-{n:08x}-{offset:02x}"
                         for n in names for offset in range(WIDTH))
        return (type(batch.identifiers) is tuple and type(batch.keys) is tuple
                and all(type(i) is str for i in batch.identifiers)
                and batch.identifiers == expected and len(batch.keys) == len(expected)
                and all(type(k) is bytes and len(k) == KEY_BYTES for k in batch.keys))

    @staticmethod
    def _agree(issued, fetched):
        return batch_ok(
            int(fetched.identifiers == issued.identifiers),
            int(len(fetched.keys) == len(issued.keys)),
            int(all(len(k) == KEY_BYTES for k in fetched.keys)),
            int(hmac.compare_digest(b"".join(fetched.keys), b"".join(issued.keys))))

    def release(self, req, names):
        """Return one matching local batch to the trusted dispatcher, or nothing."""
        self._authorize(req)
        self._select(names)
        issued = self._a.issue_local(len(names))
        if not self._matches(issued, names):
            self._fail("unexpected issue, retire pair")
        fetched = self._b.fetch_local(issued.request)
        if not self._matches(fetched, names):
            self._fail("unmatched issue, retire pair")
        if not self._agree(issued, fetched):
            self._fail("unmatched issue, retire pair")
        self._publish(req.serial, names)
        return issued

    @_guard
    def offer(self, req):
        self._authorize(req)
        record = self._a.offer_rotation(*_files(self._root, self._depth + 1, "alice"))
        if not record or record["state"] != "handed_out":
            raise NotReady("no complete offer")
        return record["document"]

    def rotate(self, req, ticket):
        """Only the pinned sender's durable offer. Reopen the controller on success."""
        self._authorize(req)
        a, b = self._a, self._b
        with a._ep._step():
            record = a._ep._record()
        if (not record or record["role"] != "issuer" or type(ticket) is not bytes
                or not hmac.compare_digest(ticket, record["document"])):
            raise PermissionError("not the current local offer")
        depth = self._depth + 1
        left = _files(self._root, depth, "alice")
        right = _files(self._root, depth, "bob")
        if a.offer_rotation(*left)["state"] != "handed_out":
            raise NotReady("sender not published")
        if b.status()["state"] == "open":
            b.prepare_rotation()
        taken = b.take_rotation(ticket, *right)
        if taken["state"] != "taken":
            self._fail("handoff failed, retire pair")
        label = (int.from_bytes(a.session, "big") + 1).to_bytes(8, "big")
        with Core(*left) as x, Core(*right) as y:
            pins = _identities(x, y, label, depth)
            if x.activate(taken["document"], a.session)["state"] != "opened":
                self._fail("activation failed, retire pair")
            if y.status()["state"] == "waiting_activation":
                y.resume(label, depth)
            if x.status()["state"] != "open" or y.status()["state"] != "open":
                self._fail("incomplete successor, retire pair")
            with transaction(self._policy):
                updated = self._policy.execute(
                    "UPDATE binding SET epoch=?,label=?,sender=?,receiver=? "
                    "WHERE id=1 AND epoch=? AND revoked=0 AND serial=?",
                    (depth, label, *pins, self._depth, req.serial))
                if updated.rowcount != 1:
                    raise RuntimeError("binding changed, retire pair")
                marks = _marks(x, y)
                self._policy.execute("UPDATE checkpoint SET sender=?,receiver=? WHERE id=1", marks)
                pending = self._stage()
            self._commit(depth, req.serial, marks, pending)
        return depth
