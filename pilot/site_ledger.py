"""Reference site ledger, kept outside all device and policy recovery sets.

This file requires independent trusted storage. SQLite cannot enforce physical
separation, prevent cloning, or detect restoration of the ledger itself.
"""
from contextlib import closing
from pathlib import Path
import sqlite3

from stream_rules import may_publish

from oem_pilot import transaction


def create_registry(path):
    """One-time operation by the site owner. Never reset or replace this file."""
    path = Path(path)
    with path.open("xb"):
        pass
    with closing(_open(path)) as db, transaction(db):
        db.execute("CREATE TABLE ranges (pair TEXT PRIMARY KEY, low BLOB NOT NULL,"
                   " high BLOB NOT NULL, epoch INTEGER NOT NULL, serial INTEGER NOT NULL,"
                   " sender INTEGER NOT NULL, receiver INTEGER NOT NULL,"
                   " revoked INTEGER NOT NULL, owner TEXT, stamp TEXT NOT NULL)")
        db.execute("CREATE TABLE spent (pair TEXT NOT NULL, epoch INTEGER NOT NULL,"
                   " name INTEGER NOT NULL, PRIMARY KEY(pair,epoch,name)) WITHOUT ROWID")


def _open(path):
    db = sqlite3.connect(Path(path).resolve().as_uri() + "?mode=rw",
                         uri=True, isolation_level=None)
    db.execute("PRAGMA synchronous=FULL")
    db.execute("PRAGMA secure_delete=ON")
    return db


def location(root, path):
    path = Path(path).resolve()
    if root in path.parents or path == root:
        raise ValueError("site registry must be outside the pair directory")
    return path


def reserve(path, pair, label, count):
    if (type(label) is not bytes or len(label) != 8 or label == bytes(8)
            or type(count) is not int or not 0 < count < 2**63):
        raise ValueError("invalid allocation")
    last = int.from_bytes(label, "big") + count - 1
    if last >= 2**64:
        raise ValueError("label interval wraps")
    high = last.to_bytes(8, "big")
    with closing(_open(path)) as db, transaction(db):
        if db.execute("SELECT 1 FROM ranges WHERE low<=? AND high>=?", (high, label)).fetchone():
            raise PermissionError("overlapping site interval")
        db.execute("INSERT INTO ranges VALUES (?,?,?,0,0,0,0,0,NULL,?)", (pair, label, high, pair))


def witness(path, pair, epoch, serial, marks, *, publish=False, revoke=False,
            owner=None, claim=False, expected=(), successor=None, names=(), label=None):
    if path is None:
        return
    with closing(_open(path)) as db, transaction(db):
        row = db.execute("SELECT epoch,serial,sender,receiver,revoked,owner,stamp,low,high "
                         "FROM ranges WHERE pair=?",
                         (pair,)).fetchone()
        if row is None:
            raise PermissionError("unknown site binding")
        if revoke:
            # A permanent administrative stop dominates every later generation.
            db.execute("UPDATE ranges SET revoked=1 WHERE pair=?", (pair,))
            return
        if row[6] not in expected:
            raise PermissionError("different site history")
        same = epoch == row[0]
        eligible = may_publish(int(bool(row[4])), int(claim or row[5] == owner),
                               int(epoch >= row[0]), int(serial >= row[1]),
                               int(not same or (marks[0] >= row[2] and marks[1] >= row[3])))
        if not eligible:
            raise PermissionError("site checkpoint or owner changed")
        if claim:
            if not owner or publish:
                raise PermissionError("invalid owner claim")
            db.execute("UPDATE ranges SET owner=? WHERE pair=?", (owner, pair))
        if publish:
            if not successor or successor == row[6]:
                raise PermissionError("missing fresh site stamp")
            if names:
                low = int.from_bytes(row[7], "big")
                if (type(label) is not bytes or len(label) != 8
                        or int.from_bytes(label, "big") != low + epoch or label > row[8]):
                    raise PermissionError("wrong release label")
            # All names and the successor commit together, or none do.
            try:
                db.executemany("INSERT INTO spent VALUES (?,?,?)",
                               ((pair, epoch, n) for n in names))
            except sqlite3.IntegrityError as exc:
                raise PermissionError("block already published") from exc
            db.execute("UPDATE ranges SET epoch=?, serial=?, sender=?, receiver=?, stamp=? "
                       "WHERE pair=?", (epoch, serial, *marks, successor, pair))
        return row[6]
