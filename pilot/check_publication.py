"""Compare actual registered controller transactions with the Lean site model."""
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile
from unittest.mock import patch

import site_ledger
from controller import Controller, Request, provision_pair


def main():
    rows = []
    slot_rows = []
    owners = {None: 0}
    stamps = {None: 0}

    def stamp(x):
        return stamps.setdefault(x, len(stamps))
    call = site_ledger.witness

    def number(owner):
        return owners.setdefault(owner, len(owners))

    def observe(path, pair, epoch, serial, marks, **kw):
        op = 3 if kw.get("revoke") else 2 if kw.get("publish") else 1 if kw.get("claim") else 0
        ident = number(kw.get("owner"))
        accepted = False
        try:
            result = call(path, pair, epoch, serial, marks, **kw)
            accepted = True
            return result
        finally:
            db = sqlite3.connect(path)
            try:
                stamp(pair)
                spent = db.execute("SELECT epoch,name FROM spent WHERE pair=? ORDER BY epoch,name",
                                   (pair,)).fetchall()
                row = db.execute("SELECT epoch,serial,sender,receiver,owner,revoked,stamp "
                                 "FROM ranges WHERE pair=?", (pair,)).fetchone()
            finally:
                db.close()
            expected = list(map(stamp, kw.get("expected", ())))
            names = kw.get("names", ())
            record = [op, ident, epoch, serial, *marks, int(accepted),
                      stamp(kw.get("successor")), len(expected), *expected, len(names), *names,
                      *row[:4], number(row[4]), row[5], stamp(row[6]),
                      *(v for k in spent for v in k)]
            rows.append(" ".join(map(str, record)))

    with tempfile.TemporaryDirectory() as tmp, patch.object(site_ledger, "witness", observe):
        site = Path(tmp) / "site.sqlite"
        root = Path(tmp) / "pair"
        site_ledger.create_registry(site)
        pair = provision_pair(root, "fixture", "test", (24).to_bytes(8, "big"),
                              limit=24, starts=20, sessions=4, registry=site)
        for epoch in range(4):
            with Controller(root, pair, registry=site) as c:
                def req():
                    return Request(pair, "fixture", "test", epoch, c.status()[0]+1)
                if epoch == 0:
                    # Displace the owner while keeping the same epoch and serial.
                    old = c._owner
                    c._owner = "replacement"
                    site_ledger.witness(site, pair, 0, 0, c._floor(), claim=True,
                                        owner=c._owner, expected=(c._stamp,))
                    try:
                        site_ledger.witness(site, pair, 0, 0, c._floor(), publish=True,
                                            owner=old, expected=(c._stamp,), successor="declined")
                    except PermissionError:
                        pass
                    else:
                        raise RuntimeError("previous owner published")
                if epoch:
                    try:
                        call_args = (site, pair, epoch-1, c.status()[0], c._floor())
                        site_ledger.witness(*call_args, owner=c._owner, expected=(c._stamp,))
                    except PermissionError:
                        pass
                    else:
                        raise RuntimeError("stale generation not rejected")
                for _ in range(6):
                    frames = c.start(req())
                    ack = c.receive(req(), frames)
                    if ack is None or not c.finish(req(), ack):
                        raise RuntimeError("incomplete fixture")
                batch = c.release(req(), (12, 13))
                if len(batch.keys) != 64 or len(batch.identifiers) != 64:
                    raise RuntimeError("incomplete release")
                db = sqlite3.connect(site)
                try:
                    low, = db.execute("SELECT low FROM ranges WHERE pair=?", (pair,)).fetchone()
                    names = [k for k, in db.execute(
                        "SELECT name FROM spent WHERE pair=? AND epoch=? ORDER BY name",
                        (pair, epoch))]
                finally:
                    db.close()
                if not slot_rows:
                    slot_rows.append(str(int.from_bytes(low, "big")))
                fields = [epoch, len(names), *names]
                for ident in batch.identifiers:
                    if not re.fullmatch("[0-9a-f]{16}-[0-9a-f]{8}-[0-9a-f]{2}", ident):
                        raise RuntimeError("noncanonical public ID")
                    fields.extend(int(x, 16) for x in ident.split("-"))
                slot_rows.append(" ".join(map(str, fields)))
                try:
                    site_ledger.witness(site, pair, epoch, c.status()[0], c._floor(),
                                        publish=True, owner=c._owner, expected=(c._stamp,),
                                        successor="duplicate", names=(14, 12), label=c._label)
                except PermissionError:
                    pass
                else:
                    raise RuntimeError("overlapping batch published")
                if epoch < 3:
                    ticket = c.offer(req())
                    c.rotate(req(), ticket)
                else:
                    c.revoke()
        try:
            site_ledger.witness(site, pair, 3, 1000, (1000, 1000), claim=True, owner="fixture",
                                expected=(c._stamp,))
        except PermissionError:
            pass
        else:
            raise RuntimeError("unexpected claim after retirement")
        path = Path(tmp) / "observations"
        path.write_text("\n".join(rows)+"\n", encoding="ascii")
        out = subprocess.check_output(
            ["lake","env","lean","--run","pilot/CheckPublication.lean",str(path)],
            cwd=Path(__file__).resolve().parents[1], text=True)
        if out.strip() != "validated %d site operations" % len(rows):
            raise RuntimeError("incomplete ledger validation")
        print(out.strip())
        slots = Path(tmp) / "slots"
        slots.write_text("\n".join(slot_rows)+"\n", encoding="ascii")
        result = subprocess.check_output(
            ["lake","env","lean","--run","pilot/CheckSlots.lean",str(slots)],
            cwd=Path(__file__).resolve().parents[1], text=True)
        if result.strip() != "validated 256 public slot identifiers":
            raise RuntimeError("incomplete slot validation")
        print(result.strip())


if __name__ == "__main__":
    main()
