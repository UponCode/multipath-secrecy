"""Run the same random scripts on the Python controller and on its Lean translation.

Both sides get the same random bytes, the same order of random tokens and the same
arguments. After every command the result and the fields of the Lean type `World` of all
stores, the policy and the site row are compared; the columns and options that `World` does
not have are listed in section 12 of docs/BYTECODE_ACCOUNT.md. Disposable synthetic pairs only. This validates the
translator and the meanings of the leaves. Failures inside a command are covered by the
proofs, not by this run.
"""
import argparse
from pathlib import Path
import random
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

import controller
import oem_pilot
import site_ledger
from controller import Controller, Request, provision_pair
from core import StreamPosition

LABEL = 700


class Source:
    """Deterministic replacement for the secrets module, with a record of its use."""

    def __init__(self, seed):
        self.rng, self.count, self.coins, self.tokens = random.Random(seed), 0, [], []

    def token_bytes(self, n):
        data = bytes(self.rng.getrandbits(8) for _ in range(n))
        self.coins.append(data.hex())
        return data

    def token_hex(self, n):
        self.tokens.append(str(self.count))
        self.count += 1
        return format(self.count, "x").zfill(2 * n)

    def taken(self):
        out = "|%s|%s" % (" ".join(self.coins), " ".join(self.tokens))
        self.coins, self.tokens = [], []
        return out


def brief(b):
    return int.from_bytes(b, "big") % (2**61 - 1)


def table(rows):
    return ",".join("%d:%d" % (n, brief(b)) for n, b in sorted(rows))


def token(text):
    return 0 if text is None else int(text.replace("site-", ""), 16)


def read(path, queries):
    db = sqlite3.connect(Path(path).as_uri() + "?mode=ro", uri=True)
    try:
        return [db.execute(q).fetchall() for q in queries]
    finally:
        db.close()


def store(root, role, depth):
    base = root / ("%s-%d.sqlite" % (role, depth))
    if not base.exists():
        return ""
    names = [t for t, in read(base, ["SELECT name FROM sqlite_master WHERE type='table'"])[0]]
    cfg, opts, limits, masks, chunks, saved, ident = read(base, [
        "SELECT session,round_key,data_key,generation FROM config", "SELECT name,value FROM options",
        "SELECT checks,answers FROM limits", "SELECT name,value FROM masks",
        "SELECT name,value FROM chunks", "SELECT name,first,second FROM recovery",
        "SELECT identity FROM stream_identity"])
    record = read(base, ["SELECT document FROM transition"])[0] if "transition" in names else []
    o = dict(opts)
    label, round_key, data_key, generation = cfg[0]
    identity, mark = base.with_suffix(".anchor").read_text().split(":")[1:]
    row = [int.from_bytes(label, "big"), o["depth"], brief(round_key), brief(data_key), generation,
           o["starts"], *limits[0], o["outstanding"], o["last_accepted"], o["stream_phase"], o["closed"],
           o["locked"], o["abandoned"], o["released"], token(ident[0][0]), token(identity),
           int(int(mark) == o["mark"])]
    return "[%d %d %s m=%s c=%s r=%s d=%d]" % (
        role == "bob", depth, " ".join(map(str, row)), table(masks), table(chunks),
        table((n, a + b) for n, a, b in saved), brief(record[0][0]) if record else 0)


def world(root, site, pair):
    text = "".join(store(root, role, i) for i in range(4) for role in ("alice", "bob"))
    (p,), (h,) = read(root / "policy.sqlite", ["SELECT * FROM binding", "SELECT prior,pending FROM history"])
    text += " P" + " ".join(map(str, [token(p[1]), {"client": 1}[p[2]], {"purpose": 2}[p[3]], *p[4:7],
                                      int.from_bytes(p[7], "big"), token(p[8]), token(p[9]),
                                      token(h[0]), token(h[1])]))
    (r,), spent = read(site, ["SELECT pair,low,high,epoch,serial,revoked,owner,stamp FROM ranges",
                              "SELECT epoch,name FROM spent ORDER BY epoch,name"])
    return text + " S" + " ".join(map(str, [
        token(r[0]), int.from_bytes(r[1], "big"), int.from_bytes(r[2], "big"), *r[3:6], token(r[6]),
        token(r[7]), *(x for row in spent for x in row)]))


class Run:
    def __init__(self, folder, seed):
        self.rng = random.Random(seed)
        self.source = Source(seed + 1)
        self.root, self.site = folder / "pair", folder / "site.sqlite"
        for module in (controller, oem_pilot):
            module.secrets = self.source
        oem_pilot.Endpoint.start.__defaults__ = (self.source.token_bytes,)
        site_ledger.create_registry(self.site)
        self.limit, self.starts = self.rng.choice(((60, 30), (60, 40), (14, 14)))
        self.noise = self.rng.choice((0.0, 0.1, 1.0))
        self.pair = provision_pair(self.root, "client", "purpose", LABEL.to_bytes(8, "big"),
                                   limit=self.limit, starts=self.starts, sessions=3, registry=self.site)
        self.script = ["%d %d %d 3%s" % (LABEL, self.limit, self.starts, self.source.taken())]
        self.expected = ["%d%s" % (token(self.pair), world(self.root, self.site, self.pair))]
        self.c, self.kinds = None, {}
        self.frames, self.old, self.ack, self.ticket = None, [], None, None

    def epoch_serial(self):
        if self.c is None or self.rng.random() < 0.03 * self.noise:
            return self.rng.randrange(3), self.rng.randrange(50)
        return self.c._depth, self.c._row()[4] + 1

    def do(self, text, action):
        kind, ok = text.split(" ")[0], True
        try:
            shown = action()
        except Exception:
            shown, ok = "-", False
        key = (kind, "ok" if ok else "refused")
        self.kinds[key] = self.kinds.get(key, 0) + 1
        self.script.append(text + self.source.taken())
        self.expected.append("%s live=%d%s" % (shown, self.c is not None,
                                               world(self.root, self.site, self.pair)))
        return ok

    def command(self, kind, *args):
        """The request and the textual arguments of one controller method."""
        e, s = self.epoch_serial()
        req = Request(self.pair, "client", "purpose", e, s)
        text = " ".join([kind, str(e), str(s), *map(str, args)])
        return req, text

    def construct(self):
        def action():
            if self.c is not None:
                self.c.close()
                self.c = None
            self.c = Controller(self.root, self.pair, registry=self.site)
            return "-"
        self.do("construct", action)

    def close(self):
        def action():
            self.c.close()
            self.c = None
            return "-"
        self.do("close", action)

    def call(self, name, *args, **kw):
        if self.c is None:
            raise RuntimeError("closed")
        return getattr(self.c, name)(*args, **kw)

    def start(self):
        req, text = self.command("start")

        def action():
            self.ack = None
            self.frames = self.call("start", req)
            self.old.append(self.frames)
            return "frames " + " ".join(f.hex() for f in self.frames)
        self.do(text, action)

    def receive(self, frames=None):
        x, y = frames or self.frames or (bytes(1108), bytes(1108))
        if self.rng.random() < 0.08 * self.noise:
            i = self.rng.randrange(4, len(x))
            x = x[:i] + bytes([x[i] ^ (1 << self.rng.randrange(8))]) + x[i+1:]
        req, text = self.command("receive", x.hex(), y.hex())

        def action():
            self.ack = self.call("receive", req, (x, y))
            return "reply " + ("none" if self.ack is None else self.ack.hex())
        self.do(text, action)

    def finish(self):
        ack = self.ack or bytes(20)
        if self.rng.random() < 0.05 * self.noise:
            ack = ack[:-1] + bytes([ack[-1] ^ 1])
        req, text = self.command("finish", ack.hex())
        self.do(text, lambda: "verdict %d" % self.call("finish", req, ack))

    def position(self):
        pos = None if self.c is None else self.c._a.status()["outstanding"]
        return pos or StreamPosition(LABEL.to_bytes(8, "big"), 0, 12)

    def settle(self):
        pos = self.position()
        retire = self.rng.random() < 0.03 * self.noise
        req, text = self.command("settle", int.from_bytes(pos.session, "big"), pos.name, int(retire))
        # The script states the generation of the request. Use positions of the same one.
        if req.epoch != pos.generation:
            return
        self.do(text, lambda: "settled %d" % (self.call("settle", req, pos, retire_pair=retire) == "retired"))

    def recover(self):
        req, text = self.command("recover")

        def action():
            x = self.call("recover_prefix", req)
            if isinstance(x, bytes):
                self.ack = x
                return "ack " + x.hex()
            self.frames = x
            return "saved " + " ".join(f.hex() for f in x)
        self.do(text, action)

    def release(self):
        names = []
        if self.c is not None:
            names = [n for n, in self.c._a._ep.db.execute(
                "SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?", (self.rng.randrange(1, 4),))]
        if not names or self.rng.random() < 0.06 * self.noise:
            names = [self.rng.randrange(5, 30) for _ in range(self.rng.randrange(1, 3))]
        req, text = self.command("release", *names)

        def action():
            b = self.call("release", req, tuple(names))
            ids = [int(x, 16) for i in b.identifiers for x in i.split("-")]
            return "batch %d %d %s ids %s keys %s" % (
                int.from_bytes(b.request.session, "big"), b.request.generation,
                " ".join(map(str, b.request.names)), " ".join(map(str, ids)),
                " ".join(k.hex() for k in b.keys))
        self.do(text, action)

    def offer(self):
        req, text = self.command("offer")

        def action():
            self.ticket = self.call("offer", req)
            return "document " + self.ticket.hex()
        self.do(text, action)

    def rotate(self):
        ticket = self.ticket or bytes(1044)
        if self.rng.random() < 0.1 * self.noise:
            ticket = ticket[:-1] + bytes([ticket[-1] ^ 1])
        req, text = self.command("rotate", ticket.hex())

        def action():
            n = self.call("rotate", req, ticket)
            self.frames, self.old, self.ack, self.ticket = None, [], None, None
            return "epoch %d" % n
        if self.do(text, action):
            self.construct()

    def revoke(self):
        def action():
            self.call("revoke")
            return "-"
        self.do("revoke", action)

    def exchange(self):
        self.start()
        if self.rng.random() < 0.92:
            self.receive()
            if self.rng.random() < 0.95:
                self.finish()
                return
        # A lost frame or a lost answer. Control names are recovered, others are closed.
        if self.c is not None and self.position().name < 12:
            self.recover()
            if self.ack is None or self.rng.random() < 0.5:
                self.receive()
            self.finish()
        elif self.rng.random() < 0.8:
            self.settle()

    def play(self, length):
        self.construct()
        for _ in range(length):
            x = self.rng.random()
            if x < 0.55:
                self.exchange()
            elif x < 0.70:
                self.release()
            elif x < 0.78:
                self.settle()
            elif x < 0.83:
                self.recover()
                if self.rng.random() < 0.7:
                    self.receive()
                self.finish()
            elif x < 0.87 and self.old:
                self.receive(self.rng.choice(self.old))
            elif x < 0.92:
                self.construct()
            elif x < 0.94:
                self.close()
                self.construct()
            else:
                self.offer()
                self.rotate()
            if self.rng.random() < 0.004 * self.noise:
                self.revoke()
        self.revoke()
        self.construct()
        if self.c is not None:
            self.c.close()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=3)
    ap.add_argument("--length", type=int, default=60)
    ap.add_argument("--seed", type=int, default=16122026)
    args = ap.parse_args()
    root = Path(__file__).resolve().parents[1]
    totals, steps = {}, 0
    for k in range(args.count):
        with TemporaryDirectory() as tmp:
            run = Run(Path(tmp).resolve(), args.seed + 1000 * k)
            run.play(args.length)
            script = Path(tmp) / "script.txt"
            script.write_bytes(("\n".join(run.script) + "\n").encode("ascii"))
            out = subprocess.run(["lake", "env", "lean", "--run", "pilot/HostRun.lean", str(script)],
                                 cwd=root, check=True, stdout=subprocess.PIPE).stdout.decode()
        got = out.replace("\r\n", "\n").rstrip("\n").split("\n")
        if len(got) != len(run.expected):
            raise SystemExit("script %d: %d lines instead of %d" % (k, len(got), len(run.expected)))
        for i, (a, b) in enumerate(zip(run.expected, got)):
            if a != b:
                at = next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise SystemExit("script %d, line %d (%s)\npython ...%s\nlean   ...%s" % (
                    k, i, run.script[i].split("|")[0][:60], a[max(0, at-150):at+90], b[max(0, at-150):at+90]))
        steps += len(got) - 1
        for key, n in run.kinds.items():
            totals[key] = totals.get(key, 0) + n
    print("Translated controller: %d scripts, %d commands, all results and stores equal" % (args.count, steps))
    print(", ".join("%s %s %d" % (*key, n) for key, n in sorted(totals.items())))


if __name__ == "__main__":
    main()
