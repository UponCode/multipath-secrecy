"""Compare the test of the ticket text in `Endpoint.take_over`, cut out of the source and run by
CPython, with `ticketTest` of `proofs/HostStore.lean`: the canonical text, each byte of its head
changed, zeros after the names changed, short texts, other names, and random texts and labels.
A test on examples, not a proof. No stores and no key material."""
import ast
import os
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "pilot"))
import oem_pilot as pilot


def condition():
    tree = ast.parse((ROOT / "pilot/oem_pilot.py").read_text(encoding="utf8"))
    cls, = (n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == "Endpoint")
    fn, = (n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == "take_over")
    test, = (n.test for n in ast.walk(fn) if isinstance(n, ast.If) and "CONTROL_PREFIX" in ast.unparse(n.test))
    return compile(ast.Expression(test), "take_over", "eval")


class Side:
    profile, direction, _sends = pilot.PILOT_6, "alice-to-bob", pilot.Endpoint._sends


def python(code, me, other, old, new, count, names, text):
    side = Side()
    side.role, side.session = me, old.to_bytes(8, "big")
    head = len(pilot.CONTROL_PREFIX)
    names_in_scope = dict(vars(pilot), self=side, text=text, head=head, fields=text[head + 2:],
                          names=names, label=new.to_bytes(8, "big"), count=count, other=other)
    try:
        return "true" if eval(code, names_in_scope) else "false"
    except IndexError:
        return "raise"


def ticket(role, old, new, names):
    return pilot.control_block(1024, pilot.PURPOSE_TICKET, bytes([6, pilot.ROLE_CODES[role]])
                               + old.to_bytes(8, "big") + new.to_bytes(8, "big") + bytes([len(names)])
                               + b"".join(n.to_bytes(4, "big") for n in names))


def cases():
    rng, out = random.Random(20261222), []
    good, bob = ticket("alice", 77, 78, [8, 9, 10]), ("bob", "alice", 77, 78, 3)
    out.append((*bob, [8, 9, 10], good))
    for names in ([8, 9, 10], []):
        out.append(("alice", "bob", 77, 78, 3, names, ticket("bob", 77, 78, [8, 9, 10])))
    for i in [*range(60), 500, 1022, 1023]:
        text = bytearray(good)
        text[i] ^= 1 << rng.randrange(8)
        out.append((*bob, [8, 9, 10], bytes(text)))
    out += [(*bob, [8, 9, 10], good[:i]) for i in range(45)]
    out += [(*bob, names, good) for names in ([8, 8, 10], [9, 8, 10], [10, 9, 8], [8], [], [1, 2, 3])]
    for _ in range(120):
        old, new = rng.choice([(77, 78), (2**64 - 1, 1), (2**63, 2**63 + 1), (0, 0),
                               (rng.getrandbits(64), rng.getrandbits(64))])
        names = sorted(rng.sample(range(2**32), rng.randrange(1, 6)))
        text = bytearray(ticket("alice", old, new, names))
        if rng.random() < .5:
            text[rng.randrange(60)] = rng.randrange(256)
        out.append(("bob", "alice", old, new, rng.choice([len(names), len(names), 3]), names, bytes(text)))
    return out


def lean(items):
    lines = ["import HostTicket", "open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host",
             "def show3 (r : M Bool) : String := match r ⟨[],[],[],[]⟩ World.empty with",
             '  | (.ok b,_,_) => toString b | (.raised,_,_) => "raise" | _ => "died"',
             "def pad (n : Nat) (b : List Nat) : Bytes := (b ++ List.replicate (n - b.length) 0).map UInt8.ofNat"]
    calls = ["  IO.println (show3 (ticketTest .%s .%s %d %d %d %s (pad %d %s)))" % (
        me, other, old, new, count, names, len(text), list(text.rstrip(b"\0")))
        for me, other, old, new, count, names, text in items]
    for k in range(0, len(calls), 30):
        lines += ["#eval show IO Unit from do", *calls[k:k + 30]]
    path = ROOT / ".lake/audit/Ticket.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf8", newline="\n")
    run = subprocess.run(["lake", "env", "lean", os.fspath(path)], cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(run.stdout[:2000] + run.stderr[:2000])
    return run.stdout.split()


if __name__ == "__main__":
    code, items = condition(), cases()
    want, got = [python(code, *x) for x in items], lean(items)
    if want != got:
        k = next((i for i, (a, b) in enumerate(zip(want, got)) if a != b), min(len(want), len(got)))
        raise SystemExit("ticketTest differs from take_over: case %d of %d and %d" % (k, len(want), len(got)))
    print("Ticket text test: %d cases equal in CPython and Lean (%s)" % (
        len(want), ", ".join("%s %d" % (k, want.count(k)) for k in ("false", "true", "raise"))))
