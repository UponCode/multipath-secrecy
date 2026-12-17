"""Run actual Core steps and check the observed public post-states in Lean."""
import argparse
from collections import Counter
from contextlib import ExitStack
from pathlib import Path
import random
import subprocess
import tempfile
from stream_traces import Bench


OPS = dict(start=0, deliver=1, duplicate=1, noise=2, ack=3, incorrect=4,
           fence=5, settle=6, ticket=7, reopen=8)
CUTS = (None, "before", "commit", "replace", "after")


def public(state):
    floor, checks, answers, starts, wait, live, *groups = state
    if len(live) > 1:
        raise RuntimeError("expected a single pending comparison")
    row = [floor, checks, answers, starts, wait, next(iter(live), 0)]
    for names in groups:
        row.extend([len(names), *sorted(names)])
    return row


class Observer(Bench):
    def state(self):
        state = super().state()
        if self.managed:
            a, b = (h._ep.db for h in self.handles)
            saved = {n for n, in a.execute("SELECT name FROM recovery")}
            replies = {n for n, in b.execute("SELECT name FROM recovery")}
            if saved != {n for n in state[5] if n < 12} or replies != {n for n in state[-1] if n < 12}:
                raise RuntimeError("managed recovery rows differ")
        self.rows.append(public(state))
        return state

    def line(self, rng, i, counts):
        self.rows = []
        prefix, history = self.run(rng, i, counts)
        if len(history) + 1 != len(self.rows):
            raise RuntimeError("missing snapshots")
        fields = [str(prefix)]
        for (op, name, cut), shown in zip(history, self.rows[1:]):
            if self.managed and op == "settle" and name < 12:
                op = "ticket"  # Refused command in the projection.
            fields.append(" ".join(map(str, (OPS[op], name, CUTS.index(cut), *shown))))
        return ";".join(fields)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", type=int, default=20000)
    parser.add_argument("--seed", type=int, default=15122026)
    parser.add_argument("--managed", action="store_true")
    args = parser.parse_args()
    if args.count < 1:
        parser.error("positive count required")
    rng, counts = random.Random(args.seed), Counter()
    root = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "traces.txt"
        with ExitStack() as stack, path.open("w", encoding="ascii", newline="\n") as f:
            bench = Observer(Path(folder), stack, managed=args.managed)
            for i in range(args.count):
                f.write(bench.line(rng, i, counts) + "\n")
        expected = sum(counts[k] for k in OPS)
        print("Core", args.count, "events", expected, "seed", args.seed, flush=True)
        cmd = ["lake", "env", "lean", "--run", "pilot/CheckStream.lean", str(path)]
        if args.managed:
            cmd.append("--managed")
        result = subprocess.check_output(cmd, cwd=root, text=True).strip()
        if result != "validated %d traces and %d post-states" % (args.count, expected):
            raise RuntimeError("incomplete Lean observation")
        print(result)


if __name__ == "__main__":
    main()
