"""Disposable end-to-end batch and rotation measurement. No keys or grants in output."""
import argparse
import json
from math import ceil
from pathlib import Path
import platform
import secrets
import sqlite3
from tempfile import TemporaryDirectory
from time import perf_counter

from core import Core, GRANT_NAMES, ROTATION_BLOCKS, WIDTH, create
from oem_pilot import PILOT_6


def paths(folder, number, role):
    base = folder / ("%s-%d" % (role, number))
    return base.with_suffix(".sqlite"), base.with_suffix(".anchor")


def percentiles(samples):
    pts = sorted(samples)
    return {"p%d" % p: round(1000 * pts[ceil(p * len(pts) / 100) - 1], 3)
            for p in (50, 95, 99)}


def exchange(a, b, rounds):
    for _ in range(rounds):
        ack = b.receive(a.start())
        if ack is None or not a.finish(ack):
            raise RuntimeError("round failed")


def measure(sessions=3, blocks=11, batches=2):
    if sessions < 2 or not 1 <= blocks <= GRANT_NAMES or batches < 1:
        raise ValueError("use at least two sessions, 1..250 payloads and positive batches")
    limit = (1 + blocks) * batches + ROTATION_BLOCKS
    seed, label = secrets.token_bytes(PILOT_6.seed), secrets.token_bytes(8)
    issued, rounds, grants, tickets = set(), 0, 0, 0
    rotated, elapsed, handoff = [], [], []
    with TemporaryDirectory() as root:
        folder = Path(root)
        for role in ("alice", "bob"):
            create(*paths(folder, 0, role), role, seed, label, limit=limit)
        del seed
        started = perf_counter()
        for i in range(sessions):
            with Core(*paths(folder, i, "alice")) as a, Core(*paths(folder, i, "bob")) as b:
                if a.session != b.session or a.status()["generation"] != i:
                    raise RuntimeError("unexpected session")
                for _ in range(batches):
                    before = perf_counter()
                    exchange(a, b, blocks + 1)
                    rounds += blocks + 1
                    hand = perf_counter()
                    local = a.issue(blocks)
                    peer = b.fetch(local.grant)
                    if (local != peer or len(local.keys) != WIDTH * blocks
                            or len(set(local.identifiers)) != len(local.keys)
                            or not issued.isdisjoint(local.identifiers)):
                        raise RuntimeError("inconsistent issuance")
                    issued.update(local.identifiers)
                    grants += len(local.grant)
                    end = perf_counter()
                    handoff.append(end - hand)
                    elapsed.append(end - before)
                    del local, peer
                if i + 1 == sessions:
                    break
                exchange(a, b, ROTATION_BLOCKS)
                rounds += ROTATION_BLOCKS
                start = perf_counter()
                ticket = a.offer_rotation(*paths(folder, i + 1, "alice"))["document"]
                receipt = b.take_rotation(ticket, *paths(folder, i + 1, "bob"))["document"]
                tickets += len(ticket) + len(receipt)
                with Core(*paths(folder, i + 1, "alice")) as fresh:
                    if fresh.activate(receipt, a.session)["state"] != "opened":
                        raise RuntimeError("activation failed")
                rotated.append(perf_counter() - start)
        duration = perf_counter() - started
    return {"profile": PILOT_6.name, "sessions": sessions, "batches_per_session": batches,
            "blocks_per_batch": blocks, "rounds": rounds, "matching_keys": len(issued),
            "rotations": len(rotated), "batch_samples": len(elapsed),
            "seconds_including_rotation": round(duration, 6),
            "keys_per_second": round(len(issued) / duration, 2),
            "batch_with_rounds_ms": percentiles(elapsed), "issue_fetch_ms": percentiles(handoff),
            "rotation_ms_excluding_refill": percentiles(rotated),
            "rotation_cost_blocks": ROTATION_BLOCKS,
            "fresh_round_bytes": rounds * PILOT_6.fresh,
            "frame_bytes": {"rounds_and_acks": rounds * PILOT_6.round_bytes,
                            "grants": grants, "tickets_and_receipts": tickets},
            "scope": "one host, direct calls, no transport, excludes initial provisioning",
            "platform": platform.system(), "python": platform.python_version(),
            "sqlite": sqlite3.sqlite_version}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sessions", type=int, default=3)
    parser.add_argument("--blocks", type=int, default=11)
    parser.add_argument("--batches", type=int, default=2)
    args = parser.parse_args()
    try:
        print(json.dumps(measure(args.sessions, args.blocks, args.batches), indent=2))
    except ValueError as error:
        parser.error(str(error))
