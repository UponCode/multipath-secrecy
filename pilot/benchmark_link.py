"""Time verified transfers between two processes over three routes (tcp, udp, spool directory).

Each run provisions a fresh session, starts a receiver and a sender process, waits for both
and compares the published record with the source. Elapsed time includes process start,
SQLite commits on both sides and publication of the record.
"""

import argparse
import json
import platform
import sqlite3
import statistics
import tempfile
from pathlib import Path

from link import run_pair
from oem_pilot import PILOT_2, PROFILES


def measure(size, repeats, profile=PILOT_2):
    if size < 1 or repeats < 1:
        raise ValueError("size and repeats must be positive")
    data = bytes((19 * i + 6) % 256 for i in range(size - size // 16)) + bytes(size // 16)
    runs = []
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "source.bin"
        source.write_bytes(data)
        for run in range(repeats):
            code, report = run_pair(source, Path(directory) / ("out-%d" % run), profile)
            if code != 0 or not report["delivered_identical"]:
                raise RuntimeError("transfer verification failed: " + json.dumps(report))
            runs.append(report)
    last = runs[-1]
    elapsed = [run["elapsed_seconds"] for run in runs]
    median = statistics.median(elapsed)
    sender, receiver = last["sender"], last["receiver"]
    return {
        "profile": profile.name, "routes": last["routes"], "os": platform.system(),
        "python": platform.python_version(), "sqlite": sqlite3.sqlite_version,
        "file_bytes": size, "sha256": last["source_sha256"],
        "blocks": sender["blocks_sent"], "rounds_started": sender["rounds_started"],
        "payload_bytes_per_block": profile.block - 6,
        "frame_bytes": last["frame_bytes"],
        "frame_bytes_per_payload_byte": round(last["frame_bytes"] / size, 3),
        "transport_bytes_sender_per_route": last["transport_bytes_sender_per_route"],
        "transport_bytes_receiver_route_0": last["transport_bytes_receiver_route_0"],
        "transport_bytes_per_payload_byte": last["transport_bytes_per_payload_byte"],
        "round_latency_ms_median": statistics.median(
            run["sender"]["round_latency_ms_median"] for run in runs),
        "round_latency_ms_max": max(run["sender"]["round_latency_ms_max"] for run in runs),
        "elapsed_seconds": elapsed, "median_seconds": round(median, 4),
        "median_payload_kbit_s": round(size * 8 / median / 1000, 2),
        "sender_store_bytes_after": sender["store_bytes"],
        "receiver_store_bytes_after": receiver["store_bytes"],
        "preprovisioned_secret_bytes": profile.seed}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bytes", type=int, default=262144)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--profile", choices=sorted(PROFILES), default=PILOT_2.name)
    args = parser.parse_args()
    try:
        print(json.dumps(measure(args.bytes, args.repeats, PROFILES[args.profile]), indent=2))
    except (ValueError, RuntimeError, OSError, sqlite3.Error) as exc:
        parser.exit(1, str(exc) + "\n")
