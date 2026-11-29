"""Time verified local transfers including provisioning, SQLite commits and publication."""

import argparse
import hashlib
import json
import platform
import sqlite3
import statistics
import tempfile
import time
from pathlib import Path

from oem_pilot import PILOT_2, PROFILES, transfer_file


def measure(blocks, repeats, profile=PILOT_2):
    if blocks < 1 or repeats < 1:
        raise ValueError("blocks and repeats must be positive")
    data = bytes((19 * i + 6) % 256 for i in range(blocks * profile.block))
    per_block = profile.round_bytes + profile.data_bytes
    digest = hashlib.sha256(data).hexdigest()
    times = []
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        source = folder / "source.bin"
        source.write_bytes(data)
        for run in range(repeats):
            target = folder / ("received-" + str(run))
            start = time.perf_counter()
            result = transfer_file(source, target, profile)
            times.append(time.perf_counter() - start)
            if (result["rounds"] != blocks or result["wire_bytes"] != per_block * blocks
                    or result["received_sha256"] != digest or target.read_bytes() != data):
                raise RuntimeError("transfer verification failed")
            target.unlink()
    median = statistics.median(times)
    return {"profile": profile.name, "os": platform.system(),
            "python": platform.python_version(), "sqlite": sqlite3.sqlite_version,
            "file_bytes": len(data), "rounds": blocks, "wire_bytes": result["wire_bytes"],
            "wire_bytes_per_payload_byte": round(result["wire_bytes"] / len(data), 3),
            "preprovisioned_secret_bytes": profile.seed, "sha256": digest,
            "elapsed_seconds": [round(t, 4) for t in times],
            "median_seconds": round(median, 4),
            "median_payload_kbit_s": round(len(data) * 8 / median / 1000, 2)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", type=int, default=256)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--profile", choices=sorted(PROFILES), default=PILOT_2.name)
    args = parser.parse_args()
    try:
        print(json.dumps(measure(args.blocks, args.repeats, PROFILES[args.profile]), indent=2))
    except (ValueError, RuntimeError, OSError, sqlite3.Error) as exc:
        parser.exit(1, str(exc) + "\n")
