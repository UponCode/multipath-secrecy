"""Verify the marker 4 decision module. With --write, regenerate it from Lean."""
from pathlib import Path
import subprocess
import sys

import host_ast
import python_dump
import rule_ast
import release_ast
import source_bindings


def main():
    root = Path(__file__).resolve().parents[1]
    expected = subprocess.check_output(
        ["lake", "env", "lean", "--run", "pilot/EmitRules.lean"], cwd=root)
    expected = expected.replace(b"\r\n", b"\n")
    compile(expected, "stream_rules.py", "exec")
    path = root / "pilot/stream_rules.py"
    if sys.argv[1:] == ["--write"]:
        path.write_bytes(expected)
    if path.read_bytes().replace(b"\r\n", b"\n") != expected:
        raise SystemExit("stream_rules.py differs from Lean output")
    rule_ast.verify(root, sys.argv[1:] == ["--write"])
    release_ast.verify(root)
    host_ast.verify(root, sys.argv[1:] == ["--write"])
    python_dump.verify(str(root), sys.argv[1:] == ["--write"])
    source_bindings.verify(root, sys.argv[1:] == ["--write"])
    print("Stream decision source matches Lean")


if __name__ == "__main__":
    main()
