"""Full check for hosts without Bash. Keep the stages in sync with check.sh."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]


def run(*argv, **options):
    return subprocess.run(argv, cwd=options.pop("cwd", ROOT), check=True, **options)


def output(*argv):
    return run(*argv, stdout=subprocess.PIPE).stdout


def chunks(names, first):
    """The names in parts, so that a command line with the arguments `first` stays below the 32767 characters
    of Windows. `lake env` puts every argument in quotes: an argument costs its length and 3."""
    room = 32000 - 200 - sum(len(x) + 3 for x in first)
    if room < 2000:
        raise RuntimeError("the module list leaves no room for names on the command line")
    batch = []
    used = 0
    for name in names:
        if batch and used + len(name) + 3 > room:
            yield batch
            batch = []
            used = 0
        used += len(name) + 3
        batch.append(name)
    if batch:
        yield batch


def required():
    """The names that check.sh requires in the export, as endings that begin with a dot or a space."""
    text = (ROOT / "scripts" / "check.sh").read_text(encoding="utf-8")
    loops = re.findall(r'^for T in (.*?); do\s+case " \$NAMES " in\s+\*"([^"$]*)\$T "\*\)', text, re.S | re.M)
    if len(loops) != text.count('\nfor T in '):
        raise RuntimeError("a list of required names in check.sh was not read")
    return [start + name for names, start in loops for name in names.replace("\\\n", " ").split()]


def python_3_13_14():
    """The interpreter whose code objects are in proofs/PyBC/Gen, or None."""
    test = ("import sys; print(sys.executable if sys.version_info[:3] == (3, 13, 14) "
            "and sys.implementation.name == 'cpython' else '')")
    for argv in ([sys.executable], ["python3"], ["python3.13"], ["python"], ["py", "-3.13"]):
        if shutil.which(argv[0]):
            found = subprocess.run([*argv, "-c", test], capture_output=True, text=True).stdout.strip()
            if found:
                return found
    return None


def main():
    print("== 1-2. Build and axiom audit", flush=True)
    run("lake", "build")
    run(sys.executable, "-B", "scripts/check_rules.py")
    print("== 3. Independent check (nanoda)", flush=True)
    folder = Path(output("lean", "--print-prefix").decode().strip()) / "bin"
    suffix = ".exe" if sys.platform == "win32" else ""
    checker = folder / ("nanoda_bin" + suffix)
    exporter = folder / ("leanexport" + suffix)
    if not checker.is_file() or not exporter.is_file():
        raise SystemExit(2)
    args = output("lake", "env", "lean", "scripts/ExportArgs.lean").decode().strip()
    mods, names = (part.split() for part in args.split(" -- "))
    if not names or len(names) != len(set(names)):
        raise RuntimeError("empty or duplicate audit list")
    print("Public theorems:", len(names), flush=True)
    # The main results must be among the exported theorems; the lists are those of check.sh.
    joined = " " + " ".join(names) + " "
    missing = [t for t in required() if t + " " not in joined]
    if missing:
        raise RuntimeError("missing from the export: " + " ".join(missing))
    config = dict(export_file_path="export.ndjson",
                  permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
                  unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                  pp_declars=[], pp_to_stdout=True, print_success_message=True)
    done = 0
    with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        path = Path(tmp)
        (path / "nanoda.json").write_text(json.dumps(config), encoding="utf-8")
        for i, batch in enumerate(chunks(names, [str(exporter), *mods]), 1):
            print("-- chunk %d: theorems %d" % (i, len(batch)), flush=True)
            with (path / "export.ndjson").open("wb") as out:
                run("lake", "env", str(exporter), *mods, "--", *batch, stdout=out)
            run(str(checker), "nanoda.json", cwd=path)
            done += len(batch)
    if done != len(names):
        raise RuntimeError("incomplete independent check")
    print("Theorems checked: %d of %d" % (done, len(names)), flush=True)
    print("== 4. Lean byte vectors and two local devices", flush=True)
    run(sys.executable, "-B", "scripts/check_bindings.py")
    run(sys.executable, "-B", "scripts/check_ticket.py")
    data = output("lake", "env", "lean", "--run", "pilot/Vectors.lean")
    run(sys.executable, "-B", "pilot/test_pilot.py", "--from-lean", input=data)
    for i, name in enumerate(("link", "receiver", "core", "lifetime", "documents", "stream",
                                     "management", "epoch", "publication"), 5):
        script = "pilot/test_%s.py" % name
        print("== %d. %s" % (i, script), flush=True)
        run(sys.executable, "-B", script)
    run(sys.executable, "-B", "pilot/check_stream.py", "--count", "100")
    run(sys.executable, "-B", "pilot/check_stream.py", "--managed", "--count", "100")
    run(sys.executable, "-B", "pilot/check_publication.py")
    run(sys.executable, "-B", "pilot/check_host.py", "--count", "6", "--length", "80")
    print("== 15. The captured bytecode: regeneration, and the runs beside CPython", flush=True)
    python = python_3_13_14()
    if python is None:
        print("CPython 3.13.14 not found: step 15 SKIPPED, the check is incomplete.")
        raise SystemExit(2)
    run(python, "-B", "scripts/bytecode_dump.py")
    run(python, "-B", "scripts/bytecode_account.py")
    run(python, "-B", "pilot/check_bytecode.py", "--changed")
    run(python, "-B", "scripts/check_mutations.py")
    print("== Check passed", flush=True)


if __name__ == "__main__":
    main()
