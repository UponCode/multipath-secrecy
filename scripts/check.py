"""Full check for hosts without Bash. Keep the stages in sync with check.sh."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]


def run(*argv, **options):
    return subprocess.run(argv, cwd=options.pop("cwd", ROOT), check=True, **options)


def output(*argv):
    return run(*argv, stdout=subprocess.PIPE).stdout


def chunks(names):
    batch = []
    used = 0
    for name in names:
        if batch and used + len(name) + 1 > 20000:
            yield batch
            batch = []
            used = 0
        used += len(name) + bool(batch)
        batch.append(name)
    if batch:
        yield batch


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
    # The main results of the fixture must be among the exported theorems.
    final = ("fixture_all", "fixture_bound", "fixture_four_epochs", "fixture_link",
             "fixture_slack_small", "fixtureN_all", "fixtureN_bound", "fixtureN_link",
             "epoch_slack_small")
    missing = [t for t in final if not any(n.endswith(".Host.Dispatch." + t) for n in names)]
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
        for i, batch in enumerate(chunks(names), 1):
            print("-- chunk %d: theorems %d" % (i, len(batch)), flush=True)
            with (path / "export.ndjson").open("wb") as out:
                run("lake", "env", str(exporter), *mods, "--", *batch, stdout=out)
            run(str(checker), "nanoda.json", cwd=path)
            done += len(batch)
    if done != len(names):
        raise RuntimeError("incomplete independent check")
    print("Theorems checked: %d of %d" % (done, len(names)), flush=True)
    print("== 4. Lean byte vectors and two local devices", flush=True)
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
    print("== Check passed", flush=True)


if __name__ == "__main__":
    main()
