#!/usr/bin/env bash
# Full project check. Run from any folder: bash scripts/check.sh
#
#   1. Build all modules. Any warning stops the build.
#   2. Axiom audit (module Audit): only propext, Classical.choice, Quot.sound.
#   3. Independent re-check of all public theorems and their dependencies by the nanoda checker.
#      The names are passed to the checker in chunks: the whole list does not fit on the command
#      line.
#   4. Reference frames from Lean are compared with the stored ones and with the Python code.
#   5. Bench of two processes with three routes: delivery and failure scenarios.
#   6. The Lean reference receiver of IC-PILOT-3 and IC-PILOT-6 (the stream of windows `Landing.windows`) and
#      the Python receiver on the same envelopes;
#      the JavaScript implementation, if node is present, on the full sets of the cases
#      without a limit. A test, not a proof about the Python or JavaScript programs.
#   7. The generated trees and code objects against the running CPython 3.13.14, and random scripts of
#      commands, with failures and lost processes, on that interpreter and on the Lean machine that
#      runs the same code objects. A test of the trusted primitives, not a proof about them.
#
# The result counts only with exit code 0.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== 1-2. Build and axiom audit"
lake build

echo "== 3. Independent check (nanoda)"
BIN="$(lean --print-prefix)/bin"
if [ ! -e "$BIN/nanoda_bin" ] && [ ! -e "$BIN/nanoda_bin.exe" ]; then
  echo "nanoda_bin not found in the toolchain: step 3 SKIPPED, the check is incomplete."
  exit 2
fi

mkdir -p .lake/audit
# The project modules and the list of public theorems are taken from Audit.lean.
ARGS="$(lake env lean scripts/ExportArgs.lean)"
MODS="${ARGS%% -- *}"
# Every file of proofs/ is an audited module (Audit itself is the audit).
FILES="$(cd proofs && find . -name '*.lean' ! -path './Audit.lean' | sed 's|^\./||; s|\.lean$||; s|/|.|g' | sort)"
LISTED="$(printf '%s\n' $MODS | sort)"
if [ "$FILES" != "$LISTED" ]; then
  echo "The files of proofs/ and projectModules of Audit.lean differ:"
  diff <(printf '%s\n' "$FILES") <(printf '%s\n' "$LISTED") || true
  exit 1
fi
NAMES="${ARGS#* -- }"
COUNT="$(printf '%s\n' "$NAMES" | wc -w | tr -d ' ')"
echo "Public theorems: $COUNT"
# The main results of the fixture must be among the exported theorems.
for T in fixture_all fixture_bound fixture_four_epochs fixture_link fixture_slack_small \
    fixtureN_all fixtureN_bound fixtureN_link epoch_slack_small; do
  case " $NAMES " in
    *".Host.Dispatch.$T "*) ;;
    *) echo "Missing from the export: $T"; exit 1 ;;
  esac
done
# The main results of the Python semantics as well.
for T in controller_start_composed core_start_composed endpoint_start_composed \
    Core_status_sem Core_status_bob controller_start_reachable \
    Program.controller_start_reachable Program.controller_receive_reachable \
    Program.controller_finish_reachable Program.controller_recoverPrefix_reachable \
    Program.controller_settle_reachable Program.controller_select_reachable \
    Program.controller_start_composed Program.controller_receive_composed \
    Program.controller_finish_composed Program.controller_recoverPrefix_composed \
    Program.controller_settle_composed Program.controller_open_composed \
    Program.controller_select_composed Program.provisionPair_composed \
    Program.controller_revoke_composed Program.controller_fail_composed; do
  case " $NAMES " in
    *".Host.Py.$T "*) ;;
    *) echo "Missing from the export: $T"; exit 1 ;;
  esac
done
for T in python_every_history pyHistory_eq pyProvisioned_eq history_world_bounded; do
  case " $NAMES " in
    *".Host.$T "*) ;;
    *) echo "Missing from the export: $T"; exit 1 ;;
  esac
done
# The joined history of the Python controller over all eleven commands (`Python.Joined`),
# with the call trees of `rotate`, `offer` and `release` (`Python.CommandTrees`).
for T in Joined.next_eq Joined.history_eq Joined.all_histories Joined.live_eq Joined.experiment_eq \
    Joined.pointwise Joined.bound Program.controller_rotate_composed \
    Program.controller_offer_composed Program.controller_release_composed \
    Program.prog_openWithReceipt Program.prog_handOver Program.prog_takeOver Program.prog_provision \
    Program.prog_newStore Program.prog_matches SourceBindings.dispatch_eq SourceBindings.program_eq \
    SourceContext.block_eq SourceRun.all_histories SourceRun.experiment_eq SourceRun.pointwise \
    SourceRun.score_eq SourceRun.bound Supported.not_stopped Supported.bad_not_supported \
    Supported.command_supported Supported.provision_supported Supported.history_supported \
    Supported.online_supported; do
  case " $NAMES " in
    *".Host.Py.$T "*) ;;
    *) echo "Missing from the export: $T"; exit 1 ;;
    esac
done
# The same histories from the captured bytecode of CPython (`BCRun`): no theorem below has a
# correctness of the executor or of a function among its hypotheses.
for T in all_histories history_sim history_ends online_history agree finishes \
    agree_ends finishes_ends never_wrong \
    step_exact exact_after history_exact online_exact \
    step_counted history_counted online_counted LostAnswer.whole_bytecode \
    client_fits client_boot network_eq pointwise score_eq bound; do
  case " $NAMES " in
    *" BCRun.Final.$T "*) ;;
    *) echo "Missing from the export: BCRun.Final.$T"; exit 1 ;;
  esac
done
for T in ticket_accepted takeover_refused; do
  case " $NAMES " in
    *".Stream.Host.$T "*) ;;
    *) echo "Missing from the export: $T"; exit 1 ;;
  esac
done
cat > .lake/audit/nanoda.json <<'EOF'
{
  "export_file_path": "export.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": [],
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF
# A command line of Windows holds 32767 characters, and the name list is longer, so the names are
# passed in chunks. Each chunk is exported together with all its dependencies and checked by a
# separate nanoda run; together the chunks cover all public theorems. An error in any chunk stops
# the script. At the end the number of checked names is compared. The module list is on the same
# command line, and `lake env` puts every argument in quotes: an argument costs its length and 3.
# shellcheck disable=SC2086
set -- $MODS
ROOM=$((32000 - ${#BIN} - 200 - ${#MODS} - 2 * $#))
if [ "$ROOM" -lt 2000 ]; then
  echo "The module list leaves no room for names on the command line."
  exit 1
fi
# shellcheck disable=SC2086
set -- $NAMES
PART=0
DONE=0
while [ "$#" -gt 0 ]; do
  PART=$((PART + 1))
  CHUNK="$1"
  COST=$((${#1} + 3))
  N=1
  shift
  while [ "$#" -gt 0 ] && [ $((COST + ${#1} + 3)) -le "$ROOM" ]; do
    CHUNK="$CHUNK $1"
    COST=$((COST + ${#1} + 3))
    N=$((N + 1))
    shift
  done
  echo "-- chunk $PART: theorems $N"
  # shellcheck disable=SC2086
  lake env "$BIN/leanexport" $MODS -- $CHUNK > .lake/audit/export.ndjson
  (cd .lake/audit && "$BIN/nanoda_bin" nanoda.json)
  DONE=$((DONE + N))
done
rm -f .lake/audit/export.ndjson
if [ "$DONE" -ne "$COUNT" ]; then
  echo "Theorems checked: $DONE of $COUNT. The check is incomplete."
  exit 1
fi
echo "Theorems checked: $DONE of $COUNT, chunks: $PART"

echo "== 4. Lean byte vectors and two local devices"
PY=python3
if ! "$PY" -c 'import sys; sys.exit(sys.version_info < (3, 9))' >/dev/null 2>&1; then
  PY=python
fi
"$PY" -B scripts/check_rules.py
"$PY" -B scripts/check_bindings.py
"$PY" -B scripts/check_ticket.py
lake env lean --run pilot/Vectors.lean | "$PY" -B pilot/test_pilot.py --from-lean

echo "== 5. Two processes, three routes: delivery, delays, restarts, corruption"
"$PY" -B pilot/test_link.py

echo "== 6. The Lean reference receiver against the Python receiver on the same bytes"
"$PY" -B pilot/test_receiver.py

echo "== 7. Whole-batch interface and session rotation"
"$PY" -B pilot/test_core.py
echo "== 8. Lost attempts, reserved blocks and lifetime accounting"
"$PY" -B pilot/test_lifetime.py
echo "== 9. Bounded transitions and public document bytes"
"$PY" -B pilot/test_documents.py
echo "== 10. Streaming issuance and rotation"
"$PY" -B pilot/test_stream.py
echo "== 11. Controller and interrupted store operations"
"$PY" -B pilot/test_management.py
echo "== 12. Policy checkpoints, prefix recovery and stream post-states"
"$PY" -B pilot/test_epoch.py
"$PY" -B pilot/check_stream.py --count 100
echo "== 13. Site publication and managed histories"
"$PY" -B pilot/test_publication.py
"$PY" -B pilot/check_stream.py --managed --count 100
"$PY" -B pilot/check_publication.py
echo "== 14. The translated controller beside the Python controller"
"$PY" -B pilot/check_host.py --count 6 --length 80
echo "== 15. The captured bytecode: regeneration, and the runs beside CPython"
# The code objects belong to one interpreter. Another version is not a failure of the proofs, but
# without this one the check is incomplete.
PY13=
for P in python3 python3.13 python; do
  if "$P" -c 'import sys; sys.exit(sys.version_info[:3] != (3, 13, 14) or sys.implementation.name != "cpython")' \
      >/dev/null 2>&1; then
    PY13=$P
    break
  fi
done
# The launcher of Windows: `python` there may be another version.
if [ -z "$PY13" ] && command -v py >/dev/null 2>&1; then
  PY13=$(py -3.13 -c 'import sys; print(sys.executable if sys.version_info[:3] == (3, 13, 14) else "")' 2>/dev/null \
    | tr -d '\r') || PY13=
fi
if [ -z "$PY13" ]; then
  echo "CPython 3.13.14 not found: step 15 SKIPPED, the check is incomplete."
  exit 2
fi
"$PY13" -B scripts/bytecode_dump.py
# The account runs both sets of runs beside CPython (without and with faults) and fails with them.
"$PY13" -B scripts/bytecode_account.py
"$PY13" -B pilot/check_bytecode.py --changed
"$PY13" -B scripts/check_mutations.py
echo "== Check passed"
