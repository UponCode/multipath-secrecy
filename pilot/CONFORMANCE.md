# Scope of marker 4 correspondence

For the system claim and assumptions see [SOUNDNESS](../SOUNDNESS.md#326-streaming-issuance-and-rotation).
Run the [controller](CONTROLLER.md) with disposable inputs only.

## The same decision trees

[StreamRules.lean](../proofs/StreamRules.lean) gives total rules over natural
numbers. The compiler lowers them to a small expression language with the
operand order of Python's conditional expression. Its semantics evaluates an
integer literal or argument, or selects one branch by strict integer comparison.
`Dispatch.compile_correct` holds for every input and tree. [EmitRules.lean](EmitRules.lean)
prints this fragment as [stream_rules.py](stream_rules.py). The public build
executes the emitter and checks the whole source file, normalizing only CRLF.
Use `python -B scripts/check_rules.py --write` after rebuilding a deliberate
rule change. The checker without that flag is read-only.
[scripts/rule_ast.py](../scripts/rule_ast.py) additionally translates the
six return expressions parsed with Python's ast module into the checked
suffix of [RuleSemantics.lean](../proofs/RuleSemantics.lean). It rejects
other statements, operators and signatures. For the resulting syntax the
six exactness theorems characterize every possible evaluation on natural
numbers under a branch-selective operational semantics. Defaults have
already been applied. Trust remains in AST extraction and the runtime.

| Python function | Ordered inputs | Established property |
| --- | --- | --- |
| receive_action | floor, checks left, name, mask present, tag matches | Exhaustion, counted refusal, consumption on failed verification, consumption and grant. `action_cases`, `preliminary`, `spend_exact`, `gate_exact`. |
| answer_action | answers left, active name, answer matches | Only a live comparison with positive budget consumes the opportunity. Success additionally requires matching bytes. `first_answer`. |
| fence_floor | current floor, settled ID | Maximum of both. `fence_max`. |
| at_least | current mark, recorded minimum | True exactly at or above the minimum. `mark_ok`. |
| batch_ok | same IDs, same count, correct widths, same bytes | All four checks must pass. `batch_exact`. |
| may_publish | revoked, owner allowed, epoch valid, serial valid, marks valid | Refuse revoked state or any missing condition. `publish_exact`. |

The Boolean inputs are integers 0 and 1. The stream paths in
[oem_pilot.py](oem_pilot.py) use the first two functions inside the transaction.
The preliminary call avoids a lookup on stale names. The actual comparison is
computed only with an available mask. Codes 0, 1, 2, 3 mean exhausted, counted
without consuming, consumed without a grant, and consumed with a grant.
[core.py](core.py) uses the third function to update the floor. On opening an
anchored store the last function compares marks before incrementing the mark.

## Transaction effects in Lean

[StreamMachine.lean](../proofs/StreamMachine.lean) models public names,
consumption, child names, credit insertion, counters, outstanding and live
positions. `receiver_exact` identifies the actions' effects with the gate
specification, including a missing mask. `project_exact` relates this richer
machine to `traceGate` for arbitrary finite receiver event lists. Its tag flag
is combined with the current mask inventory before projection.
`answer_exact` covers sender effects. `one_comparison` rules out a second live
comparison after a charged first answer and a faithful reopen. It says nothing
about restoring old storage. `serial_exact` extends equality to serial lists of
commands. Both sides share the start, settlement, restart and refusal rules.
Only receiver decisions and answer handling are independently related here.
A settlement command presupposes a completed barrier. Name selection and list
effects are abstract operations, not a SQL semantics.

`validate_iff` proves the trace validator accepts exactly histories whose
recorded public snapshots match every projected post-state of the abstract
machine for the supplied commands. Snapshots list both inventories and both
credit sets in sorted order with explicit lengths. The abstraction omits bytes,
timing, the actual file marks, client identity, release, rotation and revocation.

## Checking the running program

From the repository root, after `lake build`:

```text
python -B scripts/check_rules.py
python -B pilot/check_stream.py --count 20000 --seed 15122026
python -B pilot/check_stream.py --managed --count 20000 --seed 15122026
python -B pilot/stream_traces.py --count 100000 --jobs 6 --seed 15122026
python -B pilot/test_epoch.py
```

[check_stream.py](check_stream.py) records public name sets and counters
directly from the actual Core and its disposable SQLite state at each event.
[CheckStream.lean](CheckStream.lean) reconstructs the initial honest prefix,
maps events, and runs the proved validator. An interruption before commit
discards the command. Later cuts keep it. An Alice restart additionally clears
the volatile comparison in unmanaged stores. The managed run preserves a
live control send, checks recovery row names and models refusal to settle
a control name. The schedule generator replaces duplicate traces to reach
the requested distinct count. Its event totals include repeated schedules. An early ticket is a
refusal here. Inputs include the delivery source class, whether an answer is
correct and the injected interruption point. They are test labels, not
inferences from the observed output. Honest fixtures assume correct bytes
whenever the corresponding mask is present. Made-up unrelated inputs are
expected to fail. A false acceptance would fail this test, which does not
estimate its probability. In-memory SQLite and simulated publication are used
for scale. Exact retry bytes, controlled release, site checkpoints,
rotation and real subprocess exits have separate tests.

## Registered pairs

[StreamPublication.lean](../proofs/StreamPublication.lean) models a serialized
site record. `authorization` connects the emitted decision to the order on
epoch, command serial and marks within an epoch. `monotone` covers every finite
list of updates, including interrupted transactions with no effect.
`no_earlier` rules out a smaller serial. `overtaken` excludes a previous
distinct owner at the new owner's state. `revoked_stays` covers permanent
site retirement. `local_first` assumes the local write committed and shows
that a failed notification cannot re-enable the local pair and a successful
retry stops the site entry. This model does not simulate a rollback of the
ledger itself, simultaneous storage writers, or failures of local persistence.

`python -B pilot/check_publication.py` records actual successful and refused
ledger operations while the controller releases batches and rotates through
four epochs, including revocation. The Lean driver checks decisions and
the projected site row and spent set after every operation. Stamps and owners
are replaced by equality-preserving integer indices. No key material is logged.
This checks the site effects of a handoff, not the cryptographic bytes of the
handoff or atomicity across databases.

[StreamCommit.lean](../proofs/StreamCommit.lean) models a single durable
registry entry. It adds exact history matching, an ordered sequence of
guards and a provisional primary-key insert for every block. The list
order used for the uniqueness test is immaterial to the set of keys.
`insert_exact` connects individual inserts to batch disjointness.
`transaction_exact` and `trace_exact` connect those abstract transactions
to the ledger decision and response list. `transaction_no_repeat` covers
all finite sequences with lost responses, atomic failures and rotations.
It concerns (epoch, name) within one pair. It assumes faithful translation
of arguments, attribution of each response to a committed batch, and one
serialized authority. It does not establish byte uniqueness or availability.
The check includes owner replacement in an epoch and refused publications.
`stopped` distinguishes the in-memory stop from the two durable writes.

## Registered release responses

[scripts/release_ast.py](../scripts/release_ast.py) accepts the nine
statements of Controller.release as a sequence of primitive operations.
Every recognized pattern includes its arguments and exceptional branches.
The build checks that sequence against the program in
[StreamReturn.lean](../proofs/StreamReturn.lean). Unrecognized syntax stops
the check. The two local calls supply batches or interrupt. The contracts
require immutable inputs, correct shape and payload checks, no continuation
after failure, and a successful site commit before returning a batch.
Administrative effects, including a failing operation's revocation, are
separate entries in site order. Local effects before the site call are
not represented. The returned data projection consists only of public IDs.

* `exact_return` and `post_exact` identify the response and site state,
  respectively, under those contracts. A lost reply does not undo a commit.
* `trace_ids` identifies all decoded (label, name, slot) triples with the
  expansion of returned blocks from the site model. `trace_length` counts
  32 slots per block and `no_repeated_slot` excludes duplicate triples for
  any finite trace from one initial entry.
* `adjacent` joins two traces given an upper bound on labels of the first
  range. The registry checks the upper bound and exact epoch offset at a
  release. Initial disjoint reservations and honest storage are required.

The four-epoch fixture additionally compares the 256 public IDs actually
returned by Python with the spent rows read back from SQLite. It uses one
successful batch per epoch and no lost replies. [CheckSlots.lean](CheckSlots.lean)
checks the decoded triples. The Python fixture enforces fixed-width lowercase
hexadecimal encoding. The projection does not inspect secret values.

## The translated controller

[scripts/host_ast.py](../scripts/host_ast.py) goes further than the three
checkers above: it translates 81 methods of [controller.py](controller.py),
[oem_pilot.py](oem_pilot.py), [core.py](core.py) and
[site_ledger.py](site_ledger.py), statement by statement, from the Python
syntax tree into [HostSource.lean](../proofs/HostSource.lean). The build
regenerates that file and compares it with the current source; `--write`
accepts a deliberate change. Unknown syntax is an error. Decorators and
argument lists are compared as well.

A leaf of the translation is one SQL statement, one file operation or one byte
comparison. Its meaning is written by hand in
[scripts/host_table.py](../scripts/host_table.py) and
[scripts/host_lifecycle.py](../scripts/host_lifecycle.py). Thirty-two further
functions keep a hand-written meaning and are locked by the SHA-256 of their
text, with the Lean name of that meaning recorded beside each: the transaction
wrapper, the hash class, the envelope cuts, the anchor file primitives, the
identifier encoding and the single-row queries. A call from a translated method
to a project function that has neither a translation, nor a lock, nor a
recorded reason for being unreachable in this profile stops the build.

On top of that generated file, [SOUNDNESS §3.27](../SOUNDNESS.md#327-the-program-of-the-controller-against-the-specification)
states what is proved: `every_history`, that for every admissible finite
execution what the program shows is the shown part of one history of a
specification of the pair. The fault model is part of the statement: every
storage operation may refuse, write late, lose the process, or lose the process
after writing. [HostRun.lean](HostRun.lean) executes the same translated
controller with the profile-6 byte functions, and
[check_host.py](check_host.py) compares its results and the whole contents of
the stores, the policy and the site row with the Python controller on the same
random scripts.

For the nine operations of `Controller.release` the contracts named above are
no longer only contracts:

| Operation | Python | What stands behind it now |
| --- | --- | --- |
| authorize | `_authorize` | Translated, including its own site call; the policy row comes from the locked `_row`. |
| select | `_select` | Translated, including the refusal of anything but the next credited names of the receiver. |
| issue | `issue_local` | Translated; the identifiers come from the locked `_ids` and the count from the locked `_count`. |
| checkSender | `_matches` | Translated: the types, the exact request, the expected identifiers and the key count. |
| fetch | `fetch_local` | Translated, on the receiver's own store. |
| checkReceiver | `_matches` | The same translated comparison, on the fetched batch. |
| agree | `_agree` | Translated; the decision is `batch_ok` of the table above, over equality of identifiers, counts, widths and key bytes. |
| publish | `_publish` | Translated, with the checkpoint update and the site call; `witness_sat` proves that call is one transaction of the registry model. |
| give | `return issued` | Translated; `program_keys` and `program_shows_once` are the consequences for what is given out. |

What the locked texts still carry is listed with them: the decoding of a
response into fixed-width hexadecimal fields, the single-row reads, and the
byte layouts themselves, which are tested against the reference vectors.
In Lean, `Host.HashBridge.hash_eq` and `tag_eq` relate the accumulator and the
byte tag to the bit-level Toeplitz definition. In particular, `round_eq`
identifies `profile6.roundTag` with the tag using `Post.wideHash` for a
1104-byte key, a 16-byte pad and a 1088-byte input. The correspondence between
the executing Python implementation and those Lean functions still relies on
tests and trust in the translation.

## Remaining trust

There is no general correctness theorem for CPython, the printer and parser,
the bindings between SQL and these arguments, the database, the filesystem,
or the recording and command projection. The proofs cover a specified
expression semantics, abstract effects, and the translated statements of the
section above over a named fault model. Generated-source equality, the locked
texts and validated traces connect these to actual code at different levels. They do
not construct an admissible probabilistic strategy for every network history.
For one fixed client of four epochs, [SOUNDNESS §3.28](../SOUNDNESS.md#328-four-epochs-of-the-fixed-client)
proves that the runs of the translated controller agree with the real side of the
game and bounds the difference from its ideal side. That result is about the Lean
translation with the Lean byte functions and one command sequence without storage
faults. [SOUNDNESS §3.29](../SOUNDNESS.md#329-any-admissible-number-of-epochs-of-the-fixed-client) states the same for
a pair provisioned with any admissible session cap, with the client generalized to `n`
epochs (`fixedN n`).
Do not extend the numerical bound to other clients or to arbitrary deployments
on this evidence.
