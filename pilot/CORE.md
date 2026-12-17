# IC Core evaluation · profile 6

Use this interface to measure whole batches of 256-bit keys between **two endpoints**.
The integration provides two ordered paths, trusted provisioning and an authenticated
application context. This is a local evaluation candidate. Use disposable secrets.
There is no claim of production storage security or availability.

For application batches before and after rotation see [Streaming keys](STREAM.md).
This separate opt-in mode requires an authenticated management path, including
for each issue request. It disables network grants. The examples below describe
the original grant modes.

## Reproduce

From the project root with Python 3.8+ and SQLite, run

```sh
python -B pilot/test_core.py
python -B pilot/benchmark_core.py --sessions 3 --blocks 11 --batches 2
python -B pilot/test_interop.py --strict
python -B pilot/link.py run --profile IC-PILOT-6 --strict-count --no-status --max-checks 100 --max-answers 100 --file pilot/vectors.json --out received-six
```

The first two commands use the batch API. The benchmark provisions disposable files,
generates its own inputs and checks every key and identifier locally. It prints only
counts, timings and environment information. Throughput includes rotation, round trips by
direct function call and opening the stores. The report excludes initial provisioning.
Frame volumes omit envelopes and network headers. The last two commands exercise the
underlying protocol with the JS peer and the file bench respectively. They do not run the
Python batch API over a network. Use a fresh output directory for the file bench.

## Contract

From Python with `pilot` on the module search path, import `create` and `Core` from
`core`. Use one owner per store. Never log keys, raw seeds or intermediate material.

- Call `create(store, anchor, role, seed, session, limit=L)` on each endpoint. Use distinct
  private paths. Roles are `alice` and `bob`. Provision the same fresh 2272-byte secret
  and a unique nonzero eight-byte public session label. Set the same positive check
  limit on both sides. Provisioning does not compare peer configurations.
- Open each side with `with Core(store, anchor) as endpoint`. A batch store rejects the
  general endpoint interface, including the general bench commands. The two interfaces
  share the wire format. Coordinate the batch policy separately and use dedicated peers.
- Alice calls `plan(blocks, keep_rotation=True)` for local sizing, then `start()` once per
  refill. Send the two returned byte strings on separate ordered routes. Bob calls
  `receive(routes)` on a complete pair. Forward a returned ACK to Alice's `finish(ack)`.
  Only the first candidate matching a pending name is compared. An unrelated name
  consumes strict budget but leaves the wait open. Only one attempt may be pending.
  Discard a timed-out wait with `discard_pending()`. A restart discards the wait too.
  No discarded parent is restored.
- Alice calls `issue(blocks, keep_rotation=True)` with 1 to 250 payload blocks.
  One more whole block carries the grant. Each payload yields 32 keys in wire order.
  Keep four whole blocks for a rotation when requested. Insufficient reserve causes
  `NotReady` before spending any payload. This policy is local to Alice.
- Pass **only** `batch.grant` to Bob. Bob calls `fetch(grant)`. Each endpoint returns a
  `Batch` with `identifiers`, `keys` and `grant`. Bob derives all identifiers from
  authenticated names in the opened grant, in ascending order and then part order.
  No external list can select keys. Verify the expected session, peer, purpose and
  identifiers over the application's authenticated channel before use. A valid grant
  can still be delivered out of order. Never serialize the entire batch.
- The two releases are separate transactions. There is no atomic delivery across devices.
  A malformed frame can raise `ValueError`. A well-formed rejected grant returns
  `None` and spends its eligible carrier if available. A replay cannot fetch the batch again.
  If an authenticated grant names a missing payload, Bob retires and releases nothing.
  A crash after commit can lose the result. Never roll a database back or retry a lost
  release as though it had never happened. Compare `status()["released_keys"]` with
  an independent application ledger and quarantine uncertain deliveries.
- A complete set with a missing receiver mask is an ordinary refusal: one strict check is
  spent, no ACK is formed and nothing else changes. Bob keeps serving other names. A
  duplicate or an injected set therefore costs one check of the limit, and an injected set
  under a live name also spends that mask. If Alice later sends that name she gets no ACK;
  discard the wait with `discard_pending()` and continue with the next parent. Explicit
  retirement with `retire()` stays final. The continued game is SOUNDNESS section 3.22.
- Limits count complete sets at Bob and parsed confirmations at Alice. They are local
  ceilings. A reserve can become unusable before either limit. The implementation
  does not estimate the safety of a site, detect shared infrastructure or promise uptime.

## Planned rotation

Drain outstanding grants before rotation. With no pending sending and four unused blocks,
Alice calls `offer_rotation(new_store, new_anchor)`. Transfer the result's `document`
to Bob's `take_rotation(ticket, new_store, new_anchor)`. On success, open Alice's new
store and call `activate(receipt, previous_session)` with Bob's returned document and
the old label. Check for `opened` before continuing. Validate both new session labels.
The old sessions stay closed. A repeated offer with the same paths recovers a recorded
ticket. The explicit `again=True` path uses a new carrier. It needs a spare fifth block.
Follow the [rollover rules](SPEC.md) on interrupted or refused transitions.

## Rotation-first evaluation

For a new pair only, pass the same optional `rotation_starts=S` to both calls to
`create`. Set S between 4 and 2^63-1, with a check limit large enough for the workload.
Omitting this parameter preserves the original allocation policy. Mode 2 stores require
this version of the batch reader. The setting and caps carry over to the next session,
where counters start afresh. Peers do not negotiate this setting.

1. Complete Alice's first three attempts (names 8, 9, 10) as Bob's first three checks,
   in order for the positional result in section 3.24. Record the count at acceptance
   of 10. If it exceeds three, that experiment falls outside the positional result.
   Insertion of additional checks cannot generally be prevented by the operator.
   The bounded control experiment below selects by name instead. Alice cannot replace a failed prefix by later credits. On
   `prefix_failed`, retire and reprovision. This also applies to a restart during
   a prefix wait. The ordinary continue-after-timeout rule applies after the prefix.
2. Each start removes the parent and debits the persistent start allowance in the
   same transaction. Neither a timeout nor reopening refunds it. `remaining_starts`
   reports the allowance on Alice. `remaining_checks` and `remaining_answers` remain
   separate. The application must bound the total number of sessions externally.
3. The first three blocks stay private even with `keep_rotation=False`. That setting
   allows spending the last non-reserved carrier. Use `keep_rotation=True` to hold
   four blocks including a ticket carrier. Bob refuses reserved grant and ticket
   carriers before spending them. Grants cannot release the three reserved blocks.
4. Use the rotation procedure above. The ticket must select exactly the three
   reserved names. The local material comparison in `test_lifetime.py` exercises
   this selection across five rotations with a missing send in each session.

Run the model calculator with caps fixed in advance. For example,

```sh
python -B pilot/lifetime.py --sessions 1000 --checks 1048576 --starts 1048576 --target 96
```

This uses S as a conservative upper bound on missing slots, including during a
restart. Never subtract Bob's checks from Alice's starts to estimate losses. The
two counters need not describe the same attempts. The result uses exact integers
and returns exit 0 at or below the target, 1 above it and 2 for invalid arguments.
Zero inputs are mathematical boundary cases. A null bit count means zero model
error. A null maximum means the model assigns no cost per session. The result
excludes control messages and storage. See [the full assumptions](../SOUNDNESS.md#324-lost-slots-and-rotation).

For new disposable pilot pairs use [marker 4 with the local controller](CONTROLLER.md).
The marker 3 chain below remains a separate legacy experiment.

## Bounded control chain

On a fresh pair set both `rotation_starts=S` and `session_cap=H` in `create`.
Use identical options on both sides. H includes the terminal session and must be
a positive signed 64-bit integer. For H above one, both the start and check limits
must be at least four. The new store marker is 3. A reader for the previous policy
must reject such stores. There is no conversion of existing stores.

* In each of the first H-1 sessions collect names 8, 9, 10 and 11 in order. The
  first three supply the new secret, and 11 is the only permitted ticket carrier.
  Extra receiver checks may precede or separate those credits. They spend checks
  and can still exhaust masks. Lose a required credit and the chain must stop.
* Check `control_only`, `remaining_rotations` and `can_offer_rotation` in `status()`.
  No grants or application releases are permitted in a control session. Recover
  the same offer at the same paths if needed. A second seal is refused. Call
  `take_rotation` only as part of an agreed offer. The model excludes unsolicited
  pre-offer comparisons. Use trusted coordination and isolated disposable stores.
* Session H cannot open a successor. It may use the rotation-first batch interface
  with `keep_rotation=False`. No bound on that application's traffic follows from
  the control chain. A fresh provisioning starts a separate horizon.
* A complete set at or below Bob's last accepted name costs a check and returns
  no ACK without touching a mask. The high-water mark advances on acceptance only.
  This rule relies on ascending starts and no concurrent refill. A timeout alone
  cannot classify a loss. The filter does not solve arbitrary delayed delivery.
* The cap is local to a store lineage. Restoration or forking of the database
  and its local anchor can defeat it. It is not hardware rollback protection.

For H=1001, budget the first 1000 transitions with

```sh
python -B pilot/lifetime.py --documents --sessions 1000 --checks 1048576 --starts 1048576 --target 96
python -B pilot/test_documents.py
```

The formula in [section 3.25](../SOUNDNESS.md#325-control-sessions-with-documents)
is for a stopped, control-only model. The tests check the implementation on examples.
Only the full protocol review can establish whether a deployment meets the model.

## Assurance boundary

[The proof map](../SOUNDNESS.md) describes online replacement of source material,
the two-root grant adapter, the local missing-mask decision and the continued game after it
(section 3.22). The batch API,
SQLite transactions, key storage, transport, generator and consumer are tested or
assumed separately. A counter file on the same disk is an evaluation aid. Restoring
both files defeats that protection. SQLite stores plaintext secrets and Python does
not guarantee erasure. Before deployment require independent cryptographic review,
verified entropy, application binding, protected persistence, crash and rollback
testing on target hardware and evidence for the route and edit assumptions.
