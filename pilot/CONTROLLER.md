# Local evaluation controller for marker 4

Use only disposable data. This is one serialized trusted process with access to
both devices and both copies of each application key. It is a reference for
integration, not a remote service or a two-host security boundary.

## Authority and provisioning

* The operator owns the controller, private directories, label registry, clocks,
  client authentication, access control, revocation and incident response.
  Preallocate disjoint intervals [label, label + sessions) across all pairs.
  Preserve the registry across reprovisioning. The local example checks range
  and increment. The optional site ledger enforces disjoint local allocations.
* Call `provision_pair` once per new root. It samples one new profile 6 seed
  with Python's OS-backed random source. The two databases receive the same
  seed. Each start samples 2192 additional bytes. Uniform independent samples
  are a model assumption. Validate sources, route separation and permissible
  edits at the site. Never reuse a seed, restore a directory or clone stores.
* Install a separate root per pair, principal and purpose. Keep the returned
  pair identifier in trusted configuration. The controller pins both store
  identities and roles, the label and epoch in `policy.sqlite`. Protect this
  file, the entire directory and all staging paths against replacement.
  Do not mix files, including successors. Pins detect accidental mismatches.
  They do not authenticate arbitrary file contents.
* Only the controller may hold Core handles. Admit one operator at a time.
  Obtain the client and purpose from authenticated policy, never from a packet.
  Bind each authorized operation and its arguments to its original request
  serial. The dispatcher must not mint a new serial on replay. Only the exact
  next serial is valid. A serial is reserved before the device action, even
  if a later precondition fails. `status()[0]` returns the last reservation.
  Serials continue across rotations. `revoke()` is an admin-only irrevocable
  stop for the pair. Neither credentials nor a transport are implemented here.

## Disposable example

Run from the pilot directory. The helper below creates **new** local commands.
A real dispatcher must preserve the authenticated original serial on retries.

```python
from pathlib import Path
from tempfile import TemporaryDirectory
from controller import Controller, Request, provision_pair

with TemporaryDirectory() as tmp:
    root = Path(tmp) / "evaluation"
    pair = provision_pair(root, "fixture", "test", (71).to_bytes(8, "big"),
                          limit=16, starts=16, sessions=2)
    with Controller(root, pair) as c:
        def new():
            return Request(pair, "fixture", "test", 0, c.status()[0] + 1)
        for _ in range(5):
            frames = c.start(new())
            ack = c.receive(new(), frames)
            if ack is None or not c.finish(new(), ack):
                raise RuntimeError("incomplete fixture")
        batch = c.release(new(), (12,))
        if len(batch.keys) != 32:
            raise RuntimeError("unexpected size")
        ticket = c.offer(new())
        c.rotate(new(), ticket)
    with Controller(root, pair) as c:
        if c.status()[1]["generation"] != 1:
            raise RuntimeError("epoch not advanced")
```

* Dispatch `release` only for the ordered prefix of application IDs credited
  to Alice. The controller derives Bob's request from the actual local issue,
  checks the session, generation, ordered names, ID sequence, key count and
  key lengths independently on both results and compares the payloads before
  publication. A registered release also checks that the eight-byte session
  label is the reserved low label plus the current epoch and within range.
  Return a single local batch only after publication. Do not transmit it.
  The first four starts are reserved even in the final epoch. Lost results
  burn their allocation. No exactly-once delivery or joint transaction is
  promised. A Bob-only block stays inaccessible through this selection rule.
* Resolve an application timeout through `settle(request, status()[1]["outstanding"])`
  only for the current nonempty position. Serialize resolution with ACK
  handling. A lost response permits a fresh administrative settlement only
  while that exact position is still outstanding. An invalid first ACK or a
  reboot can remove the application comparison without clearing the durable
  name. For 8 to 11 follow [required control sends](#required-control-sends).
* Drain requests before `offer`. It persists the issuer document and closes
  Alice. The controller pauses round delivery. `rotate` compares the candidate
  against this exact offer before freezing Bob or calling `take_rotation`.
  No outside ticket path is permitted. Receipt and activation notices stay
  local. On success close and reopen the controller. If interrupted, reopen
  the pinned root, inspect the epoch and states, use only the recorded offer
  and the same destinations if still in the old epoch. Do not provision a
  second successor from snapshots. An ambiguous or failed activation, damaged
  file, missing reserve or unresolved transition requires retirement.
  External traffic can still prevent progress or exhaust budgets.

## Managed stores and the site ledger

This revision requires a new controller root. Never upgrade an old policy in
place. Provision a new pair with an independent seed and interval. Do not run
a previous reader or raw Core commands against managed databases. The managed
format keeps private recovery material for 8 through 11. Restrict the process,
all databases, temporary files and backups to the same trusted owner.

A controller records both committed device marks at provisioning, open, and
before returning successful device commands. Changing epoch atomically
replaces the binding and both minima in the policy. The endpoint compares
the minimum before increasing its own mark. A restored device behind a
current policy is refused, including a one-step rollback. This assumes
exclusive ownership, faithful monotone device updates and no outside writer.
Without a separate witness the policy itself can be restored together with
the devices. A file identity does not detect that.

For site testing, the site operator creates an independent ledger **once**.
Keep it outside every pair root and its restore domain. Use a single ledger
for the whole namespace, and the same trusted absolute path for every open.
Do not take this path from the request.

```python
from site_ledger import create_registry
# Once, by the site owner, in a separate trusted location
create_registry(site_path)
# Each provisioning, including replacements
pair = provision_pair(root, client, purpose, label, limit=q, starts=s,
                      sessions=h, registry=site_path)
with Controller(root, pair, registry=site_path) as controller:
    serial, sender, receiver = controller.status()
```

The ledger reserves the entire interval before generating the seed. It keeps
intervals even after retirement or failed setup. It rejects an overlapping
allocation, missing binding, revoked pair, earlier epoch or serial, and lower
marks in the same epoch. A registered pair cannot omit the ledger. Each
successful result is withheld until its checkpoint is published. Stop and
close the controller after any I/O error. Reopen against the current ledger
and reconcile serials. The ledger is an **optional SQLite reference**, not
independently protected hardware. If omitted, label allocation is external
and protection stops at the local policy. If the ledger can also be restored
or duplicated, reuse is still possible. Concurrent owners are unsupported.
Private file tampering, physical erasure and protection of the monotone
authority must be handled and evaluated separately.

If provisioning was interrupted, quarantine the incomplete root, stop all
owners and check the exact root and staging paths against operator inventory.
Never complete it by transplanting files. Retire its seed and label range,
include journals, staging files and backups in the site's approved media
sanitization procedure, and remove the failed directory only after verifying
its identity. Filesystem deletion alone does not guarantee erasure. Do not
remove or reset the site ledger. Use a new root for the replacement.

## Ownership and revocation

Use a fresh controller pair and the current registry schema for evaluation.
Older schemas without history stamps and the spent table are incompatible. Preserve all
previous reservations and allocate a disjoint range. Never replace an existing
authority with an empty database to regain access to an old pair.

For a registered pair, opening a current copy claims a new random owner
identifier in the site transaction. A claim can displace an existing owner.
Authorization and final publication require the current identifier. A
superseded operation can lose an allocation but must not return it to its
caller. Close a displaced controller immediately. There is no protection
against cloning the authority, sharing live process memory, or bypassing
the controller. Unregistered pairs still require externally exclusive use.

Numerical marks alone do not identify a unique history. Earlier schemas
could publish duplicate batches from divergent local copies even with an
intact ledger. A registered policy now stages the current and next stamp in
the checkpoint transaction. A claim must match one of these at the site.
Every publication matches the current stamp and commits a fresh one. A
release additionally inserts every (pair, epoch, block name) into an
append-only table in that same transaction. A conflict rolls back the whole
transaction and the caller receives nothing. Keep this table for the life
of the registry and budget one row per released block. Never clone pairs.

An administrative revocation disables the handle before attempting the local
commit. It attempts site notification even when the local write fails. If that notification fails, keep the root quarantined
and retry opening the revoked root against the original registry. Opening
repeats the stop notification and always refuses access. Confirm the site
row before disposing of the policy. Until synchronization, other copies
cannot be assumed revoked. If the local commit itself failed, isolate all
copies and verify both records independently. A mismatch during release or
activation keeps the original error reason even when notification fails.
If both writes are unconfirmed, the in-memory stop alone will not survive
a restart. Quarantine all copies, retry revoke on the disabled handle if
possible, and require durable confirmation before disposing of the root.
Without a registry only the local write can persist a stop.

After rotation verify successor activation, policy depth and the site
checkpoint before retiring old storage. Stop all handles, inventory both
old device databases, anchors, staging files, journals and snapshots, then
sanitize only the retired generation under the site's storage policy.
After confirmed retirement of a pair include every generation and local
policy, following the same inventory procedure. Keep the site record and
reservations. Record independent verification of media sanitization.
A closed database can still contain unused secrets.

Writable connections request SQLite secure_delete=ON. A disposable regression
checks for literal released values in the two main database files. Neither
that observation nor row deletion establishes erasure from rollback journals,
WAL files, snapshots, caches, process memory or storage media.

## Required control sends

For IDs 8 to 11 a timeout must not silently discard the pair. On restart first
reconcile storage. Inspect the current outstanding position. With the same
epoch and a live comparison, call `recover_prefix(new_request)`. It returns:

* Two original route frames when Bob has not processed the send and the mask
  remains. Retry these identical frames on their original respective routes
  only if the unread-route assumption holds across the **union** of all copies.
  Never switch paths, resample or expose both frames to an untrusted relay.
  If this cannot be guaranteed, retire instead. A new presentation still costs
  a check. Authorize the retry through the same trusted controller.
* A byte string when Bob already accepted. This is his saved original ACK.
  Use `finish(new_request, saved_ack)`. No second receiver check is needed.
  The first comparison, right or wrong, removes the sender recovery row in
  the same transaction. A comparison that did not commit returns no result.

Re-read status after any uncertain outcome. Never apply a result twice.
If the name is still outstanding but recovery is impossible, a site operator
must explicitly authorize `settle(new_request, position, retire_pair=True)`.
This permanently revokes the pair. A normal settlement on these names is
refused before moving the floor. A lost mask, wrong first answer or exhausted
budget can still force retirement. For application names continue to use
ordinary fenced settlement. Recovery files can contain both route frames
or an ACK. Never log them. Database row removal is not secure erasure.

## Offline recovery

Close all owners after any I/O error. On every normal open the database mark
must match the anchor. A newly provisioned stream anchor stores a public random
store identity and its decimal mark. Old numeric stream anchors still require
equality and cannot use this procedure. Older software cannot open new anchors.

For a known interrupted publication only, verify the store path and its own
anchor against trusted inventory. Verify role, current eight-byte session and
zero-based epoch independently. As an exclusive offline operator call
`oem_pilot.recover_stream_anchor(store, anchor, role=role, session=label, depth=epoch)`.
It requires SQLite integrity, a matching identity and exactly one step of
lag. It logs the target in `stream_repairs`, expires old handles and publishes
the committed mark. The log is an intent. If publication failed again it may
contain more than one row for a target. If marks agree just reopen. The repair
never reduces either mark, rolls back a device or returns an interrupted output.
Reconcile both sides before resuming. Continue from durable state. Recover
control sends as above, fence outstanding application sends and discard lost
batches. Never reconstruct keys from backup.

Ahead, missing, unrelated, ambiguous or malformed anchors and larger gaps are
not repairable here. Retire on unresolved mismatch. This assumes trusted files,
atomic replacement and no simultaneous writer. SQLite FULL and a flushed
temporary file are not a power-loss certification. Joint rollback of database,
policy and anchor, clones, filesystem reordering, privileged modification and
secure erasure require external controls and tests on the actual platform.

## Mapping a serial history

For the local projection in `proofs/StreamAccounting.lean`, start a span for
each committed start. Separate background spans have no target. Model each
complete, eligible presentation as an arrival in order. Its validity flag
includes verification and presence of a usable mask. Its attribution flag
comes from the experiment's delivery history, not from an untrusted name.
Duplicate and unrelated checks consume budget too. A malformed input rejected
before counting, an uncommitted write and an open without a check add no
charged arrival. A committed check counts even if its output was lost.
An exhausted budget admits no more checks.

Close a start on matching confirmation or settlement. With a genuine matching
confirmation the receiver floor already covers the name, so the final fence
is redundant. Without such evidence require Bob's durable fence before moving
on. After a committed fence and before settlement serialize recovery, charging
any stale traffic as background. A timeout alone leaves a span incomplete.
Classify a start as processed once if an attributed presentation reached a
charged check within its span, even if refused. Otherwise classify it as missing
only after exclusion. A queued late arrival cannot reopen it. Unresolved starts
at shutdown need explicit exclusion or separate accounting. A discrepancy such
as a false confirmation is not a successful normal close in this projection.

`balance` bounds processed starts by all charged checks q and missing starts
by all starts S. Use the full configured cap Q for q and S for the loss
allowance l in the conservative calculator. Do not deduct background checks
or guess losses from ACK counts. This proves a counting rule, not that a given
packet history admits the attributed strategy of the probabilistic theorem.

See [the correspondence checks](CONFORMANCE.md) for the generated module and
validation of individual post-states.

## Reproduction from the repository root

```text
python -B pilot/test_management.py
python -B pilot/stream_traces.py --count 100000 --seed 15122026 --jobs 6
```

The first suite includes eight subprocess exits at real file boundaries,
interrupted repair, stale owners, a re-opened handoff and refusal cases.
The extended run uses deterministic event schedules in batches of 2500
and fresh disposable protocol inputs. It runs Core on in-memory SQLite with
file marks in memory. Each trace begins after zero through four honest exchanges.
After each event it compares counters, floor, both mask and credit ID sets,
durable outstanding name and volatile comparison with an independent Python
set model. The sampling includes rejected early tickets and interruptions
before commit, after commit and on either side of publication. Valid handoffs
are exercised separately. The fixture expects unrelated inputs to fail and
uses public names only. It does not measure a cryptographic error probability,
compare secret values across the two models, or prove a Python refinement.
