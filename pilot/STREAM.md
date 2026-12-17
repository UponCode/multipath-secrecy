# Streaming keys across session changes

Profile 6, store marker 4. This opt-in interface issues application keys in
every session, including the last. It uses **trusted local requests** instead
of sending grants under the ticket hash key. Use disposable data only.
[Scope of the proof](../SOUNDNESS.md#326-streaming-issuance-and-rotation).

For new evaluations use the [local controller](CONTROLLER.md). The direct
calls below describe its trusted primitives. Raw calls do not enforce caller
identity, the peer binding, the credited request or the outstanding fence.
The controller records Alice's offer before accepting any ticket and pauses
round delivery after that offer. It freezes Bob only for that exact ticket.

## Integration contract

One trusted controller binds the peer pair, provisioning lineage, consumer,
purpose, epoch and request order. Use a private authenticated management
interface for all calls except transporting round frames, ACKs, tickets and
receipts. If the controller is distributed, this trust must be supplied by
the integration. A Python object, session label or key ID confers no authority.
Never accept a request, fence or activation notice directly from a network
client. Protect endpoint directories and keep a single owner per store.

Provision two fresh stores with the same unique nonzero eight-byte starting
label, uniform shared seed and identical caps. Call `core.create` as in CORE.md
with `stream=True, limit=Q, rotation_starts=S, session_cap=H`. Q and S are at
least five. Reserve the entire interval of H labels for this pair. Labels
increment in big-endian order without wrapping. Do not mix modes, reuse a
seed or upgrade an existing store in place. The grant API is disabled in
every stream session. The earlier marker 3 still has a separate contract.

## One cycle

The following calls are local illustrations. `a` and `b` are open Core handles.
An exchange means moving each returned route frame over its own path, returning
Bob's ACK to Alice and checking that `finish` succeeded. The controller serializes
steps. The example in `test_stream.py` uses one machine for both routes.

1. Exchange four rounds to hold IDs 8 through 11 for rotation. If a required
   credit is missing after settlement, retire and provision independently.
   Choose a batch width B from 1 through 250 blocks. Use `a.plan(B)` and
   `a.status()` to refill. Capacity is optimistic and depends on delivery.
2. Exchange B more rounds. Call `issued = a.issue_local(B)`. The consumer gets
   32 keys of 32 bytes per block. Transfer only `issued.request` on the trusted
   path. Call `received = b.fetch_local(issued.request)`. Check identifiers
   before use. A missing or already spent name refuses the entire request.
   A refusal returns None. A malformed request raises ValueError. No key bytes
   travel in a request. A crash can lose a spent batch. Never recreate it from
   a snapshot. Repeat this step before the next transition.
3. For managed names 8 through 11 use [control recovery](CONTROLLER.md#required-control-sends)
   instead of a fence. For the raw example, on timeout or restart consult `a.status()["outstanding"]`.
   If present, settle using `a.settle(b.fence(position))` over the trusted
   interface before moving on. Bob advances the durable floor even without
   a later successful delivery. A delayed set at or below that floor spends
   a check and cannot open. If Bob processed it before the fence, account
   for the processed slot. A timeout alone never establishes permanent loss.
   A lost fence response permits repeating the same fence. A fence does not
   establish whether the earlier round was accepted.
4. Drain all requests. When both endpoints are ready, call
   `b.prepare_rotation()` through the trusted controller. This persists a
   freeze on application use and further round processing. It cannot be undone.
   Submit `a.offer_rotation(new_a, anchor_a)["document"]` to
   `b.take_rotation(ticket, new_b, anchor_b)`. A valid-length comparison
   on carrier 11 consumes the carrier. Use only the same recorded offer and
   paths on retry. If no offer can be made, a pre-offer check is terminal.
   A failed transition can require new provisioning. An active network can
   prevent progress. Never send a second seal.
5. Reopen the successors. Call `a2.activate(receipt, old_label)` and require
   the opened state. Only then let the trusted coordinator call
   `b2.resume(a2.session, generation)` with the matching depth. Bob's new
   store cannot perform rounds or service requests before this notice.
   Repeat from step 1. Epoch H can issue keys but cannot rotate.

## Accounting and tests

```sh
python -B pilot/lifetime.py --stream --sessions 1000 --checks 1048576 --starts 1048576 --target 96
python -B pilot/test_stream.py
```

Count H sessions, including the terminal one, with the full document allowance
for each. With S successful starts, four control blocks and no other losses,
at most 32 × (S−4) application keys can be issued in an epoch. Also respect
the check cap and name space. No throughput or availability guarantee follows.

The terminal epoch pays for all four reserved starts even though it never rotates.
After a fence Bob keeps any uncredited block. The controller never selects it.
Deleting on a raw fence could destroy a credited block on an incorrect request.
The on-disk counter must agree exactly on reopen. For newly provisioned stores
see [offline recovery](CONTROLLER.md#offline-recovery) for an interrupted update.
Restoring both database and anchor can still replay state.
Use dedicated fresh locations for all stores, anchors and staging files.
SQLite and Python provide no hardware isolation or reliable erasure. This
interface has no JS peer implementation. See CORE.md for site requirements.
