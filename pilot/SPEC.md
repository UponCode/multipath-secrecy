# IC-PILOT-3 · device specification

This document is enough to implement one endpoint of profile `IC-PILOT-3` without reading the
reference programs. It fixes every byte a device sends and every rule a device must follow.
The reference vectors are in `vectors-3.json` and are generated from the Lean sources
(`Vectors.lean`). An implementation conforms when it reproduces those vectors and passes the
rules of section 8. Section 13 describes key supply for another cipher; section 14 gives the
three profiles that differ from `IC-PILOT-3` in the number of routes or in the tag length.

## 1. Conventions

* A byte string is written left to right; integers are unsigned, big-endian.
* `a ^ b` is the bytewise XOR of two strings of equal length.
* Bits of a byte string are numbered from the most significant bit of the first byte.
* `B = 1024` is the block size in bytes. `R = B + 32 = 1056` is the size of a round value.
* A tag, a tag mask, a confirmation string and a child mask are 8 bytes each (16 in
  `IC-PILOT-5` and `IC-PILOT-6`, section 14).

## 2. Names

A name is a 4-byte unsigned integer. Names below 8 are reserved and never appear on the wire.
The eight root names are 8…15. The round under name `i` produces the names `2i` and `2i + 1`.
A round may start under `i` only if `8 ≤ i < 2^31`.

A name identifies three things inside one session: the round mask that authenticates the round,
the round itself, and the data key the round produces.

## 3. Provisioning input

Each endpoint is provisioned with the same 2,160 secret bytes, in this order:

| Bytes | Content |
| --- | --- |
| 0 … 1031 | data-hash key, 1,032 bytes |
| 1032 … 2095 | round-hash key, 1,064 bytes |
| 2096 … 2159 | eight round masks of 8 bytes for the names 8, 9, …, 15 |

Three public parameters are fixed when the session is provisioned and stored by both endpoints.
They are not part of the secret input and never change.

* The session label: 8 bytes. The bench draws them at random; any value that differs from the
  labels of other sessions on the same routes will do.
* The session mode: `parity` or `alice-to-bob` (section 6).
* The limits `max_checks` and `max_answers`: two non-negative integers, or none. Both counters
  start at zero (section 8, rule 6).

Roles are fixed too: only Alice starts rounds and takes confirmations, only Bob receives
rounds. A device asked to take a step of the other role refuses and changes nothing.

## 4. Hash

`T(key, message, pad)` takes a message of `L` bytes, a key of `L + 8` bytes and a pad of
8 bytes and returns 8 bytes.

1. Read the key as an integer `K` of `8L + 64` bits and the message as an integer `M` of `8L`
   bits.
2. For `p = 0 … 63` let `W_p = (K >> (64 - p)) mod 2^(8L)`. `W_p` is the window of `8L` key bits
   that starts at key bit `p`. The last key bit is never read.
3. Tag bit `p`, most significant first, is the parity of the number of one bits in `M AND W_p`.
4. The result is the 64 tag bits as 8 bytes, XORed with `pad`.

The round hash uses `L = 1056` and the round-hash key. The data hash uses `L = 1024` and the
data-hash key.

## 5. Round

A round value `raw` of 1,056 bytes is cut into four fields:

| Bytes of `raw` | Field |
| --- | --- |
| 0 … 1031 | `chunk`: data key for this name. Bytes 0 … 1023 are the data pad, bytes 1024 … 1031 the data-tag mask |
| 1032 … 1039 | `ack`: confirmation string |
| 1040 … 1047 | round mask for the name `2i` |
| 1048 … 1055 | round mask for the name `2i + 1` |

### 5.1 Sender (Alice), `start(i)`

1. If `i` is outside `8 ≤ i < 2^31`, or Alice holds no round mask for `i`, refuse and change
   nothing: no mask is spent, nothing is waited for, nothing is remembered.
2. Delete the round mask `pad` of `i` from durable storage. The deletion must be durable
   before any frame leaves the device.
3. Draw 3,184 fresh secret random bytes: `raw` (1,056), `first` (1,056), `second` (1,056),
   `m1` (8), `m2` (8), in this order.
4. `third = raw ^ first ^ second`. `tag = T(roundkey, raw, pad)`. `rest = tag ^ m1 ^ m2`.
5. Send three route frames of 1,068 bytes, one per route, in route order 0, 1, 2:

   | Route | Frame |
   | --- | --- |
   | 0 | name `i` (4) ‖ `first` (1,056) ‖ `m1` (8) |
   | 1 | name `i` (4) ‖ `second` (1,056) ‖ `m2` (8) |
   | 2 | name `i` (4) ‖ `third` (1,056) ‖ `rest` (8) |

   There is no other frame of a round. In particular the tag is never sent in the clear.
6. Remember, in volatile memory only, that an answer for `i` is awaited, together with the
   fields of `raw`. A restart of the device forgets this.

### 5.2 Receiver (Bob), `receive_round(frame0, frame1, frame2)`

1. Each frame must be 1,068 bytes and all three must carry the same name `i` with
   `8 ≤ i < 2^31`; otherwise it is a format error and nothing changes.
2. If Bob holds no round mask for `i`, answer nothing and change nothing but, with strict
   counting, the counter of checks (section 8, rule 6).
3. Delete the round mask `pad` of `i` from durable storage.
4. `raw` is the XOR of the three 1,056-byte value parts. `tag'` is the XOR of the three 8-byte
   tag parts.
5. If `T(roundkey, raw, pad) ≠ tag'`, answer nothing. The mask stays spent.
6. Otherwise store, in the same durable step, the data key `chunk` under the name `i` and the
   two round masks under `2i` and `2i + 1`, and answer with the confirmation frame of
   12 bytes: name `i` (4) ‖ `ack` (8).

### 5.3 Sender (Alice), `confirm(frame)`

1. The frame must be 12 bytes: a name `i ≥ 8` and a string `echo`. Any other frame is a format
   error: it is ignored and a wait under that name stays open.
2. If no answer for `i` is awaited, ignore the frame.
3. Stop waiting for `i`, whatever `echo` is. This is the one comparison for the round.
4. If `echo` equals the remembered `ack`, store the data key under `i` and the two round masks
   under `2i` and `2i + 1`. Otherwise store nothing.

## 6. Data frame

The sender of a data frame under the name `n` is fixed by the session: in mode `alice-to-bob`
Alice sends under every name; in mode `parity` Alice sends under even names and Bob under odd
names. A device consumes its data key on its first send or first check under that name.

* Send a 1,024-byte message `x` under `n`: `cipher = x ^ chunk[0..1023]`,
  `tag = T(datakey, cipher, chunk[1024..1031])`. The frame is 1,036 bytes:
  name `n` (4) ‖ `cipher` (1,024) ‖ `tag` (8). The data key is deleted durably before the frame
  leaves the device. Without a data key under `n` nothing is sent.
* Check a data frame under `n`: delete the data key first; accept only if
  `T(datakey, cipher, chunk[1024..1031])` equals the received tag; the message is
  `cipher ^ chunk[0..1023]`. Without a data key under `n` the frame is ignored.

The tag is computed over the ciphertext.

Format errors change nothing and spend no key: a data frame that is not 1,036 bytes, a message
that is not 1,024 bytes, a message that begins with the six bytes `IC-CTL` reserved for
control blocks (rule 7 of section 8), a reserved name, a request to send under a name this
device receives under, or a frame under a name this device sends under. A checked frame
whose block is a control block is not returned as a message.

Bob holds the data key of a round from the moment he accepts the round; Alice holds it only
after the matching confirmation. In mode `parity` Bob may therefore send under an odd name
before Alice has the key. If the confirmation never reaches her, she cannot open that frame
and the key is lost: without the key Alice does not open the frame and delivers nothing
from it. The bounds for an adversary that reads attempts in flight are stated for one
sender of data per session; they are not claimed for data in both directions. An application
that needs the frame to arrive sends it after it has seen the round used from the other side.

Data keys exist only for names below `2^31`, the names of rounds. Round masks named
`2^31 … 2^32 - 1` are stored like any other and never start a round. Such a name is not
reserved and is no format error: no data key exists under it, so nothing is sent under it
and a frame under it is ignored. The format checks come first and the data key is looked up
only after them: a request to send under a name this device receives under, or a frame under
a name it sends under, is a format error whatever the name.

## 7. Block text and envelope

The 1,024-byte message of a record block is: block number (4 bytes) ‖ a 2-byte word whose top
bit is the end-of-record flag and whose low 15 bits are the body length ‖ body ‖ zero padding.
The body is at most 1,018 bytes. A receiver rejects a text whose body length exceeds 1,018 or
whose padding is not zero: the block is not stored, and the data key is spent all the same.
Blocks may arrive in any order. Of two verified blocks with the same number the first is kept.
Records are released in block order 0, 1, 2, … up to the first missing number; an
end-of-record flag closes a record, and only complete records are released.

On a route every frame travels in an envelope: kind (1 byte) ‖ session label (8 bytes) ‖ route
number (1 byte) ‖ frame. Kinds: 1 route frame of a round, 3 confirmation, 4 data frame,
5 publication notice (4-byte count, unauthenticated). Kind 2 is the public round header of the
earlier bench profiles `IC-PILOT-1` and `-2`, which this document does not describe; it is a
format error in `IC-PILOT-3`, `-4`, `-5` and `-6`, whose rounds have no header. Route 0 carries
data frames,
confirmations and notices; an envelope of kind 3, 4 or 5 on another route is ignored. A
receiver ignores an envelope with another label or one that arrived on an input other than the
route it names.

Whether kind 5 exists is a setting of the session, fixed at provisioning. In a session
without status frames the receiver sends envelopes of kind 3 and nothing else, and the sender
does not learn whether a record was published: it puts each sealed data frame on route 0 a
fixed number of times and stops. The observation of the model has no publication count, so
this is the session the secrecy statement of section 10 corresponds to. In a session with
status frames the count shows the record boundaries to anyone on route 0.

Bob keeps the route frames of a name in volatile memory, the first frame seen for each route,
and takes the round step when all three are present. A partial set may be dropped at any
time; frames that arrive later for that name start a new set.

Tags and confirmation strings should be compared in constant time. Timing is outside the
model.

## 8. Rules a device must keep

1. A round mask and a data key are each used at most once. They are deleted durably before
   the step that uses them has any outside effect.
2. A refused `start` changes nothing.
3. A wait for an answer exists exactly from a `start` that spent its mask until the first
   confirmation frame with that name, or until the device restarts.
4. Bob takes the round step only on three frames of the right length with one name.
5. A device that cannot tell whether its store is current — a restored copy, a second copy
   running elsewhere — takes no step with it. The session is replaced by a fresh one. The
   bench shows the logic with a file. The store keeps a mark that grows by one with every
   opening and with every step that changes the store; a counter outside the store (the
   anchor) is set to the mark after the step is committed and before the result of the step
   is released. A store whose mark is behind the anchor is refused; a step is taken only
   while the two are equal; a store provisioned with an anchor does not open without it. A
   file can be restored together with the store, so this is an imitation. A product needs a
   counter that cannot be copied or rolled back, advanced for every spend of a mask or a key
   before the result is released, and a single active owner of the session.
6. Limits of a session. The bounds of the model are stated in two indices: `r`, the complete
   round sets given to Bob (deliveries of attempts and rounds made by the adversary), and
   `q`, the confirmation frames given to Alice before Bob has processed the attempt. A device
   that is to keep these indices within its limits counts strictly: Bob counts every complete
   set of three frames of the right length with one name, whether or not he still has the
   mask and whether or not the tag then matches; Alice counts every well-formed confirmation
   frame, whether or not she waits for it. Format errors are not counted. With a limit set,
   an event that would exceed it is refused whole — no mask is spent, no wait is closed — and
   the session is replaced by a fresh one. Events that are not counted change no state and
   release nothing. The counters are part of the store, so they are only as trustworthy as
   rule 5 makes the store. The bench also has a looser counting, of the checks and comparisons
   actually made (step 3 of sections 5.2 and 5.3); with it the limits do not bound `r` and
   `q`.
7. Control blocks (section 13.1). The blocks a device seals for its own control begin with
   `IC-CTL`; no other sealing operation of the device accepts such a block, and a data frame
   whose block is a control block is never returned to an application. The interface an
   application or an integration may call is listed in section 13.3; whoever can write the
   store directly is outside every rule here (rule 5). A store records its control version at
   provisioning (currently 2); a device keeps this rule for every store that records one.

## 9. Reference vectors

`vectors-3.json` holds two consecutive rounds. All inputs come from one public byte stream
`s(i) = (37 + 73·i + 19·floor(i / 7) + floor(i / 251)) mod 256`.

* Provisioning input: `s(0) … s(2159)`. Session mode `parity`.
* Round 1: name 8. Random bytes of the sender: `s(10000) … s(13183)`. Alice then sends the
  message `s(13168) … s(14191)` under the name 8.
* Round 2: name 17. Random bytes: `s(20000) … s(23183)`. Bob then sends the message
  `s(23168) … s(24191)` under the name 17 and Alice checks it.

Each round of the file gives, in lowercase hexadecimal: `id` (the 4-byte name), `children`
(the two 4-byte names `2i` and `2i + 1`), `shares` (the three route frames), `header` (empty
in this profile), `ack` (the confirmation frame), `plaintext` and `data` (the data frame), and
as text `direction`: `alice-to-bob` or `bob-to-alice`, the sender and the receiver of that
data frame.

The message of each round overlaps the last 16 random bytes of the round (`m1`, `m2`) in the
public stream. The overlap has no meaning; the stream is public test input.

The vectors cover the path on which every step succeeds. An implementation must also pass
these cases, which `test_pilot.py`, `test_interop.py` and the selftest of the independent
implementation exercise: one changed bit in the value part or the tag part of any route frame
is rejected and still spends Bob's mask; a second delivery of the same round is answered by
nothing; a `start` without a mask is refused and changes nothing; a wrong confirmation string
closes the wait and issues no key, and the genuine confirmation that follows is ignored; a
second confirmation is ignored; a changed data frame is rejected and spends the data key;
frames of the wrong length or with mixed names change nothing.

## 10. What the proofs cover

The Lean theorems are about a model, not about a device. They assume a shared secret already
in place, uniform independent secret randomness for every round, and an adversary that reads
at most two of the three routes of each round, naming those routes when the round is sent.
On a route it does not read, the adversary of the model can delay or drop a frame, shift it
or replace it as a whole; it cannot overwrite a part of a frame and keep the rest. Partial
overwrites of an unread share are outside the model: Bob's answer can then reveal
information about the original share. In the small example of
`AuthRound.partial_overwrite_reveals_bit` (a one-bit tag) a refusal shows that the
overwritten bit differed, while an acceptance is possible in both cases; those figures do
not carry over to 64-bit tags. So a route on which someone can change a part of a frame
counts as a route that is read, and the site has to show how it rules out such edits and
the transfer of unread shares between attempts. `TRANSITIONS.md` lists, step by step, which
bytes belong to which transition of the model and which guarantee is a theorem, which is an
engineering rule and which is open.

Separately from these probabilistic statements, an executable Lean receiver of this profile
is proved to compute the parsing, the assembly and the local decision of section 5.2 on
envelope bytes for one assembly window (SOUNDNESS.md, section 3.6): which envelopes are
frames, the first frame per name and route, and the decision on the first full set. The
durable writes of section 5.2 are not part of the proof. Its conditions are local: the decision reaches the tag check only when
the name is below `2^31`, Bob holds the mask and the check is within the limit, and the window
starts from an empty or valid partial buffer. They are not the conditions of the bounds above.
For an adversary that acts on envelopes as section 3.7 of SOUNDNESS.md describes (it does not
change a header it has not read and does not overwrite part of an unread share), the first
decision on the name of an attempt agrees with the game's local `land` calculation with edits
chosen from what the adversary read and Bob's device mask, while the name is eligible and the
check budget lasts. For the first attempt of a session, with the branch without delivery ending
the plan, the game takes that step exactly when the receiver has a full set of frames under the
attempt's name, honest or the adversary's own; Bob's masks agree on both sides after two such
attempts at different roots, one after the other, with no check limit and no other window in
between (section 3.8 of SOUNDNESS.md). One window of the adversary's own frames after the first
root attempt starts and before the first decision on it is the game's own sending at the place
of the window's name, or no step for a name no place has; the receiver accepts that window
exactly when the game's own sending passes, and then the game stops with the forgery flag set
before `land`; otherwise the masks agree again after the attempt lands, without a check limit
(section 3.9 of SOUNDNESS.md). For any number of such windows the receiver's windows are a scan
of the parsed frames whose names and foreign sets the adversary can compute (section 3.10).
Against one plan with a budget fixed before the view, an accepted foreign set gives the count of a
stop at the forged state, and otherwise the masks agree after the own sendings and after the target
lands (section 3.11). A shorter plan with a `start`, at most seven own sendings (the first at
each other root place) and one step for `land` reaches the same first passing sending, ledger and
pool (section 3.12); seven bounds the plan's own sendings, not the receiver's checks. For one
event of the reference receiver, an acceptance under another name before the first decision on
the first root attempt, the probability is at most `7 / 2^64` with eight independent uniform
masks (section 3.13). Material other than Alice's accepted at the first decision on that attempt
has probability at most `1 / 2^64` with a secret uniform 1,064-byte round hash key independent of
the masks, and either event at most `8 / 2^64`, for any check limit fixed in advance (section
3.14). For two root attempts, 8 then 9, with one such hash key, no check limit and a second
segment of input chosen from the receiver's answers at 8 on the first, an event of four
conditions (a wrong acceptance at 8 or 9, an acceptance at 9 before the second sending, any
acceptance at 10 to 15) is at most `8 / 2^64` (section 3.15); it is another experiment, not a
bound for a whole session. The same bound holds with any check limit fixed in advance, and for
one strategy a smaller limit never raises it, although the answer at 8 and so the continuation
can differ between limits (section 3.16); this says nothing about availability. The bound also
holds when the second segment is chosen from every root decision on the first, with the reasons
of refusals, the accepted material and the confirmation frames, still for two sendings and one
point of adaptation (section 3.17); at a finite limit in loose counting a refusal code can
depend on a child decision, which the proof handles by comparing limits first. For three root
sendings 8, 9 and 10 with two points of adaptation and values fixed in advance, a similar event
of four conditions is at most `8 / 2^64` at any fixed limit (section 3.19). For up to eight root
sendings in an order fixed in advance, with seven points of adaptation and values fixed in
advance, an acceptance under a root before its tag is released, or other than Alice's result, is
at most `8 / 2^64` at any fixed limit (section 3.20). In strict counting the codes of the root
decisions follow from the input, the limit and eight bits of root acceptances (section 3.18);
this says nothing about which of them a device shows. That the bounds
above hold for the device's executions in general needs a composition over whole executions,
which is not proved.

For this profile the model states three bounds in the indices `r` and `q` of rule 6: wrong
publication, bad outcome or a matching early confirmation, at most `(5r + q)/2^64 + r/2^8446`;
telling two streams of the same number of blocks apart, at most `(9r + q)/2^64` in the game
that stops when an early confirmation matches or Bob accepts a round the adversary made; and
at most `(19r + 3q)/2^64` when the game goes on after those events with any bounded
continuation, a function of the stopping step and of the state of the game before it. That
the behaviour of devices after such an event is a continuation of this kind is a reading of
the definition, not a theorem.

## 11. Checking another implementation against the reference

`test_interop.py` drives a second implementation through a line protocol and exchanges rounds
and data frames, keys for another cipher and a rollover with the reference endpoint in both
role assignments. By default the second implementation is `independent/ic3.js` under Node.js,
written from this document and the vector files alone. To check your own, set the environment
variable `IC_PEER` to a JSON array with the command that starts it, for example
`["./gateway-sim", "serve"]`, and optionally `IC_PEER_VECTORS` to the command that prints the
reference vectors of section 9 as JSON; then run `python -B test_interop.py`. With
`--report FILE` the harness also writes what it checked, case by case with the profile and
the role assignment, as JSON.

The program reads one JSON object per line on standard input and writes one JSON object per
line on standard output. Byte strings are lowercase hexadecimal. One process is one device.

| Request | Answer |
| --- | --- |
| `{"op": "provision", "role": "alice" or "bob", "seed": 2,160 bytes, "mode": "parity" or "alice-to-bob"}` | `{"ok": true}` |
| `{"op": "start", "name": i, "entropy": 3,184 bytes}` | `{"frames": [frame0, frame1, frame2]}`, or `{"frames": null}` when the start is refused |
| `{"op": "receive_round", "frames": [frame0, frame1, frame2]}` | `{"ack": confirmation frame}`, or `{"ack": null}` when there is no mask or the tag does not match |
| `{"op": "confirm", "frame": confirmation frame}` | `{"issued": true}` or `{"issued": false}` |
| `{"op": "send_data", "name": n, "message": 1,024 bytes}` | `{"frame": data frame}`, or `{"frame": null}` without a key |
| `{"op": "receive_data", "frame": data frame}` | `{"message": 1,024 bytes}`, or `{"message": null}` |
| `{"op": "masks"}` | `{"masks": [names of the round masks held, ascending]}` |

A request that is malformed is answered `{"error": text}` and changes nothing. The harness
checks byte equality of frames with the reference, the cases listed at the end of section 9
and the set of masks left on both sides. It does not check storage, restart behaviour,
counters or timing: those are rules of section 8 and need their own tests on the device.

**Profiles, key supply and rollover.** `provision` takes two more fields, both optional:
`"profile"`, one of 3, 4, 5 and 6 (3 when absent; section 14), and `"session"`, the 8-byte label
of the session (zero bytes when absent). The sizes in the table above are those of
`IC-PILOT-3`; for the other profiles they follow section 14, and `start` and `receive_round`
carry `N` frames. A program that implements sections 13 and 13.1 answers these requests too:

| Request | Answer |
| --- | --- |
| `{"op": "keys"}` | `{"keys": [names of the whole unused data keys held, ascending]}` |
| `{"op": "session"}` | `{"session": label, "state": "open" or "closed"}`: the session the process answers for |
| `{"op": "issue_keys", "count": k}` | `{"keys": [{"key_ID": identifier, "key": 32 bytes}, …], "grants": [grant frames]}`: at most `k` keys, in the order of section 13 |
| `{"op": "fetch_keys", "ids": [identifiers], "grants": [grant frames]}` | `{"keys": [32 bytes or null, one for each identifier]}` |
| `{"op": "hand_over"}` | `{"ticket": ticket frame, "new_session": label}`, or `{"ticket": null}` when there are too few whole keys; then nothing is spent |
| `{"op": "hand_over_again"}` | `{"ticket": ticket frame}`, or `{"ticket": null}` when no whole key is left |
| `{"op": "take_over", "ticket": ticket frame}` | `{"receipt": receipt, "new_session": label}`, or `{"receipt": null, "final": true or false}` when the ticket is refused; `final` is true when a named key is missing |
| `{"op": "open", "receipt": receipt, "old_session": label}` | `{"opened": true}`, or `{"opened": false, "checks_left": n}` |

Byte strings are hexadecimal here too, keys included; the base64 answers and the field
`for_the_other_side` of section 13 belong to the bench command, not to the line protocol.

One process answers for one session at a time, and holds its stores in memory. After
`take_over` has returned a receipt, Bob's process answers for the new session, which is open,
and no longer for the old one: a later `take_over` is a ticket of the new session. After
`hand_over` has returned a ticket, Alice's process still answers for the old session, now
closed, and holds the new one beside it, waiting; `hand_over` asked again returns the same
ticket, and `hand_over_again` seals it under the next key. `open` is a request to the waiting
session: when it returns `{"opened": true}`, the process answers for the new session from then
on, and a later `hand_over` is a rollover of that session. A receipt of the wrong length or
for another old session is a malformed request and uses up no check; after the answer with
`"checks_left": 0` the new session is given up, and every later `open`, `hand_over` and
`hand_over_again` is answered `{"error": text}`.

These are answered `{"error": text}` and change nothing: a round or data step (`start`,
`receive_round`, `confirm`, `send_data`, `receive_data`) asked of a closed session; `hand_over`
or `take_over` asked of the wrong role or outside the mode `alice-to-bob`; `hand_over_again`
before any `hand_over` or after the opening; `open` when no session waits; a ticket or grant
frame of the wrong length or under a reserved name (below 8), which is a format error as in
section 6; `issue_keys` with a count that is not a non-negative integer;
`issue_keys` and `fetch_keys` outside the mode `alice-to-bob`. As before, `start` asked of
Bob is answered `{"frames": null}` and `receive_round` asked of Alice `{"ack": null}`.
`issue_keys` asked of Bob returns no keys, and `fetch_keys` asked of Alice returns null for
every identifier. `issue_keys` and `fetch_keys` asked of a closed session cut no data key and
check no grant; they return keys that were cut before (section 13).

For these requests the harness runs, in both role assignments and for each of the three
profiles: keys handed out by one program and fetched by the other, with an identifier changed
on the way and a grant changed on the way; a rollover — ticket, receipt, opening — followed by
a round and a data frame in the new session, the ticket of the old session given to the new
one, and a second rollover; a changed ticket, a ticket sealed again, a ticket that names a
key Bob has lost, a changed receipt, a receipt of another length and eight wrong receipts;
frames under reserved names, under names without a key and with reserved first bytes. It
also runs each side of a rollover in both programs from the same inputs and compares the
ticket, the receipt and the new label byte for byte; the reference computes its receipt by
the functions that `test_pilot.py` compares with the bytes computed by Lean (section 13.1,
reference vectors). The line protocol reaches a closed session only on Alice's side before
the opening; keys cut before a rollover and fetched after it are not exercised by it. To
compare the vectors of profiles 4 and 5, the harness appends `4` or `5` to the command of
`IC_PEER_VECTORS`.

## 12. Reserve

Rounds and data frames are independent on the wire. A device may run rounds with no data and
keep the data keys they produce; this is a reserve. A data frame is then sealed under a stored
key exactly as in section 6, and it may travel on any single channel at any later time. The
three routes are needed only for the rounds.

A device that has been told to spend its reserve only starts no round. Before it seals the
first block of a record it checks that the data keys it holds cover every block still to be
sealed, and if they do not it seals nothing and reports that the reserve is too small.

A reserve may also be made at provisioning: the two stores run rounds with each other before
they leave for their devices, with no route in between (`link.py provision --reserve-blocks
N`). These are ordinary rounds of the session: their data keys have ordinary names, and they
count against the limits of the session and in the index `r` of the model. That the adversary
reads and changes nothing in them is the assumption under which the stores are provisioned at
all (section 3). A device spends its data keys in increasing order of names. It does not load
ready data keys under the names `2^31`, `2^31 + 1`, …: no theorem covers a session in which
such keys are mixed with the keys of rounds.

The reserve is secret key material at rest. Rule 1 and rule 5 of section 8 apply to it for as
long as it is held, and whoever reads the store reads every record later sent under it.
Records already sent are not exposed by that: their keys were deleted when they were used.

## 13. Key supply for another cipher

A data key that has not been used for a data frame may instead be handed to another device's
cipher, for example as the pre-shared key of an IPsec gateway. The two uses exclude each
other: a data key is taken from the store whole, by rule 1 of section 8, either to seal or
check one data frame or to be cut into keys. Key supply is defined for `IC-PILOT-3`,
`IC-PILOT-4`, `IC-PILOT-5` and `IC-PILOT-6`, between stores that record control version 2, in sessions of mode `alice-to-bob`: Alice hands keys out and Bob fetches
them.

* Cutting. The 1,024-byte data pad of the data key under the name `n` is cut into 32 keys of
  32 bytes: key `p` is the pad bytes `32p … 32p + 31`, `p = 0 … 31`. The data-tag mask of that
  data key is discarded.
* Identifier. Key `p` of the data key `n` in the session with label `S` has the key
  identifier `hex(S)-hex(n)-hex(p)`: exactly 16, 8 and 2 lowercase hexadecimal digits. The
  identifier is public. A string of any other form, or with `p` above 31, is the identifier
  of no key.
* Grant. A grant is a data frame (section 6) whose message is a control block (section 13.1)
  of purpose 7 with the fields profile code (1), issuer role (1), session label (8), a count
  `k` (1, at most 250) and the names of `k` data keys as four-byte integers in network byte
  order, strictly ascending. It is sealed under one more data key, like any block. The grant
  is public; what it proves comes from its one-time tag.
* Handing out. Alice answers a request for `k` keys from the keys she has cut and not yet
  handed out, in ascending order of the name of the data key and then of `p`. When these are
  fewer than `k`, she first takes her smallest whole unused data keys in the order of their
  names: as many as the missing keys need, 32 keys from each and at most 250 in one grant,
  and the next one to carry the grant that names them. If she holds too few whole keys for
  that, she names all but the last of them, and the last carries the grant; if she holds only
  one whole key, nothing is cut: a key cannot carry a grant for itself. She cuts the named
  keys, spends the carrying key and keeps the grant frame with the cut keys. A request that
  still lacks keys after a grant of 250 names makes the next grant in the same way. Then she
  returns at most `k` keys, fewer when she has no more. A key is deleted from the store in
  the step that returns it. The answer carries the identifiers and the grant of every data
  key whose keys it returns, each grant once; a grant whose keys are returned by two requests
  is in both answers.
* Fetching. Bob is given identifiers and, with them, grants. A grant of the wrong length or
  under a reserved name is a format error (section 6): the request changes nothing. A grant
  is checked as a data frame: its carrying key is
  deleted in the step of the check, whatever the result. If the tag is right and the block is
  a grant of version 2 whose fields name his profile, Alice as issuer and his session, with
  `1 ≤ k ≤ 250`, strictly ascending names he receives under and zero bytes after them, Bob
  cuts every named data key he holds whole. A grant under a name for which he holds no whole
  key — unknown, spent, or a name he sends under — is skipped and spends nothing. A grant whose carrying key is gone — it was checked before —
  changes nothing. Then, for each identifier whose label is his own and whose key is among
  the keys he has cut, he returns that key and deletes it. He never cuts a data key because
  of an identifier: one that no accepted grant covers returns nothing and changes nothing. A
  key leaves each store once.

A rollover (section 13.1) closes the session for key supply too: Alice cuts no further data
key and Bob checks no further grant. Keys that were cut before are still handed out and
fetched. So the grants are given to Bob before he takes a ticket; keys whose grant he had not
accepted by then cannot be fetched, and the consuming devices ask for new keys in the next
session.

Only identifiers and grants travel between the two sites, by whatever means the consuming
devices already have. The answers of the bench command have the shape of the key-delivery
answers of ETSI GS QKD 014: a list of objects with `key_ID` and `key` (base64), and beside it
`for_the_other_side`, the identifiers and the grants without the keys. The bench runs no
network service and no authentication of the caller: it is a command on the device that
holds the store.

The bench command has two operations, and which one is meant is said by its arguments, never
guessed from what a request contains. `keys --count N [--for-other FILE]` hands keys out and
is Alice's; `keys --id ID`, `keys --answer FILE` and `--grant HEX` fetch them and are Bob's.
These are refused with exit code 2 before the store is opened, so that no byte of the store
or of its anchor changes: a request of neither kind or of both; a fetch that names no
identifier; a count below 1; a grant that is not a data frame of the profile; the operation
of the other role; a session that supplies no keys; a file for the other side that exists
or cannot be created. A fetch in which no identifier names a key of this session is
answered, with code 7, from a read-only look: no grant is checked.

A key step is committed in the store before its result is written anywhere. The result has
a secret part, the keys, which goes to standard output and nowhere else, and a public part,
`for_the_other_side`, which is in the same report and, with `--for-other`, in the file.

The command knows two things: what the store did, and how many bytes of the report the
operating system took. It does not know whether the consumer read them. The report is one
JSON document in ASCII with line feeds, written to the descriptor of standard output with no
buffer of the program in between. Its first byte is written alone, because a write of one
byte is taken or refused as a whole, and the rest follows in pieces; an output that is not
ready yet is waited for. An operator tells these outcomes apart:

| Exit code | What happened | The store |
| --- | --- | --- |
| 2 | Refused; failed before the step was committed; or the output failed after a step that spent no one-time key | No one-time key was spent. The refusals listed above change no byte; an error after the store was opened leaves the counts of its openings changed and nothing else. What codes 2 and 14 say about a step holds when one command serves the store at a time (see "One command at a time") |
| 0, or 7 when fewer keys were available than asked | The operating system took every byte of the report. Whether the consumer read it the command does not know | The keys of the report left it. On Bob's side the keys that carried the checked grants are spent, whether or not a key was fetched |
| 14 | The step was committed, or may have been, and the delivery of its result in full is not confirmed: the report, or the file for the other side. The whole report may have reached the reader all the same. One JSON line on standard error gives the state. The code is 14 whether or not that line could be written | The one-time keys of the step are spent, unless the state is `store_unreadable_after_step` and nothing moved |

The line on standard error carries `state`, `keys_released_before`, `keys_released_after`,
`report_bytes_written`, `report_bytes`, `key_IDs`, `reason` and `meaning`; a value the
command does not know is null. It never carries a key. The states of code 14:

| State | What the command knows | What the two sides do |
| --- | --- | --- |
| `committed_not_delivered` | The step is committed, and no byte of a report left the process: the step failed after its commit, the report could not be built or put into bytes, or the first byte of output was refused. `key_IDs` names the keys when a report existed, and is null otherwise | No key of the step is used on either side. The keys are spent, and this command gave them to nobody. After a fetch the same keys are still with the consumer of the side that handed them out: they are discarded there. After a hand-out the other side may still be able to fetch them by their identifiers, when their data key is granted, earlier or by a grant that travels again with a later answer: it does not fetch them |
| `committed_delivery_unknown` | The step is committed. Writing the report failed after its first byte was taken, was interrupted, or the output failed without saying how far it got. Write calls that returned took `report_bytes_written` of `report_bytes` bytes; the call that failed may have passed on more. A part of the report or all of it, whole keys included, may be with the reader | No key of the step is used. The consumer on this side discards every key it took from this output. The consumer on the other side discards the keys of `key_IDs`; after a hand-out the other side does not fetch them |
| `delivered_on_standard_output_only` | The step is committed, the operating system took the whole report, and the file of `--for-other` was not written; it is removed if it can be | When the consumer on this side holds the complete report, the keys are used as after code 0, and the other side is given `for_the_other_side` from the report. When it does not, the step is a hand-out with no result in hand (the table "What is in hand" below) |
| `store_unreadable_after_step` | The step failed and a read of the store failed too: whether the step was committed is not established. `counts_before` gives the counts of one-time material before the step | `link.py reserve` is looked at before any further request and compared with `counts_before`. If no count moved, nothing was spent and the request may be repeated. A count that moved is material that was spent and given to nobody |

A consumer uses a key only from a report it has parsed as one complete JSON document, and
only when the command ended with code 0 or 7, or with code 14 in the state
`delivered_on_standard_output_only`. A report cut inside is not a JSON document. A report
that lacks only its last line break is one, while the command, which saw that write fail,
ends with 14 in the state `committed_delivery_unknown`: the exit code and the state decide,
and no key of that step is used. A consumer that holds no complete report after code 0 or 7
uses no key of that request. Neither does one whose operator has code 14 and no line on
standard error, or a line that cannot be read: the keys of a whole report on standard
output are used after code 14 only when the state `delivered_on_standard_output_only` has
been read. In both cases the delivery is not known and there is no `key_IDs` to go by; the
table "What is in hand" below says what each side then does. A process that is interrupted
while the
report is written ends with the state `committed_delivery_unknown`. One that is interrupted
during the step itself or while the file for the other side is being written, that is
killed at any point, or that fails in a way this command does not handle, returns none of
the codes of this section. An exit code other than 0, 2, 7 and 14 says nothing about the
step: it is treated as no code, also when the whole report is already on standard output.

What the count proves. The store counts the keys it released in answers
(`keys_for_another_cipher_released` in `link.py reserve`), and every report carries that
count before and after its step (`keys_released_before`, `keys_released_after`). The count
moves in the step that deletes the keys, so it proves spending: a count ahead of the last
complete report an operator holds says that keys were spent in steps whose reports are not
in hand. It does not say whether a reader took any of them, and it does not name them: a
reader may hold whole keys of a report that was cut short, and the identifiers of a step
cannot be derived from the difference.

Which keys are used. The rule for both sides is therefore a list of what is allowed, not of
what is forbidden, and nobody has to know the identifiers of a lost step to follow it. A
consuming device uses a key only if all of this holds:

1. it took the key from a report it parsed as one complete JSON document;
2. the result of the call that wrote that report is known and tied to that report: the
   command ended with code 0 or 7, or with code 14 and a line on standard error that was read
   and gives the state `delivered_on_standard_output_only`. A complete document does not show
   this by itself: the same document is complete after code 0 and after a code 14 whose last
   line feed did not reach the reader. The consumer knows the result when it sees the exit
   code of the call that wrote the report, or when the operator, who sees it, passes the
   decision on to it for that report;
3. on the fetching side, the identifier was given to it by the handing side from a report,
   or a `--for-other` file, of a step that met 1 and 2;
4. neither side has named the identifier ("Naming an identifier" below).

A key that meets 1 to 4 is admitted; every other key a consumer holds is unconfirmed. Among
the unconfirmed keys are those parsed from a complete document whose call's result is not
tied to it, and those of a complete document after code 14 in a state other than
`delivered_on_standard_output_only`. An unconfirmed key is handled as the table below says
for the call that left it: by the first row when a line with `key_IDs` is at hand, otherwise
as a key of a step with no result in hand. For the accompanied pilot the integration lets the
consumer or the operator tie every report to the result of its call, and the operator passes
the decision on to the consumer. An operator may tie a report to its call by its content when
one command serves the store at a time: a fetch report by the identifiers of its request, a
hand-out report by its `keys_released_before`; the exit code of that call must still be
known. An integration that cannot tie reports reconciles by identifier as described below,
and loses the keys it cannot place.

A consumer may use an admitted key before the other side has closed its fetch of it. If the
other side then names it, both drop it, and what was sealed under it in between the other
side does not open. An integration that must not use a key before both sides admit it waits
until the fetching side has closed its fetch and told the handing side so.

The handing side passes `for_the_other_side` on only from a step that met 1 and 2, and only
when its own consumer holds the keys of that step admitted. A `--for-other` file is not
passed on when it is empty or incomplete, when the command that left it did not end with
code 0 or 7, or when the consumer on this side does not hold the keys of that step admitted:
the command writes the file whenever the operating system took a report with keys in it, whether
or not anybody read it. Everything else is not used: a part of a report; a complete report
after code 14 in any other state, or with no state at hand; a complete report of a command
that returned an exit code other than 0, 7 and 14, or none. What each side does then, with
what it has:

| What is in hand | The side that ran the command | The other side |
| --- | --- | --- |
| Code 14 and a line whose state is `committed_not_delivered` or `committed_delivery_unknown`, with `key_IDs` | As the table of states says; it names `key_IDs` to the other side. A hand-out is then repeated, and it returns keys that no earlier step released; a fetch is closed as every fetch is (below) | Discards those keys if it holds them; after a hand-out it does not fetch them |
| A hand-out with no result in hand: code 14 with no line that can be read, or with a line whose `key_IDs` is null; an exit code other than 0, 2, 7 and 14, or none; code 0 or 7, or code 14 in the state `delivered_on_standard_output_only`, while the consumer holds no complete report; a complete report whose call's result is not tied to it, so that its keys are unconfirmed | Its consumer discards everything it took from that output. Nothing of the step is passed on, and a `--for-other` file it left is deleted. The operator compares `link.py reserve` with the last admitted report: a difference in `keys_for_another_cipher_released` is the number of keys that were spent. Once the store can be read, the request is repeated, and it returns keys that no earlier step released. The command refuses a `--for-other` path that exists, which is one more reason to delete the file | It was given no identifier of that step: it fetches none and holds nothing to discard. If identifiers of the step were passed on before this was known, they are named to it ("Naming an identifier" below) |
| A fetch with no result in hand: code 14 with no line that can be read, or with a line whose `key_IDs` is null; an exit code other than 0, 2, 7 and 14, or none; code 0 or 7 while the consumer holds no complete report; a complete report whose call's result is not tied to it, so that its keys are unconfirmed | Its consumer discards everything it took from that output. The request is known: the identifiers that were asked for, and the grants, which the handing side passed on. Once the store can be read, the fetch is repeated with the same grants and with the identifiers of the request that were not named in the meantime: `keys --answer FILE` when none was named, otherwise `keys --answer FILE --id ID` for each identifier that was not named, since `--id` takes the place of the identifiers of the file and the grants are still taken from it. A repeat without the grants settles nothing, because a key whose data key was never cut comes back as `not_available` too. A key that comes back in a report of the repeat is admitted when it meets 1 to 4, as every key is: it had not left the store, whatever became of the step that was lost. Then the fetch is closed as every fetch is (below) | Its consumer discards the keys of the identifiers that are named to it |

Closing a fetch. Every fetch ends in the same way, whether it went through at once, went
through after a repeat, or was given up. The fetching side names to the handing side each
identifier of the request whose key its consumer does not hold admitted. That covers the
identifiers a report returned as `not_available` after code 7, the keys of `key_IDs` after
code 14, the keys of a lost step, and unconfirmed keys. It does not cover an identifier whose
key the consumer already holds admitted from an earlier report: that key is in use, and its
identifier comes back as `not_available` as well. To hold a key here always means to hold it
admitted, ready for use: a key that a consumer has stored or parsed and may not use is not
held.

No identifier is left half-way. The handing side either passes on every identifier of a
step that met 1 and 2, with the grants, or names it. The fetching side fetches every
identifier it was given, or names it: an identifier that was passed on and is in no fetch
belongs to a fetch that was given up.

Naming an identifier. An identifier that one side has named to the other under this rule is
dead on both sides: neither consumer uses its key, and the fetching side does not fetch it,
then or later, also when a later grant makes its data key available. The handing side names
identifiers too: when it learns that its own consumer does not hold admitted the keys of a
step whose identifiers it has already passed on, it names them all. A consumer that loses
keys it held, by a restart for example, puts its side in the same position: their
identifiers are named. A name can reach the other side after its consumer has begun to use
the key. The rule brings the two consumers to the same keys; what one of them sealed in
between the other does not open. Named identifiers, and the lists of the next paragraph,
travel by the sites' own means, as `for_the_other_side` does. If they are changed or lost on
the way, the two consumers can end with different sets of keys, and what one seals the other
does not open; no key is shown to anybody by that, and the consuming devices' own comparison
of identifiers shows the difference.

If a side cannot say which output its consumer took keys from, because the consumer does
not see exit codes and the operator cannot tie a report to the result of its call, the keys
of the session are reconciled by identifier instead, and only admitted keys take part. The
side that needs it asks the other side to reconcile that session label. Key supply of that
session is paused on both sides first: no hand-out and no fetch runs until the
reconciliation is over, and each side first closes, by the table above, every request it can
close. Each side then sorts the keys of that session label which its consumer holds into two
groups: admitted, the keys that meet 1 to 4, whether the consumer saw the exit code itself or
the operator passed the decision on; and unconfirmed, everything else. When a side cannot
tell which group a key is in, because the consumer keeps no tie between a key and the report
it came from or several reports are mixed, all the keys it cannot place are unconfirmed, the
whole group at once. Unconfirmed keys are discarded, and their identifiers are named to the
other side. Each operator then lists the identifiers
of the admitted keys, leaving out every identifier that was named before. Identifiers are
public: they travel in `for_the_other_side`. The two lists are exchanged. Both consumers
keep the keys whose identifiers are on both lists and discard every other key of that label
that they hold at that moment, and an identifier that is on one list only is named and not
fetched afterwards. A key that was handed out and passed on but not yet fetched is on one
list only, and goes with the rest. Keys handed out after the reconciliation are not touched
by it.

Why a key that was set aside does not come back. A key discarded under this rule either has a
named identifier or was never passed on. A named identifier is dead on both sides: it fails
condition 4, the fetching side does not fetch it again, and the lists of a later
reconciliation leave it out. An identifier that was never passed on fails condition 3 on the
fetching side, which therefore does not fetch it. A hand-out cannot return either again: a
store deletes a key in the step that releases it and never releases it twice. A fetch made
against the rule returns `not_available` once the fetching store has released the key, and
returns the key otherwise; it is not admitted either way.

The store does not enforce conditions 3 and 4. A key of a lost hand-out, or a key whose
identifier was named, can still be fetched by its identifier when its data key is granted,
earlier or by a grant that travels again with a later answer. An identifier that was not
passed on under the rule, or that was named, is not fetched: that is the integrator's rule,
like the comparison of identifiers below.

An example. Site A holds Alice's store and cipher A; site B holds Bob's store and cipher B.

1. A hands out four keys with `--for-other f1.json`. The command ends with code 0 and cipher
   A parses the report; `keys_released_after` is 4. B runs `keys --answer f1.json`, code 0.
   Both ciphers hold the same four keys.
2. A hands out 1,200 more keys. The reader of standard output dies after 1,000 bytes, and
   nobody kept standard error. The operator at A has code 14, no state, no identifiers and
   no file for the other side. `link.py reserve` says 1,204 released and the last complete
   report said 4: 1,200 keys were spent in a step whose report is not in hand. Cipher A
   discards what it read, which holds whole keys. Nothing is passed to B. Cipher B was given
   nothing and fetches nothing.
3. A repeats the request: code 0, `keys_released_before` 1,204, 1,200 other keys. B fetches
   them. Both ciphers hold the same 1,204 keys, and no cipher uses a key of step 2. B's
   store would still return keys of step 2 to a request that named them: the first were
   cut from the data key that the grant of step 1 covers, and the grant of step 2 travels
   again with step 3, whose first keys come from the last data key of step 2. Condition 3
   is what keeps them unused.

A report small enough to fit a buffer of the operating system is taken whole when its
reader has stopped reading without closing its end, or dies after the write; the command
then ends with code 0 and writes the file for the other side. Cipher A, which holds no
complete report, uses nothing of it all the same; the file is not passed on, and the count
is compared in the same way. A reader that closed its end before the first byte gives code
14 in the state `committed_not_delivered`.

A second example: one identifier, one document, two results. A has handed out a key with
identifier K, its consumer parsed the report after code 0 and admitted K, and A passed the
file on. B fetched K, and B's consumer parsed the same complete document in both cases.

* B's command ended with code 0, and B's operator passed that on for this report. K is
  admitted on both sides, and both consumers keep it.
* B's command wrote the whole document but its last line feed did not reach the reader, so
  the command ended with code 14, and the line on standard error was lost. B's operator has
  code 14 and no state. K is unconfirmed at B, although the document is complete: B's
  consumer discards it. B repeats the fetch with the same file, as the table says: K comes
  back `not_available`, because B's store released it in the fetch whose result was lost.
  B names K to A, whose consumer discards it too. Neither consumer keeps K, K is not fetched
  again, and A never hands it out again.

If B's operator cannot tell which of several fetches left which keys, every key of those
fetches is unconfirmed: B repeats those fetches, closes each of them and names every
identifier whose key does not come back admitted. The two consumers keep only the keys
outside that group that both admitted. A consumer that sees no exit codes at all reconciles
by identifier instead, as described above.

Had it been B's fetch whose report was cut short, the operator at B would repeat the fetch
with the same file. That step was committed, so every identifier comes back as
`not_available`; B names them to A, cipher A discards those keys, B does not fetch them
again, and A hands out new ones. A fetch that is killed before its step leaves an exit code
that says nothing either; repeated with the same file, it returns the keys, and both ciphers
use them.

One command at a time. The counts of a report are its own call's only when the store is
served by one command at a time. `keys_released_before` is read in a look at the store
before it is opened, `keys_released_after` is that count plus the number of keys in the
report, and after a step that failed the command compares two such looks. The interval of
one key request runs from that first look, through the device step and the writing of the
report and of the file for the other side, to the moment the operator has compared the
report with the previous one, or, without a complete report, has compared `link.py reserve`
with it. No other command that changes the store runs on it in that interval: `keys`,
`send`, `receive`, `fill`, and `rollover` in all its forms.

* What the bench ensures by itself. A device step is one transaction: two steps never
  interleave, a key leaves a store once, and the count moves in the transaction that deletes
  the keys. A process that opens a store makes every older handle on it fail at its next
  step, with nothing changed.
* What the integrator ensures. The order of whole commands: one supervising process for each
  store, or a lock of its own. Two commands started together may both take the same first
  look and then take their steps one after the other. Each report then lists exactly the
  keys its own step released, and no key is in both; but the two intervals of counts start
  from the same count, and what a command says about its own step is no longer reliable in
  either direction. A step of the other command can make a request that failed before its
  own step was committed look committed, with code 14 instead of 2. Material that the other
  command added can hide a step that spent only the key carrying a grant: such a step is
  then reported with `store_changed` false, or with code 2 if it fails after its commit or
  its output fails. A step that released keys is never reported as one that spent nothing.
* How it shows. `reserve` inside a report is a look at the store after the step. When its
  `keys_for_another_cipher_released` is not the `keys_released_after` of the same report,
  another command changed the store during this request, and the counts of the report are
  not this call's alone. When `reserve` is null the look failed. The line of code 14 has no
  `reserve`; after a step that failed, its `keys_released_after` is itself a look taken
  after the step, with the releases of any other command in it. In both cases the check is
  made with `link.py reserve` before the next request, against the last complete report.
  The check sees released keys only. A `send`
  or a `receive` that ran during the request does not show in it, which is why the order
  of commands is the integrator's and not something a report can prove.

A key is deleted in the step that returns it, so no key is in two answers of one store. A
repeated hand-out returns other keys; a repeated fetch of the same identifiers returns
`not_available`: a store never recovers a key whose delivery failed or is not known, and
never sends it again. That is a rule of each store, not of the pair: the other store may
still hold its copy. Keys lost on one side may already be held by the consumer of the other
side: the device does nothing about that, and the consuming devices discard those identifiers
on both sides and ask for new keys. Identifiers are not authenticated: within a data key
that a grant covers, an identifier changed on the way to another key of that data key
returns that other key, under its own identifier, so the consuming devices compare the
identifiers they asked for with the ones they got. The device writes keys to no file; what a
consuming device does with the report is its own rule.

Why a grant. An identifier changed on the way would otherwise make Bob cut a data key that
Alice still holds whole, and hand to his cipher a pad that Alice later uses as a one-time
pad. With grants Bob cuts only keys named in a block that Alice sealed, unless a tag was
forged; a forged tag is the data forgery the model already bounds (`Ticket.toeplitz_bad`:
at most `(6r + q) / 2^(8t)` together with the other failures). An adversary who spends the
carrying key at Bob with a frame of his own stops the keys of that grant from being fetched;
the consuming devices then ask for new keys. That is a denial of service.

A sender holds a data key only after the matching confirmation (section 5.3), so it never
hands out a key of a round the receiver did not accept, except in the event the failure bound
of section 10 charges for: an early confirmation that matched. What the model states about
such keys, and what it does not, is in `TRANSITIONS.md`, row 22. The traffic another cipher
protects with a supplied key is protected by that cipher, under that cipher's assumptions.

### 13.1 The next session from unused keys

The provisioning input of a new session (section 3) may be made of data keys of the current
one. The rule is defined for `IC-PILOT-3`, `IC-PILOT-4`, `IC-PILOT-5` and `IC-PILOT-6`, only between stores
that record control version 2 at provisioning (rule 7 of section 8), only for sessions of mode
`alice-to-bob`, and only with Alice handing the keys out and Bob taking them: in the game of
the theorem (`Rollover.pilot3_rollover`) Alice sends under every data key and the rule takes
keys her device holds, and in that mode Bob holds no key to seal a ticket under. Let `S` be
the size of the provisioning input, `B` the block size, `t` the tag size and
`c = ceil(S / B)`: 3 keys for 2,160 bytes (2,272 for `IC-PILOT-5` and `IC-PILOT-6`) and blocks of 1,024 bytes.

**Control blocks.** A control block is a block of `B` bytes that begins with the six bytes
`49 43 2D 43 54 4C` (`IC-CTL`), then the version (one byte, 2) and the purpose (one byte),
then fields, then zero bytes. Role codes: Alice 1, Bob 2. Profile codes: `IC-PILOT-3` 3,
`IC-PILOT-4` 4, `IC-PILOT-5` 5, `IC-PILOT-6` 6.

* Ticket, purpose 5. Fields: profile code (1), issuer role (1), old session label (8), new
  session label (8), `c` (1), the names of the `c` keys as four-byte integers in network byte
  order, strictly ascending.
* Receipt text, purpose 6. It is not a block: `IC-CTL`, the version, the purpose, then profile
  code (1), issuer role (1), taker role (1), old session label (8), new session label (8),
  then the `S` bytes of the new provisioning input, then zero bytes up to `g · L` bytes. It is
  cut into `g` parts `R_0, …, R_(g-1)` of `L` bytes; `g` and `L` are given below.
* Grant of key supply, purpose 7 (section 13).

Purposes 1 to 4 are not used: a ticket or a receipt with one of them is refused.

The identifier of a data key — two fields, unlike the key identifier of section 13 — is the
old session label as 16 lowercase hexadecimal digits, a hyphen and the name of the key as
eight lowercase hexadecimal digits. The new session label is the first 8 bytes of the SHA-256
of the identifiers of the `c` named keys, in the order of their names, joined by one line
feed (byte `0A`) with none at the end, as ASCII; it is public, and a hash is used only to
make the two sides compute the same label. It does not depend on the profile. Example: for
the old label `a1a2a3a4a5a6a7a8` and the names 8, 9 and 10 the hashed text is the three lines
`a1a2a3a4a5a6a7a8-00000008`, `a1a2a3a4a5a6a7a8-00000009`, `a1a2a3a4a5a6a7a8-0000000a`, and
the new label is `b8d645b55bfd4067`.

**The cut.** The pads of the `c` named keys, in the order of their names, are `c · B` bytes.
They are cut into three pieces that share no byte:

* the provisioning input: the first `S` bytes;
* the receipt key `K`: the next `L + t` bytes;
* the receipt masks `M_0, …, M_(g-1)`: the last `g · t` bytes, `t` bytes each.

Here `g` is the smallest number of parts for which `g · L` bytes hold the 27 bytes of the
fields and the `S` bytes of the input, with `L = c · B - S - (g + 1) · t`: `g = 3` and
`L = 880` for `IC-PILOT-3` and `-4` (`K` is 888 bytes, the masks 24), `g = 4` and `L = 720`
for `IC-PILOT-5` and `IC-PILOT-6` (`K` is 736 bytes, the masks 64). The tag masks of the named keys are not
used. No interface of the device hands out any byte of the three pieces.

The receipt is `T(K, R_0, M_0) ‖ … ‖ T(K, R_(g-1), M_(g-1))`, `g · t` bytes, where `T` is the
Toeplitz tag of section 4 for messages of `L` bytes. It is a function of all pad bits but the
last `8 g t`, added bit by bit to those last bits: the form `Ticket.maskedRho` of the theorem.

**Handing out (Alice).** Alice takes her `c + 1` smallest whole unused data keys in the order
of their names. The first `c` are named; the last one carries the ticket: a data frame
(section 6) whose message is the ticket block. A data key from which keys for another cipher
were cut (section 13) is not whole and is not taken. If there are fewer than `c + 1` such
keys, nothing is taken. Otherwise Alice records in her old store where the new store and its
anchor will be, writes the new store (which waits for the receipt and holds `K`, the masks
and the old label) under a staging name, then, in one step of the old store, deletes the
`c + 1` keys whole, records the transition and closes the old session, and then gives the new
store its final name. Her old session stays closed from then on.

**Sealing the ticket again (Alice).** If the ticket did not reach Bob, or Bob spent its
carrying key on another frame, Alice seals the same ticket block once more under her next
whole unused data key (`rollover --again`): the same named keys, the same new label, the
same new store. That key is deleted, the record of the transition takes the new frame, and
nothing else changes. The step is refused when the new store has opened. If the new store is
lost or was given up, nothing is sealed and the command reports that a new pair is needed
(code 11). With no whole key left nothing is spent (code 7), and the pair needs new
provisioning.

**Taking (Bob).** Bob is given a ticket frame. A frame of the wrong length, under a reserved
name or under a name he sends under is a format error (section 6) and spends nothing. A
frame under a name for which he holds no key — unknown or spent — is refused as a ticket
(state `ticket_refused`, another ticket may pass) and spends nothing either. Otherwise, in
one step of his old store, he
deletes his copy of the carrying key and checks the tag (section 6). He goes on only if the
tag is right, the block is a ticket of version 2 whose fields name his profile, Alice as
issuer, his own session as old session, `c`, names he receives under and the new label of
those names, with zero padding, and he holds every named key whole and unused. If not, the
step ends there: only the carrying key is spent, and his session stays open (state
`ticket_refused`); when a named key is missing, no ticket for the same keys can pass.
Otherwise he cuts the pads of his copies, computes the receipt over his new input, writes his
new store under a staging name, deletes the named keys whole, records the transition with the
receipt and closes the old session, all in that step; then he gives the new store its final
name. Bob's new store is open at once. A session has one transition: given any ticket after
that, Bob returns the same receipt and checks nothing.

**Opening (Alice).** Alice's new store takes no protocol step until it is given a receipt. It
builds the receipt text from its fields and from the input it holds — data-hash key, round-hash
key and the eight root masks, in the order of section 3 — and compares the `g` tags under `K`
and the masks it kept. A receipt that names another old session, or has another length, is
refused without a check (exit code 2). A wrong receipt uses up one of 8 checks; when none is
left the store is abandoned. A right one deletes `K` and the masks and opens the store. Any
channel may carry the receipt.

**What the theorem covers.** `Rollover.pilot3_rollover` (`pilot5_rollover` for the tags of
128 bits; the number of routes is free, so it covers `IC-PILOT-4` too) is a statement about
a model of these rules. The old session ends when the receiver has opened a ticket block;
Alice's device names the `c` keys with the smallest names among those it holds unused by its
own ledger; the receipt is any function of all bits of their pads but the last `8 g t`, added
to those last bits; the adversary sees the receipt, and before it is issued he may name 8
values. If he names the receipt, anything may happen: Alice would open the next session while
the receiver is still in this one. Otherwise, if the receiver opened the ticket and holds his
copies of the named keys, the next session starts from the input cut as above. The
probability of any verdict on one pair of streams exceeds that on another pair by at most
`(60r + 10q + 19r2 + 3q2 + 1) / 2^(8t)`, where `r`, `q` bound the strategy in the old session
and `r2`, `q2` in the new one. A forged ticket, copies that differ and a guessed receipt are
inside this bound. For any number of sessions the bounds add (`Rollover.sessions_tilt`):
`60r + 10q + 1` for every session that rolls over and `19r + 3q` for the last one.

That statement compares two streams: it bounds what an adversary learns, and does not by
itself say how often something forged is accepted. A separate statement does
(`ChainBad.chain_bad`; for two sessions `ChainBad.pilot3_chain_bad` and `pilot5_chain_bad`).
It is a statement about the model, for a chain whose every continuation meets the
conditions of the chain theorem. The probability that in some session of the chain the
receiver accepts a set of route frames or a data frame the adversary made — a ticket or a
grant included —, an early confirmation matches, the two copies of a data key differ, or,
in a session that rolls over, the adversary names the receipt before it is issued is at
most `(60r + 10q + 11r2 + 2q2 + 1) / 2^(8t)` for two sessions: at most `4.50·10^-12` for
`IC-PILOT-3` with all four limits at one million. For a chain it is the sum of
`60r + 10q + 1` for every session that rolls over and `11r + 2q` for the last one. The
bound is not the least possible: the coefficients of a session that rolls over are those
of the secrecy bound, which pay for replacing the secret of the next session by a uniform
one. A rollover that stops — the receiver opened the ticket and lacks a named key — is not
a bad outcome of this statement: nothing forged was accepted. Of a grant it covers the
acceptance of a block Alice did not seal, and not what the bench does with a true grant.

How the model holds a ticket. The text of a ticket names keys and the new label, so it
depends on the run, while the streams of the model are fixed before the game. For the ticket
this is settled by a theorem (`Adaptive.device_eq`). In the game of the device no ticket
stands in a stream: when the strategy asks for a ticket, the device seals a text that is a
function of its own ledger at that moment — the keys it holds unused, in the order of their
names, and the places of the masks of its attempts. That game has exactly the count of the
game of the model on a stream that holds every control block, with a strategy that asks for
the block the device would seal and computes it from what a strategy is shown: the frames,
the receiver's answers, Bob's answer to a set of route frames. That strategy has the same
bounds `r` and `q` and reads the same channels, so the bounds above hold for the game of the
device with the same numbers (`Adaptive.pilot3_adaptive`, `pilot3_adaptive_bad`,
`pilot5_adaptive`, `pilot5_adaptive_bad`; for any number of sessions
`Adaptive.device_sessions` and `device_chain_bad`). When and under which key a ticket is
sealed is the strategy's move, so the device of the model may seal a ticket at any moment
and any number of times. The same is proved for a grant, whose text names data keys and
depends on the run as well (`Compose.compose_eq`; `Compose.pilot3_compose`,
`pilot3_compose_bad`, `pilot5_compose`, `pilot5_compose_bad`; `Compose.made_sessions` and
`made_chain_bad`). In that game the strategy names a request, and the device composes the
block from the request and from its ledger at that moment: a ticket, or a data block, which
is what a grant is in the model. The count equals that of the game on a stream that holds
every block, and the bounds hold with the same numbers; a grant the adversary made and the
receiver accepted is a bad outcome of the chain statement. The device of the model remembers
the keys under which it sealed blocks, and it composes a grant from that memory. In the
model a key is cut for another cipher by sealing a zero block under it, which shows its pad.
A key in that memory is spent: it is not among the keys the device holds unused, and no leaf
of the game names it for the next session (`Compose.made_unspent`), so neither a cut key nor
a key that carried a grant rolls over. Which key is cut is the strategy's choice in the
model, and cutting and granting are separate steps there. The receiver of the model only
records the text of a grant: what the model states about supplied keys is in
`TRANSITIONS.md`, row 22.
A ticket block that reaches Bob through data reception is opened in the model as
well; the bench then performs no rollover, which the model holds as a next session without
a step.

Not covered by a theorem: that this document's rules are what a given program does; that a
device seals a ticket or a grant with exactly the text its rule gives. The bench checks both
by tests and by the exchange with the second program, and the rollover also by vectors
computed by Lean: the names of the keys, the cut of the input and the receipt.
Nor is it a theorem that the keys a ticket names are the keys the next session is cut from:
in the model the next session is cut from the keys Alice's rule names at the end of the
session, and the receiver of the model does not read the text of the ticket; on the bench
they are the same keys, because Alice's session is closed once the ticket is handed out. A
ticket sealed again is a copy on the bench and is computed anew in the game of the device.
The limits of the model itself are listed in `SOUNDNESS.md`. The
next session is a function of the log of this session, which holds no readings of rounds.
A strategy that writes what it read in flight into the log has the same indices and stays
admissible, so the theorems about the chain apply to it with the same numbers and the next
session reads the records (`Recall.recall_roll`, `Recall.recall_made`,
`Recall.recall_spare`); the records change nothing for a payoff that does not read them
(`Recall.record_free`, `Recall.record_freeT`). Data in both directions is not modelled.

**What a ticket shows.** No sealing operation of a device other than handing out accepts a
block that begins with `IC-CTL` (rule 7 of section 8), and a record block cannot begin so:
its bytes 4 and 5 would be a body length above `B - 6`. So a data frame with a right tag
whose block is a ticket was sealed by Alice's handing-out step, for the session, keys and new
label it names, and her old session is then closed — unless the tag was forged, which is
inside the bound above. The carrying key is deleted in the step of its check, and a check
that did not commit releases nothing; every check counts.

**What a receipt compares.** The receipt compares every byte of the two new inputs. If Bob's
input differs from the input Alice's new store holds and both hold the same `K` and masks, a
receipt that Bob computed honestly passes with probability at most `2^-8t` over `K`, for a
difference that does not depend on `K`: some part `R_j` differs, and for two different
messages each XOR difference of two Toeplitz tags is reached on exactly `2^n` of the
`2^(n+w)` keys (`Toeplitz.exact_xu`). In the model the two sides use one input, and copies
that differ are an event inside the bound (`Agree.toeplitz_agree`); the comparison also
catches a fault of a store, which the model does not have, and is not part of the theorem.
One who knows the pads of the named keys can compute the receipt; no interface hands them
out, and Bob cuts a data key only by a grant (section 13).

**Reference vectors.** `vectors-rollover.json` holds bytes computed by Lean from the
definitions of the model. `layout3` (for `IC-PILOT-3`; `IC-PILOT-4` cuts the same bytes, and
its receipt differs by the profile code), `layout5` (for `IC-PILOT-5`) and `layout6` (for `IC-PILOT-6`) each give: `pads`, the pads of the three named keys in the
order of their names; `old_session` and `new_session`, two labels chosen for the vector (the
new one is not the hash of identifiers here); `masks`, the eight root masks of the
provisioning input cut from the pads; `message` and `data_tag`, a block of `B` bytes and its
tag under the data-hash key of that input and a zero mask; `raw` and `round_tag`, a round
value and its tag under the round-hash key of that input and a zero mask; `receipt_parts`
and `receipt_part_bytes`, `g` and `L`; and `receipt`, the receipt for Alice as issuer and Bob
as taker. `rule` lists runs of `IC-PILOT-3` in mode `alice-to-bob`: rounds are started under
the names in `rounds`, in that order, Bob accepts each, and Alice is given the confirmation
only of those in `confirmed`; her hand-over then names the keys in `named` and seals the
ticket under the key in `carrier`.

**States and restart.** A step of a rollover that did not commit leaves at most files under
staging names; they are deleted the next time the old store is opened or a rollover is tried
again, before anything else. Each side's old store records the transition in the same step
that spends the keys. Running the same command again after a failure or a restart finishes
the same transition and prints the same ticket or receipt: a new store left under its staging
name gets its final name (a final name is never overwritten), a finished one is checked to be
the new store of this side. A new store is never made again from the keys: if it is missing
after the spending, the command reports that a new pair is needed. No step reopens a closed
or abandoned store, so no recovery returns spent material to use. Each new store records how
many rollovers lie between it and the first provisioning (`rollover_depth`).

| State | Old store | New store | Command result |
| --- | --- | --- | --- |
| Refused before anything is spent (format, role, anchor, existing file) | unchanged | none | code 2 |
| Too few keys | open (closed for `--again`) | none | code 7, nothing spent |
| Handed out | closed, transition recorded with the ticket | Alice's waits for the receipt | code 0, state `handed_out`, the ticket |
| Ticket sealed again (`rollover --again` on Alice's old store) | closed; one more key spent; the record holds the new ticket | unchanged | code 0, state `handed_out`, the new ticket; code 2 if the new store has opened; code 11 and nothing sealed if it is lost or given up |
| Ticket refused | open; only the carrying key spent | none | code 13, state `ticket_refused`, and whether another ticket may pass |
| Taken | closed, transition recorded with the receipt | Bob's open | code 0, state `taken`, the receipt |
| Receipt refused | — | waits; one check fewer | code 12, state `waiting_for_receipt` |
| Opened | — | open | code 0, state `opened` |
| No checks left, or new store lost or abandoned after the spending | — | abandoned or missing | code 11, state `needs_new_provisioning` |
| Given up (`rollover --abandon`) | — | abandoned | code 0, state `abandoned` |

When the transition cannot complete — Bob lacks a named key, Alice has no whole key left to
seal the ticket again, or the new store is lost or out of checks — Alice gives up her new
store, Bob his (`rollover --abandon`), and a new pair is provisioned independently from a
secret made for it (section 3). An adversary can stop a rollover after Alice has closed her
old session: by frames under the carrying keys delivered to Bob first, which cost Alice one
more key each time; by a frame under a named key delivered to Bob first; or by eight false
receipts. Each is a denial of service; the last two cost a new provisioning. Alice's old
session is never opened again: a rollover is not taken back.

**Anchors.** If the old store opens only with an anchor (rule 5 of section 8), the new store
must have one too, a different file that does not exist yet; otherwise the rollover is refused
before anything is spent. The new anchor is written durably with the new store, under a
staging name, and starts at 0. A side whose old store has no anchor may give its new store one.

**Data and control.** The ticket is sealed under a key Alice has never used. Data frames
sealed by Alice before the hand-over stay valid for Bob until he closes his old session. An
integration finishes the transfer of a file before the rollover, and does not give the ticket
frame to data reception: `receive_data` and `receive_block` would spend the carrying key and
return nothing for a control block; Alice then seals the ticket again. A rollover spends
`c + 1` data keys of the old session, and one more for every ticket sealed again, and uses no
round, mask or counted check; the new session starts with the limits of the old one. Profile,
roles, session mode, limits, counting and the absence of status frames are those of the old
session. Names start again at 8 in every session, and a ticket or a grant carries no label
outside its sealed block. So a ticket or a grant of an earlier session, given to a later one,
is there a frame with a wrong tag under the name it carries: it spends that key, like any
frame an adversary makes up, and is refused. That is the denial of service every made-up
frame causes, with the same worst case: a key spent at Bob that Alice later names in a ticket
stops that rollover. An integration therefore carries the label of the session beside a
ticket or a grant and gives it only to that session: `link.py` refuses a ticket document of
another session before anything is spent, and gives grants to the device only together with
a key identifier of its session. On the routes the envelope of section 7 drops frames of
another label before any key is touched. Deleted keys are removed by an ordinary delete; the store file stays secret material
at rest (rule 5 of section 8).

**Versions.** A ticket or a receipt of another version or purpose is refused, and so is a
ticket that is not a control block (a block beginning `IC-NEXT`). A new store that waits for
a receipt of a version this device does not accept is not opened (`session_state`
`locked_by_an_earlier_version`): the stores are given up and the pair provisioned again. A
store that records a control version below 2 does not roll over and supplies no keys: such a
session may hold keys cut by a bare identifier, or may have been opened again after a
cancellation. A store that holds data keys loaded without rounds takes no round, data or key
step and starts no rollover; `rollover --abandon` still gives such a store up. In both cases
a new pair is provisioned. Rounds and data do not depend on the control version: the programs take for them any
open store that holds no data keys loaded without rounds.

### 13.2 Entropy pool

The secret random bytes of step 3 of section 5.1 may be collected ahead of time. A pool is
a durable queue of secret bytes with three rules. A byte is deleted durably before it is
handed to a round. A round takes all its bytes from the pool or is not started; then no mask
is spent. The pool is never extended by a deterministic generator. A pool is secret material
at rest; rule 5 of section 8 applies to it as to a store.

### 13.3 The interface of the bench device

An application or an integration calls only these operations; methods and attributes whose
names begin with an underscore, and the store itself, are outside the interface (rule 5 of
section 8). `link.py` uses only these operations.

| Operation | What it may be given | What it does |
| --- | --- | --- |
| `provision`, `peek` | a new store path and its input; a store path | creates a store; reads its state |
| `Endpoint(path, anchor)`, `close` | a store and its anchor | opens and closes a store |
| `start`, `receive_round`, `confirm` | round frames | rounds (section 5) |
| `send_data` | any block of `B` bytes that does not begin with `IC-CTL` | a data frame |
| `receive_data` | a data frame | returns the block unless it is a control block |
| `send_block`, `receive_block`, `publish` | record bodies, data frames, an output folder | record blocks (section 7) |
| `issue_keys`, `keys_by_id` | counts, identifiers, grants | keys for another cipher (section 13) |
| `hand_over`, `take_over`, `open_with_receipt`, `abandon` | new store and anchor paths, a ticket frame, a receipt | the rollover (section 13.1) |
| `usage`, `session_limits`, `next_parent`, `ready_chunk`, `progress`, `records_closed`, `outbox`, `published`, `capacity` | — | read the state of the session |

So an application may give `send_data` arbitrary blocks except those that begin with the six
reserved bytes, which it refuses; the device checks and seals its own copy of the block. An
integration keeps two more obligations. The partner's device runs code that keeps rule 7
of section 8. And a ticket frame is given only to `take_over`
and a grant only to `keys_by_id`: data reception would spend their carrying keys.
Another implementation that adds a sealing operation keeps rule 7 for it.

## 14. Profiles `IC-PILOT-4`, `IC-PILOT-5` and `IC-PILOT-6`

Three more profiles use every rule of this document with two parameters changed: the number of
routes `N` and the number of bytes `t` in a tag, a tag mask, a confirmation string and a
child mask. `IC-PILOT-3` is `N = 3`, `t = 8`.

| | `IC-PILOT-3` | `IC-PILOT-4` | `IC-PILOT-5` | `IC-PILOT-6` |
| --- | ---: | ---: | ---: | ---: |
| Routes `N` | 3 | 2 | 3 | 2 |
| Tag bytes `t` | 8 | 8 | 16 | 16 |
| Round value `R = B + 4t` | 1,056 | 1,056 | 1,088 | 1,088 |
| Data-hash key `B + t`, round-hash key `R + t` | 1,032 and 1,064 | 1,032 and 1,064 | 1,040 and 1,104 | 1,040 and 1,104 |
| Provisioning input: the two keys, then eight masks of `t` bytes | 2,160 | 2,160 | 2,272 | 2,272 |
| Fresh random bytes of a round, `N·R + (N − 1)·t` | 3,184 | 2,120 | 3,296 | 2,192 |
| Route frame `4 + R + t` | 1,068 | 1,068 | 1,108 | 1,108 |
| Confirmation frame `4 + t` | 12 | 12 | 20 | 20 |
| Data frame `4 + B + t` | 1,036 | 1,036 | 1,044 | 1,044 |
| Data key of a round: pad and tag mask, `B + t` | 1,032 | 1,032 | 1,040 | 1,040 |
| Receipt of a rollover: parts, bytes of a part, bytes of the receipt | 3, 880, 24 | 3, 880, 24 | 4, 720, 64 | 4, 720, 64 |
| Adversary of the model reads, of each round, at most | 2 routes of 3 | 1 route of 2 | 2 routes of 3 | 1 route of 2 |

The general rules, of which sections 3 to 6 are the case `N = 3`, `t = 8`:

* Hash (section 4): the key has `L + t` bytes, the pad and the result `t` bytes;
  `W_p = (K >> (8t − p)) mod 2^(8L)` for `p = 0 … 8t − 1`.
* Fields of `raw` (section 5): `chunk` is bytes `0 … B + t − 1` (data pad, then data-tag
  mask), then `ack`, the mask for `2i` and the mask for `2i + 1`, `t` bytes each.
* Sender: the fresh random bytes are `raw`, then `N − 1` value shares of `R` bytes, then
  `N − 1` tag shares of `t` bytes. The last value share is `raw` XORed with the others, the
  last tag share is the tag XORed with the others. Route `k` carries name ‖ value share `k` ‖
  tag share `k`.
* Receiver: exactly `N` frames of `4 + R + t` bytes with one name; `raw` and the tag are the
  XOR of the `N` parts.
* A store is provisioned for one profile and does not open as another; a frame of another
  profile's length is a format error.

Reference vectors: `vectors-4.json`, `vectors-5.json` and `vectors-6.json`, built as in section 9 from the same
public stream. `IC-PILOT-4`: provisioning input `s(0) … s(2159)`; round 1 under the name 8
draws `s(10000) … s(12119)` and Alice sends the message `s(12112) … s(13135)`; round 2 under
the name 17 draws `s(20000) … s(22119)` and Bob sends `s(22112) … s(23135)`. `IC-PILOT-5`:
provisioning input `s(0) … s(2271)`; round 1 draws `s(10000) … s(13295)`, message
`s(13264) … s(14287)`; round 2 draws `s(20000) … s(23295)`, message `s(23264) … s(24287)`.
For `IC-PILOT-6` the provisioning input is `s(0) … s(2271)`. Round 1 draws
`s(10000) … s(12191)`, message `s(12176) … s(13199)`. Round 2 draws
`s(20000) … s(22191)`, message `s(22176) … s(23199)`. The overlap belongs only to
the deterministic public fixtures. Operational entropy is independent.
`test_pilot.py` compares the reference endpoint with all these files byte for byte. The second
implementation `independent/ic3.js` covers profiles 3 through 6, key supply and the rollover;
it keeps its stores in memory, so the rules of section 8 about storage, restart and anchors
are not exercised by it.

With two routes the two sites need two separately administered paths instead of three, and
the condition of the model becomes stronger in one respect: an observer who reads both routes
of one round reads its data key. With 128-bit tags the bounds of section 10 are divided by
`2^128` instead of `2^64`; a session then ends when it runs out of names (fewer than `2^31`
rounds), not when its bound is used up.


## 15. Whole-batch evaluation

[Core](CORE.md) uses profile 6 with dedicated local stores, one-way key supply, strict
limits, no publication notices and one pending sending at a time. It uses the same
section 13 grant bytes. For a complete batch, the receiving API derives every identifier
in name and part order internally. No list of identifiers is sent. The interface refuses
partial delivery and retires the receiver if a valid grant names missing payloads. A
complete round without a receiver mask is an ordinary counted refusal. Profile 6 alone does not select this API policy.
A peer must agree on both profile and policy independently of frame lengths. Profiles
5 and 6 share some sizes. A data frame alone cannot identify the profile.
