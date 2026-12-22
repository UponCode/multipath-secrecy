# Soundness and scope

This document states what the Lean development establishes, under which model, and what it does
not establish. It is written for a reader who wants to check each claim against the source.
Theorem names are given as `Module.theorem`, where `Module` is the file `proofs/Module.lean`.
Most modules declare their contents in the namespace `Retry.<Module>` (for example the full name
of `Carry.pilot3_carry` is `Retry.Carry.pilot3_carry`); `Multipath`, `Necessity` and `Toeplitz`
use their own names as namespaces. Many module headers have the sections "What is proved", an
account of the model or assumptions, and "What is not here"; where this document and a module
header differ, the header and the Lean statement are authoritative.

No external audit of the proofs, the model or the code has been performed.

## 1. What is machine-checked, and the trusted base

What is checked is that each stated theorem follows from the definitions. The check consists of
four parts, all run by `bash scripts/check.sh`.

1. The Lean 4.36.0 kernel accepts every module, built with `warningAsError = true`.
2. The audit in `proofs/Audit.lean` collects, for every declaration of the 679 project modules
   (auxiliary declarations included), the axioms it depends on, and fails if any is outside
   `propext`, `Classical.choice`, `Quot.sound`. An unfinished proof appears as `sorryAx` and
   `native_decide` as `Lean.ofReduceBool`, so both are rejected; so is any custom `axiom`. The
   module list of the audit is the same as in `lakefile.toml`, where the folders `proofs/Fixture/`,
   `proofs/Python/`, `proofs/PyBC/` and `proofs/BCRun/` are one library each. The audit fails if a
   module outside the toolchain is loaded and not listed, or listed and not loaded, and the script
   fails if a file of `proofs/` is not listed.
3. Every public theorem of those modules is exported with all its dependencies by `leanexport`
   and re-checked by the independent kernel `nanoda`, with the same three axioms permitted and
   any other axiom a hard error. The names are passed in chunks; the script compares the number
   of checked names with the number of public theorems and fails on a mismatch. Private lemmas
   are not exported by name; they are checked as dependencies of the public theorems that use
   them. If `nanoda_bin` is not found in the toolchain the script exits with code 2 and the
   check is incomplete.
4. Bench steps (section 6), which do not bear on the proofs.

In the last complete run the axiom audit covered 52 383 declarations and nanoda re-checked
16 392 of 16 392 public theorems. The script also fails if one of the main results of sections
3.28 and 3.29 (`fixture_all`, `fixture_bound`, `fixture_four_epochs`, `fixture_link`,
`fixture_slack_small`, `fixtureN_all`, `fixtureN_bound`, `fixtureN_link`, `epoch_slack_small`),
or of sections 3.30 and 3.31 is missing from the exported names: the composed theorems of
`Python.Tree`, `Core_status_sem`, `Core_status_bob`, the composed and reachable theorems of
`Python.Program`, `history_world_bounded`, `pyProvisioned_eq`, `pyHistory_eq`,
`python_every_history`, the joined history (`Py.Joined.next_eq`, `history_eq`, `all_histories`,
`live_eq`, `experiment_eq`, `pointwise`, `bound`), and the call trees of its three commands
(`Py.Program.controller_offer_composed`, `controller_release_composed`,
`controller_rotate_composed`, `prog_handOver`, `prog_takeOver`, `prog_provision`,
`prog_newStore`, `prog_matches`, `prog_openWithReceipt`),
or of section 3.32 is missing (`BCRun.Final`: `all_histories`, `history_sim`, `history_ends`,
`online_history`, `agree`, `finishes`, `agree_ends`, `finishes_ends`, `never_wrong`, `step_exact`,
`exact_after`, `history_exact`, `online_exact`, `step_counted`, `history_counted`, `online_counted`,
`LostAnswer.whole_bytecode`, `client_fits`, `client_boot`, `network_eq`, `pointwise`, `score_eq`, `bound`).

The trusted base is therefore: the Lean kernel or, independently, the nanoda kernel; the three
axioms above; the Lean elaborator only insofar as it produced the terms that the kernels check;
and the statements themselves. The last item is the important one. A kernel checks that a proof
proves its statement. It does not check that the definitions of the games describe the intended
adversary, that the hypotheses of a theorem are the right ones, or that a docstring describes
the statement. Those are matters of reading, and the rest of this document is a guide to that
reading. Docstrings are written to match the statements, but they are not checked.

No Mathlib is used. Probabilities are never divided: every probabilistic statement is an
inequality or equality between natural numbers that count outcomes over finite lists (section
2.4).

## 2. The model

### 2.1 Parties and material

Two devices, a sender (Alice) and a receiver (Bob), start a session from a preloaded shared
secret: a data-hash key, a round-hash key and `p` round masks, all uniform, independent and
unknown to the adversary. Loading this secret is outside the model. Both hashes are Toeplitz
hashes; `Toeplitz.exact_xu` shows that the family is exactly XOR-universal.

A round (attempt) is started by Alice under a mask. She draws a fresh uniform round value,
computes its tag with the round hash under the mask, and splits the value and the tag into
`m + 1` XOR shares each, with fresh uniform masks; route `j` carries the `j`-th value share and the
`j`-th tag share. Bob adds the shares, checks the tag and, if it matches, keeps the parts of the
value: a data key (a pad for one block and a data-tag mask), a confirmation string that he returns
to Alice, and two new round masks. Alice keeps the same parts only when the string she receives
matches. A data block is sealed under one unused data key: one-time pad plus a Wegman-Carter tag
under the data hash. Data travel in one direction, from Alice to Bob.

A session may end with a rollover: Alice names unused data keys, seals a ticket block naming
them, the secret of the next session and a receipt are cut from their pads, and the next session
starts from that secret.

### 2.2 The adversary

The adversary is a strategy: a finite tree whose nodes are steps of the game and whose branches
are what the step reveals. It is computationally unbounded in the sense that the tree is an
arbitrary function of everything revealed so far. It has no randomness of its own; a randomized
adversary is a mixture of trees, and extending a bound that holds for every tree to such a
mixture is an averaging argument that is not formalized.

The steps available in the main game family (`Veil.VPlan`, played in `Veil.veilX`,
`Carry.carryGame` and their descendants) are:

* ask Alice to start an attempt under a named mask, naming at the same time a set of routes to
  read; if the start takes place, the strategy at once receives the value shares and tag shares on
  those routes, and in either case it learns whether the start took place;
* deliver an attempt to Bob, choosing for every route, read or not, a shift or a whole
  replacement of the value share and of the tag share, and a rule that fixes what to bring Alice
  given Bob's answer; it learns whether Bob accepted and his string;
* compose and deliver a round of its own (`solo`);
* bring Alice an answer before Bob has processed the attempt (`early`);
* let Alice process a delivered answer (`confirm`);
* restart Alice or Bob between steps;
* ask Alice to seal any block of the stream under any data key; it receives the data frame, or
  the zero packet if no frame was produced;
* deliver any data packet to Bob, including its own; it learns the outcome of the tag check.

Attempts may be delivered in any order, any number of steps after their sending, or never.

Later game families extend this. In `Late.veilL` and `LateAcc.veilA` a string brought to Alice
after Bob's answer, chosen from everything seen by then, is one comparison per attempt; in
`Settle.veilF` and `Known.veilK` a wrong late string closes Alice's wait as the device does, and an
adversary that knows Alice's string need not name it at delivery. In `Routes.XPlan` the
adversary reads the routes of an attempt one at a time, choosing the next by what it has read.
`Recall.record` and `Joint.recordX` write what was read into the log, so that later steps and later
sessions can use it. `Joint.veilJ` combines the three extensions in one game; when the
continuation after a stop and the payoff after a matched late answer read neither the rest of
the strategy nor the attempts in flight (`Routes.Flat`), its count equals the count of
`Known.veilK` for a translated ordinary strategy that reads the first routes in a row
(`Joint.joint_exact`).

### 2.3 Budgets

The strategy type carries three indices that bound the steps on every path: `e` the sendings that
take place, `r` the deliveries of attempts in flight plus the rounds of the adversary's own, `q`
the steps `early` (which in the late-answer games also carry late answers). A step costs its
unit even when no check or comparison follows. Refused starts, deliveries without an attempt in
flight, `confirm` steps, restarts, sealing of blocks and deliveries of data packets cost nothing:
their number is unbounded. `e` does not enter any bound. `p` is the number of shared masks at the
start of the session; it enters only the late-answer term `p + 3r`. In the chain theorems each
session has its own `r`, `q`, `p`.

### 2.4 Probabilities as counts

A game's count for a strategy is the number of variants of the parties' randomness (hash keys,
masks, round values, splitting masks, and in the explicit comparison games the fresh strings)
for which the verdict is "yes"; a repeated element of a list acts as a weight. A bound has the
form

    2^(w+1) · count₀ ≤ 2^(w+1) · count₁ + β · (number of all variants)

so that, dividing by the number of variants, the probability of "yes" in world 0 exceeds that in
world 1 by at most `β / 2^(w+1)`. The number of all variants is itself a theorem (for example
`Carry.carry_total`), and the passage from the per-variant count to this form is proved
(`Carry.carry_fraction`), not done by hand. In the chain theorems the same form is packaged as
`Rollover.SecTilt` (two worlds, one-sided) and `ChainBad.SecBound` (one game, upper bound), where
`N` bounds the count of each game at each secret.

The profile `IC-PILOT-3` has 1024-byte blocks and 64-bit tags, masks and confirmation strings
(`w + 1 = 64`); `IC-PILOT-4` is the same with two routes; `IC-PILOT-5` and `IC-PILOT-6` have 128-bit tags. Theorems
named `pilot3_…` are the instances with `s = 1023`, `w = 63`, and only they have `2^64` in the
statement.

### 2.5 The distinguisher

In the secrecy statements the two worlds differ only in the data stream (or, for key supply, in
what a request for a spare block returns). The verdict at a leaf of the strategy is a fixed test
`T` on the log of the game, taken without the round observations, and the strategy may also
announce a bit at its last step (`Conceal.say`), which the test reads; since the announcement is
any function of what the strategy received, this covers what it read in flight. The log contains
every data frame emitted, every outcome of a data check, and for each delivered attempt Bob's
answer, his string and whether Alice received the confirmation. The two streams must have the same
shape (equal numbers of blocks suffice); `Conceal.shape_needed` shows that this cannot be dropped.

## 3. Results

Each item lists the bound and the hypotheses that the statement carries. "Two-sided" means that the
statement contains both inequalities.

### 3.1 One round, passive adversary

* `Multipath.partial_view_perfect_secrecy`: for a split of a key of any length into `m + 1`
  packets with `m` uniform masks, an observation of any set of at most `m` routes is produced by
  the same number of mask tuples for any two keys. This is perfect secrecy in counting form.
  Hypotheses: the adversary is passive, the set of routes is fixed for the round. The exact count
  is `Multipath.mask_count_exact`; `Multipath.combine_split` is correctness;
  `Multipath.all_tapped_mask_count` shows that with all routes observed the observation
  determines the key.
* `Necessity.all_tapped_cannot_grow`: for any protocol over `c` routes with independent private
  coins, if every route is observed by a passive adversary and the parties always agree on a key
  perfectly secret with respect to what is observed (zero tolerance in the counting form of
  `PublicKeyGrowth.SecretWithin`), the key is no longer than the shared
  secret. `Necessity.all_tapped_approximate_bound` is the version with tolerance.
  `Necessity.closed_channel_escapes` shows that with one closed route a 1-bit key from a 0-bit
  secret exists. `Necessity.deterministic_split_leaks`: if the packets are a function of the key
  alone and Bob recovers the key, any two distinct keys are separated by observing one route.

### 3.2 One session, active adversary reading in flight

* `Veil.toeplitz_veil`: the fraction of variants in which the receiver outputs records that are
  not a prefix of the stream, or a bad outcome of the game occurs, or an early answer matches
  Alice's string, is at most `r/2^v + 4r·(2^-(8(s+1)+v+c+2(w+1)) + 2^-(w+1)) + q/2^c`, for a
  record stream satisfying the format condition `Fits` and a strategy that reads at most `m`
  routes in every sending (`VPlan.Incomplete`). For the parameters of `IC-PILOT-3` the docstring
  gives the arithmetic `5r/2^64 + r/2^8446 + q/2^64`; there is no separate instance theorem.
* `Veil.flight_view_secrecy`: what is read of one attempt on at most `m` routes, without edits,
  does not depend on the round value, even for an adversary that knows the hash key and mask.
* `Veil.read_publishes`: in a specific run with reading in flight and no edits, the one record is
  delivered exactly in every variant and no bad outcome occurs. This is correctness for that run,
  not a general liveness statement.
* `Carry.toeplitz_fraction`: in the game stopped at the two events (an early answer matches; Bob
  accepts a round of the adversary's own), the fraction of "the test said yes, or an early answer
  matched" for one stream is at most that for another stream of the same shape plus
  `(9r + q)/2^(w+1)`. The statement is one-sided; its hypotheses are symmetric in the two
  streams, so it also applies with the streams exchanged.
* `Carry.pilot3_carry`: in the game with a continuation, the fractions of "yes" for two streams of
  the same shape differ by at most `(19r + 3q)/2^64`, two-sided. Hypotheses: `P.Incomplete`;
  the continuations after the two events are arbitrary, one per world, subject only to
  `Carry.Bounded` (count at most `M` times the remaining variants, with `M` equiprobable fresh
  outcomes). `Carry.pilot4_carry` and `Carry.pilot5_carry` are the profiles with two routes and with
  `2^128`.
* `Agree.pilot3_agree`: the fraction of variants that end with both copies of some data key
  present and different, or with a matched early answer, is at most `(5r + q)/2^64`.

### 3.3 Keys handed to another cipher

The bench may leave a data key unused for data and hand it to another cipher. The real world shows
the strategy the pad of the key.

* `Carry.pilot3_keys`: the world of an all-zero stream, whose every data frame shows the pad, and
  the world of any stream of the same length differ by at most `(19r + 3q)/2^64`, two-sided, for
  each stream separately.
* `Supply.pilot3_key`, `Supply.pilot3_many`: one data key, or a list fixed before the game, shown
  after all steps of the strategy, against uniform strings: `(19r + 3q)/2^64`, independent of the
  length of the list.
* `Supply.pilot3_spare`: the strategy requests spare blocks under keys of its choice at any time
  and continues; the real world against the average over uniform spare blocks:
  `(19r + 3q)/2^64`, two-sided. `Ask.pilot3_ask`: the same against an explicit game in which the
  `k`-th request consumes the `k`-th of `t` fresh uniform strings, under `Ask.Once` (each spare
  block at most once on every path, a request that returned nothing included, and no block beyond
  them). In the explicit game the strategy receives the string together with its tag under the
  tag mask of the real key (the bench hands out no tag; the model shows the distinguisher more),
  and the game is not free of the key: Alice's record of the sealed text is the string shifted by
  the pad, and Bob's copy of the key stays in the state.
* `Fresh.pilot3_joint_spare`, `Fresh.pilot3_joint_ask`: the same two comparisons for the last
  session of the joint game (section 3.5), with `(19r + 3q + 4(p + 3r))/2^64`, two-sided; the
  explicit version needs `Fresh.FreeX`.

### 3.4 Chains of sessions without late answers

* `Rollover.pilot3_rollover`: two sessions with a rollover by ticket and receipt; the fraction of
  "yes" in one world is at most that in the other plus `(60r + 10q + 19r₂ + 3q₂ + 1)/2^64`, where
  `r, q` bound the first session and `r₂, q₂` the second. One-sided. The instance fixes three
  named data keys, eight masks in the next session, a 192-bit receipt mask and at most eight
  guesses of the receipt; the one in the numerator covers the guessed receipt.
* `Rollover.sessions_tilt`: for every chain of type `Rollover.Sessions`, of any length, the same
  one-sided form with `β` the sum of `19r + 3q` for the last session and `60r + 10q + γ` for every
  session with a rollover. The chain type carries the hypotheses: streams of the same shape, the
  ticket marks, the layout of the cut, `Incomplete` and the strategy annotation of each session,
  and a common number of sessions, routes, masks, count bound and bound for all chains that
  follow one session under different logs and receipt values.
* `ChainBad.chain_bad`: for every chain of type `ChainBad.BadChain`, the fraction of variants in
  which some session has a bad outcome is at most `β/2^(w+1)` with `β` the sum of `11r + 2q`
  (last) and `60r + 10q + γ` (each rollover). A bad outcome is: Bob accepted a round composed by
  the adversary; Bob accepted a data packet (ticket and grant included) that Alice did not seal
  under that key; an early answer matched; the two copies of some key diverged; and in a rolling
  session, the receipt was named before it was issued while Alice holds the named keys.
  `ChainBad.pilot3_chain_bad` gives `(60r + 10q + 11r₂ + 2q₂ + 1)/2^64` for two sessions.
* `Spare.spare_chain`, `Handout.made_spare_chain`: key supply along such chains, against the
  average over values of the spare blocks that are not tickets.

### 3.5 The joint adversary

`Joint.veilJ` is one game in which the adversary chooses routes one by one by what it has read,
brings late answers and records what it read. Common hypotheses of its session theorems
(`Mark.wait_joint_carry_sec`, `Mark.wait_joint_last_bad`, `Mark.wait_joint_made`,
`Mark.wait_joint_made_bad`, `JointChain.wait_joint_roll`): `XPlan.Incomplete` (at most `m` of `m + 1`
routes read in every sending; the type does not ensure it, and `Joint.readAll_not_incomplete`
exhibits a strategy outside it); `Joint.XTame` (no step `confirm i` after a step `early i`);
payoffs bounded (`Carry.Bounded`); continuations after a stop and payoffs after a matched late
answer read neither the rest of the strategy nor the attempts in flight (`Routes.Flat`); in
rolling sessions the conditions of the rollover step on the streams, ticket marks, layout and
strategy (no block requested beyond the stream, no delivery under the reserved numbers).
`Joint.recordX_admissible` shows that adding the record of what was read preserves all these
conditions on the strategy.

* `JointChain.joint_sessions_both`: for every chain of type `JointChain.JointSessions`, with links
  of three kinds (last session; rollover in which the device composes the blocks; rollover by a
  ticket in the stream), the fractions of "yes" in the two worlds differ by at most `β/2^(w+1)`,
  two-sided, with `β` the sum of `19r + 3q + 4(p + 3r)` for the last session and
  `60r + 10q + γ + 4(p + 3r)` for each rolling session. `JointChain.joint_sessions` is the
  one-sided statement; `JointChain.joint_sessions_swap` shows that a chain with the worlds
  exchanged is again a chain.
* `JointChain.joint_chain_bad`: for every chain of type `JointChain.JointBadChain`, the bad outcome
  anywhere in the chain is at most `β/2^(w+1)`, with `11r + 2q + 2(p + 3r)` for the last session
  and `60r + 10q + γ + 2(p + 3r)` for each rolling session. After a matched late answer the game
  pays a parameter `D` within its bound (in the last session, at most the number of remaining
  variants); a matched late answer is counted as bad only to the extent that `D` counts it.
* `JointChain.joint_spare_chain`: key supply in a chain of type `JointChain.JointSpare`: the world
  in which the spare blocks are zero, so that the supplied keys are shown, against the average
  over a list of valid tuples (no tickets in rolling sessions, any values in the last), with the
  bound of `joint_sessions_both`, two-sided. `JointChain.joint_spare_mixed` admits a list that
  also contains tuples with tickets and adds their share to the bound as it is.
* `JointChain.joint_sessions_three`: the chain type is not empty; three `IC-PILOT-3` sessions on
  three routes, eight masks each, with links of all three kinds and `β = 98`. In this example
  the streams are empty and the strategies have no steps, so no rollover takes place.

The term `p + 3r` comes from `Late.late_hit_init` and `LateAcc.acc_hit_init`: the share of
variants in which a late answer matches is at most `(p + 3r)/2^c` per kind of late answer; for an
accepted attempt this bounds the joint event "accepted and matched", not a conditional
probability.

### 3.6 The executable reference receiver

`proofs/Receiver.lean` defines `Receiver.window`, a function Bob's device can run on the bytes
it receives, and its instance `Receiver.pilot3Receiver` for `IC-PILOT-3` (three routes,
1,024-byte blocks, 8-byte tags, the Toeplitz round hash `Receiver.pilot3Hash`). The bench runs
the instance with `lake env lean --run pilot/Receiver.lean`. The input is, for each envelope,
the number of the input it arrived on and its bytes; parsing, assembly and the decision happen
inside the function.

* Format. `Receiver.parse_encode` and `Receiver.parse_sound`: an envelope parses as a route frame
  exactly when it is the canonical envelope of that frame, it arrived on the route it names,
  which is one of the session's routes, its name is in `[8, 2^32)` and the label has 8 bytes.
  Every other envelope leaves the buffer unchanged. `Receiver.frame_name`: the accepted names
  are those of `Pilot.decodeName`; whether a name can start a round (below `2^31`) is checked in
  the decision, not in the format. `Receiver.raw_fields`: the issued fields are the byte ranges
  of section 5 of `pilot/SPEC.md`.
* Assembly and window. `Receiver.window_incomplete` and `Receiver.window_complete` (stated for the
  instance as `Receiver.pilot3_incomplete`, `pilot3_complete`). Both assume of the buffer the
  window starts with that it represents some earlier frames (`Receiver.Represents`) among
  which no set is full (`Receiver.NoneFull`); the empty buffer qualifies
  (`Receiver.represents_nil`, `nonefull_nil`), and the buffer a window leaves qualifies again.
  Under this, for every sequence of inputs, the function either consumes them all without a full set and changes nothing in Bob's state,
  or stops at the first input after which some set is full; the set is `Frames.gather` of the
  frames that parsed (first frame per name and route, `Frames.firstOn`); the decision and the
  new state are those of `Receiver.decideRound`; the buffer left represents the arrived frames
  without that name.
* Decision. The first full set goes to `Receiver.decideRound`. It reaches
  `Pilot.receiveVeiled` only when the name can have children (below `2^31`), Bob holds the
  mask and the check is within the limit; with a limit of 0 even an honest set is refused.
  `Receiver.decide_check`: when the check is reached, the decision is
  `Pilot.receiveVeiled` with Bob's mask on the value shares and the tag shares; a mismatch spends
  the mask, a match issues the material, answers with the name followed by the confirmation
  string and stores the child masks. `Receiver.decide_noChildren`, `decide_limit_strict`,
  `decide_noMask`, `decide_limit_loose` give the refusals and what they change: a name from
  `2^31` and a refusal at the limit change nothing; without a mask the masks do not change,
  but strict counting has already counted the set. `Receiver.decide_accepted_iff` gives the
  exact condition of acceptance. `Receiver.window_honest` and `pilot3_honest`: starting with an
  empty buffer, the three honest envelopes of a round, in route order, are accepted when they
  carry the session label, the tag is computed with Bob's mask and round key, the name is in
  `[8, 2^31)`, Bob holds the mask and the limit is not reached; so the hypotheses of
  `decide_check` are reachable at the real widths. From a partial buffer this need not hold:
  a frame kept from an earlier window holds its place (`Frames.firstOn`), so a different
  frame kept under the same name and route takes the place of the honest frame that follows,
  which can cause the check to fail; whether it fails is decided by the tag check.

Boundaries. One window: the function has no time, no eviction of partial sets and no bound on
their number; the bench drops partial sets by age and number, which is not covered. Bob's state
is his round masks and his check counter; durable storage, the anchor and restarts are outside.
The round hash is `Toeplitz.hash` with the key bits used by `pilot/Vectors.lean`; that this is the
hash of section 4 of the specification is tested on the reference vectors, not proved. Section
3.7 relates the decision to the game.
Trusted: the Lean compiler and the interpreter behind `lake env lean --run`, the harness in
`pilot/Receiver.lean` that turns hexadecimal test input into bytes and prints the results, the
operating system and the transport.

### 3.7 The receiver and the local computation of the step `land`

`proofs/Landing.lean` relates the executable receiver of section 3.6 to the answer the step
`land` of `Veil.veilX` computes for a given flight, mask and edits. This is a local
computation: whether a run of the game reaches that step for the attempt is section 3.8.

* The decision on a tuple of the game. `Landing.landed f edits tagEdits` is the tuple Bob
  assembles when the frames of the attempt `f` arrive after the edits. `Landing.decide_land`:
  when the check is reached (the name is below `2^31`, the limit is not reached), the decision
  is `Landing.landAnswer`. Without a mask it is `noMask`. With Bob's mask it is an acceptance
  exactly when `Veil.vAcc` accepts, with the material `derive` of `Veil.vTheir` and the
  confirmation frame made of the name and the string of `Veil.vReply`; otherwise `badTag`.
  `Landing.decide_land_cases` adds the refusals without a check: a name from `2^31`, and the
  limit (with strict counting always, with loose counting when Bob holds the mask).
  `Landing.solo_check`: Bob's check of any tuple is the tag check of the game's own sending
  `solo` for the sum of the value shares and the sum of the tag shares.
* The adversary at the level of envelopes. One attempt `f` is in flight under the name `i`. The
  adversary's view is `Landing.viewOf f`: the value shares and tag shares on the routes it
  reads, as the step `start` passes them to a plan. A strategy maps the view to a list of
  moves. `pass j value tag` delivers the honest frame of route `j` on its own input with an edit
  of each share (a shift or a whole replacement); `own x` puts any bytes on any input. The
  position of a move, leaving it out and repeating it give delay, loss and repeats. Assumptions
  in the type of moves: the header of an honest frame is not changed without reading the frame
  (a changed name would carry an unread share into another attempt, which the game does not
  express); a share is edited whole (partial overwrites are outside the game, section 10 of
  `pilot/SPEC.md`); the strategy gets the whole view before its first move, which only makes it
  stronger; frames of other attempts are among its own bytes, and frames of other names never
  enter the tuple of `i` (`Landing.others_own`).
* Edits chosen from the view. `Landing.chooseEdits` takes, on each route, the first move that
  puts a frame of name `i` there: a `pass` gives its edits, an own frame the replacement by its
  content. Applied to the moves `S (viewOf f)`, the edits depend on the view and the public
  parameters only. `Landing.gather_inputs`: a full tuple of `i` among the inputs is `landed f`
  with these edits. `Landing.window_lands`, `window_land_answer`, `window_land_cases`: from an
  empty buffer, a window that decides on `i` takes the decision of `decide_land_cases` with these
  edits. `Landing.strategy_edits_from_view` (earlier name `device_strategy_is_land`, kept with
  the same statement) spells out the quantifiers: for every strategy one function from views to
  edits serves every attempt, so a plan of the game can make the same choice in `land` after
  `start`. `Landing.planOf` is only a template of these two nodes: it uses one number for the
  place in the pool and the name on the wire and lands after every start. The two numbers have
  different meanings; they differ at the start of a session and can be equal later
  (`Attempt.coincident_numbers`), so one cannot stand for the other. The plan for the devices is
  in section 3.8.
  `Frames.deliver_setAll`, which gives edits for a tuple after the fact, is not used.
* Other names. `Landing.window_solo`: a window from an empty buffer that stops at another name
  decides on the first full tuple of that name among the adversary's own bytes.
* Frames kept between windows. `Landing.KeptFrom`: the buffer represents frames without a full
  tuple, and under name `i` they hold on each route the first frame among the earlier inputs of
  the same execution. The empty buffer qualifies (`kept_nil`), and a window that decides on
  another name leaves a buffer that qualifies (`kept_step`). `Landing.window_kept_lands`: from
  such a buffer, a window that decides on `i` decides on `landed f` with the edits chosen from all
  inputs since the empty buffer. `Landing.stream_lands` and `pilot3_stream`: in the stream of
  windows the bench runs (`Landing.windows`, called by `pilot/Receiver.lean`), the first window
  that decides on `i` does so, with Bob's state after the windows before it; that state can
  refuse the check with `limit` even when `vAcc` would accept. A frame kept from an earlier window is one of the earlier moves;
  when it is the first at its place it fixes the edit of its route (`Landing.pick_own_first`),
  which is how an honest set that follows it can be refused.
* Examples. `Landing.honest_choose` and `landed_untouched`: the honest delivery chooses the edits
  of the adversary that only reads, and the tuple is the attempt's own.

Boundaries. The theorems cover the first decision under the name of one attempt, and the other
windows only through `window_solo` for the first window. The mask given to `vAcc` is the one
Bob's device holds under the name; `Devices.lean` relates whether masks are present, not their
values, and section 3.8 follows the values for the first attempts. A later full tuple under the
same name is decided by `Receiver.decideRound` and is not related to the game. The restrictions
on the adversary are the assumptions listed above.

### 3.8 The first attempts of a session against a plan of the game

`proofs/Attempt.lean` builds the plan of the game for one attempt of the devices and relates its
nodes to the device's stream, for the first attempts of a session. The adversary is the one of
section 3.7.

* Places and names. At the start of a session the eight shared masks have the places `0, …, 7`
  in the pool of the game and the names `8, …, 15` on the wire; after an attempt lands, the two
  new places hold its children, whose names depend on that attempt. `Attempt.Binds names place
  wire`: the dictionary of `Devices.lean` holds at `place` a name with the wire number `wire`.
  At the start it holds exactly for `place < 8` and `wire = 8 + place` (`binds_root`,
  `binds_init`).
* Whether the device decides. `Attempt.ready` checks that the moves put a frame of the name on
  every route, honest or the adversary's own; it reads the moves and the public parameters only,
  and does not say that the honest frames arrived. `Attempt.decision_from_view`:
  in the stream of windows from an empty buffer, some window decides on the name exactly when
  `ready` holds, windows of other names before it included. `first_decision_from_view`: then a
  first such window exists and decides as in section 3.7. `ready` says that the device decides,
  not how.
* The plan. `Attempt.attemptPlan label wire place taps S …` starts at the place and, after the
  start, lands at the same place with the edits chosen for the name `wire` when `ready` holds
  for the view, and otherwise goes on with a continuation `quiet`, the attempt in flight
  (`afterStart`). `attemptPlan_incomplete`: it reads at most `m` routes when the taps and the
  continuations do. The continuation `quiet` is free and may itself land the attempt; that plan
  is still incomplete (example in `Attempt.lean`). So the plan branches on `ready`, but "the game
  lands exactly when the device decides" needs `quiet` fixed, as below.
* The start of a session. `Attempt.initial_root`: for eight masks of one width (`commonPool`,
  `numbered`) and a place `j < 8`, the pool satisfies `Fidelity.Common`, the ledger allows the
  start at `j`, and the device's mask under the name `8 + j` is Bob's mask at the place `j`.
* The first attempt. `Attempt.first_attempt_game`: from the start of a session the count of the
  game for the plan is the sum over the randomness of the attempt of the count for `afterStart`
  on the view of the flight the game creates, with the attempt in flight at its place.
  `first_attempt_node`: there the attempt is in flight (`land` takes its live branch,
  `veil_live`) and Bob's mask of the game at the place is the device's mask under the name.
  `first_attempt_device`: when `ready` holds, the device's first decision on the name is `limit`
  if the check budget at that point is spent, and otherwise the answer `land` computes there
  with the same mask and edits; when `ready` fails, the device decides nothing on the name and
  keeps the mask. Windows of other names before it keep the mask (`windows_keep_mask`).
  `first_attempt_honest`: without a limit the honest delivery is accepted with the attempt's own
  material. `first_attempt_closed`: with `quiet` ending the plan, the node after the start is
  `land` at the place exactly when some window of the device's stream decides on the name,
  whatever it decides (a refusal at the limit included), with the start allowed, the attempt in
  flight and the game's mask equal to the device's. It is about the next node only.
* Bob's masks after `land`. `Attempt.Agree`: for every place with a name the device holds under
  the name's number exactly Bob's half of the cell at the place, and nothing under numbers
  outside the dictionary. `Attempt.agree_step`: the game's `land` at the place of a name and the
  device's decision on that name, with the check reached, keep the agreement for the dictionary
  with the two children appended (`names_after_root`: as `Devices.wstep` appends them), when the
  numbers of the names are distinct and those of the children are new. It covers acceptance, a
  wrong tag and an attempt in flight without Bob's mask. `first_children` and `second_children`:
  from the start of a session, after one pair of the game's `start` and `land` at a root matched
  with the device's decision on its name, and after two such pairs one after the other at two
  different roots in either order; without a check limit for the second, with no other window
  between them and with the two attempts not in flight at once. The second pair is not tied to a
  node of a plan or to the strategy. `other_window_breaks_agree`: a window of another name with
  a wrong tag before the decision on the attempt spends a mask (9) that a plan with only the
  steps of the attempt keeps, so the agreement of all masks fails there.
* Examples. The single number of `Landing.planOf` is refused at the start; the place 8 holds the
  name 16 or 18 after the first attempt, and after five attempts a place and a name can both be
  16; no delivery and one missing route give no decision and the branch `quiet`; a free `quiet`
  can land; with eight shared masks a window of the name 9 with a wrong tag before the attempt 8
  spends the mask 9, and the attempt is then accepted without a limit and refused with `limit`
  under a strict limit of one check; an attempt in flight whose mask Bob no longer holds still
  changes the ledger of the game.

Boundaries. A whole execution of the devices is not shown to be one run of a plan of the game.
What is missing: a window of another name before the first decision on the attempt is an own
sending of the adversary; section 3.9 puts the game's `solo` for one such window before the
first decision on the target attempt, and more windows are not covered (`other_window_breaks_agree` shows the gap
without it); confirmations,
restarts and a second full tuple under a name are not related; the game has no check budget,
so after a `limit` the two sides part. The invariant for the next step is `Agree` together with
distinct numbers of the names and new numbers for the children of every name not yet landed,
kept by `start`, `land` and `solo`. The bounds of the game, which hold for every incomplete
plan, are therefore not derived here for the device's executions.

### 3.9 One own window before the first decision on the target attempt

`proofs/Stray.lean` relates one window of the adversary's own frames, decided after the first
root attempt of a session starts and before the first decision on it, to the game's own sending
`solo` of `Veil.veilX`. Frames of the target may already be in the buffer. The main
correspondence results `one_window_root`, `one_window_root_game` and `one_window_unnamed` assume
no check limit; `first_window_name` and `one_window_view` hold for any configuration, and
`solo_step` needs the check budget not reached.

* The first window, from the view. `Stray.skeleton` lists the name and route of each frame the
  moves put at Bob; it reads the moves and the public parameters only. `first_window_name`: the
  first window from an empty buffer decides on the name whose tuple is full first in that list
  (`firstName`), and ends without a decision exactly when no tuple is full there.
* The game's own sending. `veil_solo_hit`: when the sending passes Bob's check with his half of the
  cell, the count of the game is the verdict on the state marked forged times the variants of the
  remaining sendings, so the game stops there. `veil_solo_miss`: otherwise Bob's half is taken,
  Alice's stays (`solo_keeps_alice`), and an attempt in flight stays in flight (`inAir_stray`).
* One window, case by case, with the masks in agreement. `solo_step`: for a name at exactly one
  place, its number below `2^31` and the check budget not reached, Bob accepts the adversary's
  tuple exactly when the game's own sending at that place, with the sum of the value shares and
  the sum of the tag shares, passes; when it does not (a wrong tag, or no mask) the masks agree
  after the sending. `window_no_bob_mask`: at a known place without Bob's mask, the receiver
  keeps its masks and a solo check cannot pass or change the pool. For an eligible other name at
  that place, `soloStep` still schedules `solo`. A strict `noMask` decision increments the
  receiver's counter. `window_unnamed`: a number no place has holds no mask on the device; the plan puts
  no step and does not use the number as a place. `window_noChildren`: from `2^31` Bob's whole
  state stays, and the plan puts no step even if a place has the name. With strict counting
  and no check limit, a missing mask costs one check for an eligible name; a name of `2^31` or
  greater is refused before counting. Neither refusal changes Bob's masks, so the agreement of
  masks says nothing about the check budget.
* The plan. `soloStep` gives, from the moves and the dictionary, the own sending for the first
  window when it decides on another name below `2^31` that a place has (`placeOf`), with the key
  and tag of the adversary's first full tuple of that name (`soloOf`); `windowNode` puts it before
  `Attempt.afterStart`, and `windowPlan` starts the attempt first (`windowPlan_incomplete`,
  `window_plan_game`).
* One window in the device's stream. `one_window_view`: when the first window decides on another
  name and the second on the attempt, the first name is `firstName` of the skeleton, the first
  decision is on the adversary's first full tuple of it, `ready` holds for the attempt, and the
  second decision is on the attempt's tuple after the chosen edits, with Bob's state after the
  first; frames of the attempt that arrived earlier stay in the buffer. `one_window_root`: from
  the start of a session, for a window of another root, the plan's node is the own sending at that
  root's place; the device accepts exactly when it passes; otherwise the masks agree after it, the
  decision on the attempt is the answer of `land` with Alice's mask, and the masks agree after the
  game's `land`. `one_window_root_game`: on acceptance the game's count at the node is the value at
  which it stops, with no invariant claimed after it; otherwise it is the count of `afterStart`
  after the own sending, and `afterStart` is `land` at the attempt's place. `one_window_unnamed`:
  for a number no root has, no step; the first decision is `noChildren` or `noMask` and the masks
  stay; the attempt then lands as above.
* Examples. The first name and the own sending for the runs 9 → 8, 32 → 8, a name from `2^31`, and
  an honest frame that arrives before the other window. `other_window_solo_agrees`: the run of
  `Attempt.other_window_breaks_agree` with the own sending in the plan, where the masks agree.
  `unnamed_window_agrees`: 32 → 8. Two attempts with a window between them: 8 → 32 → 10 keeps the
  masks of 8 → 10 and counts one check more; `between_solo_agrees`: with the own sending between
  the attempts the masks agree on the run 8 → 9 → 10.

Boundaries. If the adversary's set is accepted, the game stops before `land`, even when the
device goes on to decide on the target; the agreement after `land` is for the branch where the
game goes on. More than one window before the decision on the attempt, windows after the
decision on it and windows between two attempts are not related to the game by a theorem
(`between_solo_agrees` is one run; section 3.10 follows any number of windows on the device's
side). The check
limit is not modelled by the game; with a limit a window spends budget and the decision on the
attempt can become `limit`. Confirmations, restarts, a second full tuple under a name and Alice's
masks are not related. The bounds of the game are not derived for the device's executions.

### 3.10 The stream of windows as a scan of frames

`proofs/Trace.lean` follows any finite number of windows of the reference receiver, on the
device's side only; nothing in it is about the game, and no check limit is needed.

* The scan. `Trace.tuplesFrom n kept fs` scans the frames `fs` after the kept frames: at the
  first frame with which the tuple of its name is full it records the name and the tuple, drops
  the frames of that name from the kept list and goes on; frames still to come are not touched,
  so a later set of the same name is assembled again. `tuples_step`: one window that decides,
  from a buffer that represents frames none of whose tuples is full, consumes at least one and at most all
  inputs (inputs that do not parse included), the scan begins with its name and tuple, on which
  Bob decides, and goes on from the kept frames without that name and the inputs not consumed,
  which the buffer left represents. `windows_trace`, `stream_trace`: the names, decisions and
  Bob's states of the completed windows are Bob's decisions one after another on the tuples of
  the scan. Each completed window consumes at least one input and contributes one decision. A final
  incomplete window contributes none. The buffer retains partial sets from consumed inputs. The
  unconsumed suffix is passed separately to the next window.
* From the view. `viewTuples` is the scan with a flight of zero shares, each tuple kept when its
  name is not the attempt's; it reads the moves and the public parameters only.
  `tuples_from_view`: for every flight, the names of the scan and the tuples of every other name
  are those of `viewTuples`. `names_from_view`: so are the names the windows of the stream decide
  on. From its moves and the public parameters, the adversary can compute the ordered names of
  completed sets and the contents of every non-target set. Bob's decisions on those sets are
  reproduced by `runDecide` given his initial state, hash function and configuration.
* Before the decision on the attempt. `before_target`: when the windows `pre` decide on other
  names and the next window decides first on the attempt's name, the scan splits at an entry of
  that name; the part before has one entry per window of `pre`, none of the attempt's name, the
  windows of `pre` are Bob's decisions on those tuples, the adversary computes the tuples (not
  the decisions), `ready` holds, and the decision on the attempt is on its tuple after the edits chosen from the moves,
  with Bob's state after `pre`. `no_target`: when `ready` fails, no window decides on the attempt
  and every name and tuple of the scan is computable from the moves. If `ready` is false,
  `afterStart` returns `quiet v`; with `quiet` fixed to `fun _ => .done`, the single-attempt plan
  ends there (`no_target_quiet`, `no_target_done`).
* Examples. 9 → 9 → 8 (the second set of 9 finds no mask), 32 → 9 → 8, 9 → 32 → 8, partial sets of
  8 and 9 kept while 32 decides (4, 1 and 1 inputs consumed), two frames of one route of the
  attempt on both sides of a window (the first counts), the attempt not delivered, and an own set
  accepted before the decision on the attempt. `repeat_before_target` applies `before_target` to
  9 → 9 → 8.

Boundaries. The own sendings of the game for these windows, one plan with a budget fixed for all
views, the stop at an accepted own set and the agreement of the masks are in section 3.11.
Windows after the decision on the attempt and between attempts, the check limit, confirmations,
restarts and Alice's masks are not related.

### 3.11 Own windows before the decision on the attempt, against one plan

`proofs/Foreign.lean` relates any finite number of windows of the adversary's own sets, before the
first decision on the first root attempt of a session, to one plan of `Veil.veilX`. The setting:
eight shared masks, one attempt in flight, an empty initial buffer, `cfg.limit = none`, and a
strategy that chooses its moves from the view.

* The foreign tuples. `Foreign.foreignOf` takes the entries of `Trace.viewTuples` before the first
  entry of the target's name; it reads the moves and the public parameters only.
  `foreign_before`, `foreign_miss`: with or without a decision on the target, the windows before it
  (all windows, without one) are Bob's decisions on `foreignOf`, one after another from his state
  at the start.
* The budget. `budget_exists`: for every strategy there is one number, fixed before any view,
  bounding its moves and so its foreign tuples for every view; the views of a profile are finitely
  many. The proof does not compute it, and it has no useful size. `budget_not_uniform`: no one
  number serves every strategy.
* The plan. `soloFor` gives the game's own sending at the place of the name of a foreign tuple,
  for a number below `2^31` that a place has, with the sums of the shares of the tuple; nothing
  otherwise. A known place whose mask is spent (a repeated name) gets an own sending that passes no
  check. `foreignNode` puts the own sendings one after another, each using one unit of the
  budget, before `Attempt.afterStart`; `foreignPlan` starts the attempt first.
  `foreignPlan_incomplete`: the plan reads at most `m` routes when the taps and the continuations
  do.
* The game along the own sendings. `chain_rejects`: when Bob rejects every foreign tuple, the
  count of the game is that of the tail after the own sendings, from a ledger where only Bob's side
  changed and a pool where Bob's half was taken at each place of a rejected tuple; the masks agree
  with Bob's state after the tuples, the target's cell and flight are as before and the attempt is
  in flight. `chain_stops`: when Bob accepts one, the count is, for some ledger, the verdict on the
  state marked forged times the variants of the remaining sendings, the value of a stop at an own
  sending that passes; which tuple the stop is at is not part of the statement. No invariant is
  claimed after the stop.
* The first root attempt. `foreign_delivered`: when the target is decided after the windows
  `pre`, an accepted foreign tuple gives the count of a stop with the forgery flag set before
  `land`; otherwise the node after the own
  sendings is `land` at the attempt's place with the attempt in flight, the decision on the target
  is the answer of `land` with Alice's mask and the edits chosen from the moves, and the masks
  agree after it. `foreign_missed`, `foreign_missed_done`: when `ready` fails, an accepted foreign
  tuple gives the count of a stop before `quiet`; otherwise the node after the own sendings is
  `quiet` and the masks agree with Bob's state after his decisions (`stateRun`). With quiet fixed to .done, the verdict uses the incoming data state. This branch leaves the forgery flag unchanged.
  Both theorems evaluate the node after the start with the flight given; in `foreign_missed` the
  mask of the flight is any, a generalization, and the start itself is not unfolded.
* Examples. The own sendings for 9 → 9 → 8 (twice at the place 1) and 32 → 9 → 8 (once).
  `accepted_undelivered`: a set of 10 accepted while the attempt is not delivered stops the game.
  `repeat_delivered_agrees`: 9 → 9 → 8 delivered, both sets of 9 rejected, the masks agree after
  `land`.

Boundaries. The plan has one own sending per foreign tuple with a place, so its budget grows with
the strategy; the shorter plan is in section 3.12. Windows after the decision on the attempt, between
attempts, more than one attempt in flight, the check limit, confirmations, restarts and Alice's
masks are not related. The bounds of the game are not derived for the device's executions.

### 3.12 The first own sending at each other root place

`proofs/FirstSeen.lean` keeps, of the plan of section 3.11, only the first own sending at each of
the seven root places other than the target's. The setting is that of section 3.11. The plan reads
the moves and the public dictionary; the secret state only analyses the result.

* The list. `FirstSeen.thin` keeps the first sending at each available place; `short` is `thin` of
  `Foreign.soloList` with the seven other root places. `eligible`: every own sending of
  `soloList` is at one of them. `seven`: the shorter list has at most seven sendings for any moves.
* Repeats. `Dead p s P`: Bob's half at `p` is empty and Bob's slot at `p` in the ledger is fixed by
  `burn`. `dead_step`, `dead_after`: at a dead place an own sending leaves the whole ledger
  `Resume.Sys` and the pool unchanged, and after a rejection the place is dead and stays so.
  `walk` returns the first passing sending with its key and tag and the ledger and pool there, or
  the ledger and pool after all sendings. `walk_thin`, `walk_short`: dropping the repeats does not
  change `walk`.
* The game. `chain_eval`: for any tail, the count of own sendings and then the tail is `finish` of
  the tail with the exact budget left and `walk`: a stop with the forgery flag set at the first
  passing sending, or the tail from the ledger and pool after all. `short_eval`: the same with the
  budget seven and `walk` of the full list. `shortPlan` has a `start`, at most seven own sendings
  and one step for `land` (budget eight after the start); `short_incomplete`: it reads at most `m`
  routes when the taps do. `plan_eq`, `plan_eq_exists`: with closed continuations it has the count
  of `Foreign.foreignPlan` with any budget bounding the moves, including the start and both sums
  over the randomness; such a budget exists for every strategy. `session_eval`: from the start of
  a session the count is the sum over the randomness of the attempt of `finish` of the closed tail
  and `walk` of the shorter list, with the shared mask at the target's place.
* The receiver. `receiver_walk`, `receiver_short`: the receiver's first accepted foreign tuple has
  the name of the place where `walk` stops (the receiver side is compared by this name; the full
  sending, ledger and pool are compared between the two game walks); when there is none, the masks agree with the pool after
  `walk`. `prefix_agree`: the masks agree after every rejected prefix. `short_frame`: `walk` keeps
  the target's cell, the pool's length and the attempt in flight. `short_delivered`,
  `short_node_delivered`: with delivery, the first accepted decision before the target is that of
  `walk`; if there is none, the decision on the target is the answer of `land` with Alice's mask
  and the masks agree after `land`. The node selects the forgery-stop branch exactly when there is an accepted decision in the prefix.
  Otherwise its count is the count of the closed tail. Without delivery the prefix is the whole stream.
  `short_missed`, `short_node_missed`: without delivery, the same for the whole stream, and when
  no decision is accepted the masks agree with the receiver's final state `stateAfter`, a final
  incomplete window included.
* Examples. `all_seven`: repeats, a name without a place and the target leave each other place
  once. `first_hit`: after two rejected sets of 9 a set of 10 passes. `order_matters`: with tags
  0 then 1 at one place nothing passes, with 1 then 0 the first passes; the last appearance must
  not be kept. `tail_matters`: with budget two, two rejections at one place and a tail that spends
  budget left on a passing sending, the full plan counts 0 and the shorter one 1; the equality of
  the plans is for closed continuations.

Boundaries. Seven is the maximum length of the plan's list in this model of the first root
attempt (the list can be empty; `all_seven` shows that seven is reached): it
bounds the own sendings of the game, not the receiver's checks, its counter, its work or the inputs
it reads, and the receiver still runs every window. Windows after the decision on the attempt,
several attempts, the check limit, confirmations, restarts and Alice's masks are not related, and
no bound of the game is transferred to the device's executions; sections 3.13 and 3.14 carry
bounds to two events of the reference receiver and to their union, and sections 3.15 to 3.20 to
an event of two root attempts, without and with a check limit, and with every root decision as
feedback, and to events of three and of eight root sendings.

### 3.13 A bound on acceptance under another name before the target decision

`proofs/ForeignBound.lean` bounds one event of the reference receiver. The setting is that of
sections 3.11 and 3.12: the first root attempt of a session, an empty initial buffer, no check
limit, a label of 8 bytes, at most 256 routes, and a strategy fixed before any secret is drawn that
chooses its whole list of moves from the view of this attempt. In addition the eight shared masks
are drawn independently and uniformly, and the adversary has no other information about them.

* The event. `ForeignBound.before wire rs` is the stream up to the first completed decision under
  the target's name `wire`, rejected or accepted, or the whole stream without one.
  `foreignHit wire rs` holds when some decision of that prefix is accepted
  (`foreignHit_iff_exists`). It is defined on the receiver's output only. Examples: two sets of 9
  rejected and then 10 accepted before the target is in the event; 10 accepted with the target
  incomplete is in the event; the target rejected and then 10 accepted is not; the target
  accepted is not, whatever its material.
* The link. `hit_iff`: on the flight the game's `start` creates, the event holds exactly when
  `walk` of the shorter plan of section 3.12 stops at a passing own sending, with or without
  delivery. `hitMass` counts the outcomes with the event over the round hash keys, the eight masks,
  the value shares and the tag-splitting masks; `count_all` and `total` count all outcomes.
* Through the game. `hit_le_game`: the count of the event is at most the count of `Veil.veilSum`
  with the verdict `badH` for the shorter plan. `toeplitz_transfer`: with the Toeplitz round hash,
  hash keys drawn uniformly from the list `Publish.pubKeys` (this list fixes the distribution of
  that bound) and a plan that reads at most `m` routes of `m + 1`, `Ticket.toeplitz_bad` with
  `e = 1`, `r = 8` (seven own sendings and one step for `land`) and `q = 0` gives a fraction at
  most `48 / 2^t` for a tag of `t` bits.
* Directly. `one_guess`: the mask at a place other than the target's equals a given function of the
  target's mask for one mask in `2^t`. `walk_guess`: an acceptance needs Bob's mask at some place
  to equal the first sending's guess for that place; a repeat after a rejection gets no second
  chance. `fixed_flight`: for a fixed hash key, value shares and tag-splitting masks, the fraction
  of mask choices with the event is at most `7 / 2^t`, a sum over the seven other places that needs
  no independence of the acceptances; any routes may be read, since the other masks do not enter
  the view of this attempt. `seven_bound` averages over any list of keys; `pilot3_foreign` gives
  `2^64 · hitMass ≤ 7 · total` for `IC-PILOT-3` with the reference hash and any fixed key.

Boundaries. The two bounds, `48 / 2^64` and `7 / 2^64` for `IC-PILOT-3`, are for one event and are
not added. The event excludes an acceptance under the target's name (with material other than
Alice's or not), an acceptance after the first target decision, several attempts, the check
limit, confirmations, restarts and secrecy. The bound is over the whole experiment; a bound
conditioned on non-delivery or any other event the adversary chooses is not proved. That a device
draws its masks independently and uniformly and keeps them from the adversary is an assumption;
the Python and JavaScript receivers are related to the Lean reference by tests only. Reading all
routes is allowed for this event only; it is not claimed safe for anything else. Section 3.14
extends the bound `7 / 2^64` to any fixed check limit.

### 3.14 Other material under the target's name, and the union of the two events

`proofs/TargetBound.lean` bounds a second event of the reference receiver and the union with the
event of section 3.13. The setting is that of section 3.13 with two changes: the check limit, the
counting mode and the starting counter are any, fixed before the draw; and the round hash key is
drawn uniformly from its list, independently of the eight masks, and kept from the adversary.
The draw is the same for both events: hash keys, eight masks, value shares, tag-splitting masks.
The strategy chooses its whole list of moves from the view of this attempt; it does not adapt to
the receiver's answers.

* The round hash key. `byteKeys n` lists every byte string of length `n` once (`byte_support`,
  `byte_nodup`). `key_projection`: the loader `keyBits` takes the leading bits in the order of
  `Toeplitz.blist`, and over uniform byte keys every bit list of the used length is taken equally
  often; for the 1,064-byte key of `IC-PILOT-3`, 8,511 of 8,512 bits are used and each 8,511-bit
  list comes from exactly two keys (`pilot3_two`). `pilot3_xu`: the reference hash `pilot3Hash` is
  exact XOR-universal over a uniform 1,064-byte key. This is about a uniform draw of byte strings,
  not about a device's source of key bytes.
* The event. `wrong wire raw rs` holds when the first completed decision under `wire` in the
  stream accepts material other than `Pilot.derive raw`, Alice's (`wrong_iff_first`). The whole
  material is compared (`differs_accepted`): the chunk, the confirmation string and both child
  masks; a difference in one child mask alone is detected (`child_mask_detected`,
  `second_mask_detected`). The confirmation frame carried with the acceptance is not compared
  (`ack_frame_ignored`). A rejection at that decision makes the event false, and so does a stream
  without one; decisions under other names before it are skipped, accepted or not. `breach` is the
  union of `wrong` and `foreignHit`.
* The reduction. `proposal`: with the value shares and the tag-splitting masks fixed, the value
  and the tag that reach the receiver under the target's name are a function of the honest tag
  alone, with no input for the hash key or the mask. `changed_bound` applies
  `AuthRound.forgery_bound` to a one-route attack that sees the honest tag and replaces the value
  and the tag with `proposal`; the device's routes are simulated inside `proposal`, and
  `forgery_bound` holds for every value and every attack, so an attack built from Alice's value is
  allowed. `roots_step`, `roots_run`: a decision under another name keeps the target's mask, since
  an admitted parent has a number at least 8 and its children at least 16, also after an accepted
  foreign set. `wrong_implies`: `wrong` on the receiver's stream implies an accepted change, with no
  hypothesis on earlier acceptances or on the limit.
* The bounds. `target_bound`: for an exact XOR-universal hash, `2^t · countEvent wrong ≤ total`.
  `limit_seven`: `2^t · hitMass ≤ 7 · total` for any fixed limit, counting mode and starting
  counter, since an acceptance of the limited receiver in a prefix implies one of the receiver
  without the limit (`capped`, `prefix_run`; one way only). `joint_bound`: the indicator of the
  union is at most the sum of the two at every outcome, so `2^t · countEvent breach ≤ 8 · total`;
  no independence or disjointness is assumed (`both_events`). For `IC-PILOT-3`: `pilot3_target`
  (`1 / 2^64`), `pilot3_joint` (`8 / 2^64`), `pilot3_positive` (the denominator is positive).

Boundaries. Any routes may be read for these two events of authenticity; secrecy under full
reading does not follow. The bound `48 / 2^64` of section 3.13 is not added to these. The bound
for `wrong` assumes a secret uniform hash key; a constant hash can accept other material
(`target_wrong_only`). The example rules out a bound for an arbitrary hash; it does not show that
exactly uniform keys are needed for every family. Outside: later windows, several attempts with
one hash key (two root attempts are the separate experiment of section 3.15), attempts with child
names, answers the strategy adapts to, separately delivered confirmations, restarts,
durable storage of the counter, and a bound conditioned on delivery or acceptance. The bench does
not print the full material, so `wrong` is not compared between Lean and Python; that a device
draws its masks and hash key independently and uniformly and keeps them secret is an assumption.

### 3.15 Two root attempts with one hash key

`proofs/RootPair.lean` bounds one event of the reference receiver for two root attempts. This is
another experiment than that of sections 3.13 and 3.14; their bounds are not combined with it.

* The experiment. One round hash key is drawn uniformly from its list, and the eight root masks
  (names 8 to 15) independently and uniformly, once, at the start; the same key makes both honest
  tags and every check. Alice's values `x` (under 8) and `y` (under 9), the label, the counting
  mode, the starting counter and the strategy's functions are fixed before the draw. The receiver
  starts from an empty buffer with no check limit and reads one stream in two segments
  (`Scenario`). The first segment is any function of the honest tag of 8. After it, the strategy
  gets the receiver's answers at 8 on the first segment: the list of accepted materials with the
  confirmation frames the receiver formed, empty or with one element; any function of it may be
  used, for instance the frame or silence. The second segment is a function of the first tag,
  these answers and the honest tag of 9. No other answer of the receiver reaches the strategy.
  One run of the receiver on the concatenation computes every decision (`actual`), so a set left
  incomplete at the boundary, masks spent in the first segment and later windows carry over;
  the answers at a root on the first segment are a prefix of its answers on the whole input
  (`reply_prefix`).
* The event `failure` is the union of four conditions on the receiver's output: at 8, the list
  of acceptances over the whole stream is not empty and is not exactly Alice's result for `x`;
  at 9, something is accepted in the first segment, even with Alice's value; at 9, the list over
  the whole stream is not empty and is not exactly Alice's result for `y`; anything is accepted
  at any of the names 10 to 15. Alice's result (`legitimate`) is her whole material
  `Pilot.derive raw` with the confirmation frame the receiver forms for the name: the formed
  frame is compared, its delivery to Alice is not modelled. A late correct acceptance at 8, a
  rejection and a missing decision are not failures; acceptances under child names (16 and up)
  are outside the event (`child_excluded`). The event is not the union of the events of
  sections 3.13 and 3.14 taken over two separate runs.
* The receiver. `root_rx`: in a run without a limit, the whole list of acceptances at a root is
  what the root's mask makes of the first complete set under its name. A rejection spends the
  mask, and an accepted name, at least 8, adds children at 16 and up, so nothing recreates a root
  mask (`keep`, `root_rows`). `scan_prefix`: a set completed in a prefix stays the first one when
  inputs follow.
* The feedback. `feedback`: unless a changed set at 8 is accepted, the answer at 8 on the first
  segment equals `fake`, which the strategy can compute from the first tag alone; the changed set
  is charged in the bound (`firstRisk`). No replacement of the answer is assumed outside that
  condition.
* Name 9. `conditional_second`: for a fixed first tag, two cases exclude each other. If the first
  segment already completes a set at 9, its acceptance is one guess of the fresh mask of 9, made
  before its tag exists. Otherwise the first complete set at 9, if any, is chosen after the second
  honest tag, and `changed_bound` charges it; frames of 9 that arrived earlier are covered by this
  case, and when no complete set at 9 appears at all, name 9 adds nothing. So name 9 costs at most
  one term.
* The shared key. `tag_average`, `two_actual`: for each hash key separately, the other target's
  mask is replaced by its public tag in the finite sums, a bijection for a fixed key; no
  uniformity of the key after an observation is assumed. The targets 8 and 9 together cost at
  most `2 / 2^t`, and the names 10 to 15 one guess of their own mask each (`six`), at most
  `6 / 2^t`.
* The bound. `pair_bound`: for an exact XOR-universal family, `2^t · sampleCount ≤ 8 · total`,
  where `total` is the number of keys times `(2^t)^8` (`count_all`). For `IC-PILOT-3`:
  `pilot3_pair` (`8 / 2^64`) and `pilot3_positive`. `pilot3_flights` applies it to the scenario
  made of two flights with fixed value shares and tag-splitting masks, any routes read;
  `flights_inputs` shows that its two segments are the inputs and views of `Attempt.flightOf`.
  The bound holds for each such pair of fixed data; no theorem averages over the sender's
  generator. In this wrapper the moves of the second segment refer to the sending under 9, so
  an unread honest frame of 8 cannot be delivered late there; `pilot3_pair` itself allows any
  inputs, such frames included, since they are a function of the first tag.
* Examples: two honest attempts (`adaptive_ok`); the answer steers the continuation
  (`reply_steers`); an early acceptance at 9 (`early_nine`); an early rejection spends mask 9, so
  a correct second tag then fails although it passes alone (`first_spends`); a set of 9 across
  the boundary (`crosses_boundary`); a delayed correct 8 (`delayed_eight`); another root
  (`other_root`); a child name outside the event (`child_excluded`); with a constant hash another
  value passes at 8 (`constant_forges`).

Boundaries. `8 / 2^64` is for this event and this experiment only; the equal numbers of sections
3.14 and 3.15 do not give a bound for a whole session of any length. Outside: a check limit
(removing a limit can change the chosen second segment, so an argument about fewer checks alone
does not carry the bound over; section 3.16 proves the bound for any fixed limit); feedback
other than the answers at 8 after the first segment (section 3.17 extends it to every root
decision); adaptation within a segment; a second value chosen after the first answer; more
attempts; child names, whose masks come from the parent's value and need a separate model of
what the adversary knows of it; secrecy under full reading (reading every route is allowed for this event of
authenticity only); delivery and checking of confirmations by Alice; restarts and stored state.
The bound is a sum and is not shown to be tight. The bench runs seven pairs of segments through
the Lean and the Python receivers (section 6); agreement there does not make the two receivers
formally equivalent.

### 3.16 A fixed check limit in the two-root experiment

`proofs/PairLimit.lean` keeps the experiment and the event of section 3.15 and adds a check
limit, fixed in advance with the counting mode and the starting counter. At each limit the
actual answers at 8 of the receiver with that limit choose the second segment (`input`), so
different limits can lead to different inputs; the strategy's functions, Alice's values and the
draw are the same. `violation` is `failure` for the receiver with the limit; without a limit the
two coincide by definition (`no_limit`, `no_limit_count`).

* Two limits. `Tighter lo hi`: whenever `lo` is not reached at a counter value, `hi` is not
  reached either; finite limits are ordered as numbers and no limit is the largest
  (`finite_order`, `top`). In one counting mode, until `lo` is reached the two receivers take
  the same steps with the same states (`same_step`); once `lo` is reached, no later set is
  accepted, in loose counting too, where a name without a mask is still answered `noMask`
  (`stopped`). On one input, the acceptances under each name at `lo` are a prefix of those at
  `hi` (`truncates`).
* Different continuations. `frozen`: on the sets of a first segment, either the decision rows
  at both limits agree, or, for any two continuations, even different ones, the acceptances
  under each name at `lo` are a prefix of those at `hi`; the second case arises when `lo` is
  reached within the first segment, after which the receiver at `lo` accepts nothing more
  (`RootFeedback.halted` and `halted_stream`, section 3.17, state this step: once the rows at
  two limits differ on a segment, the receiver at `lo` accepts nothing more). No equality of the
  states after the boundary is needed. `sets_prefix` and `decisions_prefix`: appending inputs
  keeps every complete set and every completed decision with its state in place, and a set
  incomplete at the boundary may complete later. `adaptive`: a continuation chosen by one function of the decision rows of
  the first segment, evaluated at each limit, keeps the prefix relation under each name.
* Two statements of different scope. The comparison of limits (`adaptive`) holds for any
  function of the full decision rows. The probability bound uses only the feedback of section
  3.15, the answers at 8: `on_whole` and `subevent` give that a violation at `lo` implies a
  violation at `hi` at every draw, `count_le` and `count_chain` that the count of the event does
  not decrease as the limit grows, and `limit_bound` and `pilot3_limit` that
  `2^t · limitedCount ≤ 8 · total`, through `RootPair.pair_bound`. For `IC-PILOT-3` the event
  has probability at most `8 / 2^64` for every fixed limit, counting mode and starting counter.
  With the limit reached at the start, a zero limit included, there is no violation
  (`no_checks_left`), and no set is accepted at all (`stopped`, through `stream_trace`).
* Late frames of the first sending. `mixed`: each move of the second segment names the sending
  under 8 or under 9, so an unread honest frame of 8 can be passed late without its bytes being
  known; the strategy still gets the two views and the answers at 8. `mixed_inputs` shows that
  the segments are the moves applied to the two flights of `Attempt.flightOf`, and
  `pilot3_mixed` gives the bound for any fixed limit. `RootPair.fromFlights` is kept with its
  narrower moves.
* Examples: the limit changes the continuation (`different_inputs`); loose counting does not
  charge a name without a mask (`loose_missing`); a limit reached at the start
  (`already_full`); an early acceptance at 9 stays a violation (`early_stays`); a repeat after a
  rejection costs a check in strict counting only (`repeated_nine`); a set of 8 across the
  boundary with limits 1 and 2 (`split_eight`); interleaved frames of two unread sendings
  (`delayed_unread`).

Boundaries. The comparison is for one strategy, one counting mode, one starting counter and one
draw; counting modes, counters and strategies are not compared (`repeated_nine` shows the modes
deciding differently at one limit). A limit already reached at the start prevents every
acceptance. A positive budget may still run out before delivery. The bound says nothing about
availability. The limit is the reference receiver's check limit; other quotas of the bench
are related to it by rules and tests only. Delivery of confirmations to Alice, secrecy under full
reading, child names, feedback beyond the answers at 8 (section 3.17) and whole sessions stay
outside, as in section 3.15. The bench runs four of these experiments at the limits 1, 2 and none
in both modes (section 6).

### 3.17 Every root decision as feedback

`proofs/RootFeedback.lean` keeps the two sendings, the draw, the event and the fixed limit of
sections 3.15 and 3.16 and gives the strategy more at its one point of adaptation. The second
segment of an `Experiment` is a function of the honest tags of 8 and 9 and of the `report`: the
ordered list of (name, decision) for every complete set under a root name 8 to 15 on the first
segment at the run's limit, with every refusal and its reason (`badTag`, `noMask`, `limit`),
every repeat, and every acceptance with the complete material and the confirmation frame formed.
The report gives no access to the receiver's store: no states, counter or stored masks, no
decisions under child names or names below 8, no timing. The accepted material in it does
contain the derived child masks. Alice's two values stay fixed before the draw. `breach` is the
event of four conditions of section 3.15 with this feedback.

* Limits first. `all_orders` applies `PairLimit.adaptive` to the continuation chosen from the
  report; `cap_good` and `count_monotone` give that a breach at a tighter limit implies one at a
  larger limit at every draw, so the count does not decrease as the limit grows. `halted`,
  `halted_stream` and `report_halts`: once the decision rows, or the reports, of a segment differ
  between two limits, the receiver at the tighter limit accepts nothing more, whatever follows.
* Reconstruction without a limit. `head_reply`, `reconstruct`: without a limit the report is a
  function of the complete sets and of the acceptances at each root. The first set under a root
  spends its mask and is a wrong tag unless accepted; a repeat finds no mask; accepted children
  add masks at 16 and above only. `recovery`: when nothing is accepted at 9 to 15 on the first
  segment, `predict` computes the report from the first segment and the actual answers at 8.
* Reduction. `proxy` is one strategy of section 3.15, fixed before the draw, which gives the
  extended strategy `predict` of the answers at 8. `proxy_good`: where the proxy has no failure
  at a draw, the extended strategy without a limit has no breach at that draw. An acceptance at
  9 in the first segment, or at 10 to 15 anywhere, would be a failure, so the report was
  predicted exactly and both chose the same continuation. Where another root accepted early the
  prediction may be wrong (`before_nine`); that draw is counted already. `charge` and
  `root_bound` bound the count by `RootPair.sampleCount` of the proxy and `RootPair.pair_bound`;
  `pilot3_feedback` gives `8 / 2^64` for `IC-PILOT-3` at every fixed limit, counting mode and
  starting counter. `flights`, `flight_inputs` and `pilot3_views` give the same for two flights
  whose second segment may pass frames of either sending. `projection` and `old_event`: a
  strategy that reads only the acceptances at 8 gives back `PairLimit.violation`, so section 3.16
  is a special case.
* Refusal codes at a finite limit. In loose counting a set under a name without a mask costs no
  check, and an accepted child adds masks; so at a finite limit a refusal code under a root can
  depend on a child decision that the report does not contain. `charge_child` and `indirect`: one
  input, the same honest tags and root masks, two toy hashes; at limit 3 the code at 9 is `limit`
  after an accepted child set and a wrong tag after a rejected one. Without a limit the codes
  agree, and with strict counting they agree in this example (`strict_same`). `after_stop`, by
  separate computations for the two toy hashes: at limit 4 the code at 10 depends on the child
  decision, and where it differs from the run without a limit, that receiver has reached its
  limit. `report_halts` is a different statement: for one input, starting state, hash and
  counting mode, if the reports at two limits differ, the receiver at the tighter limit accepts
  nothing more. It compares no two hashes and does not show what caused a difference. This is
  why the proof compares the
  limits before it reconstructs. It is a boundary of the reconstruction, not a leak of an
  `IC-PILOT-3` key, and nothing here says which codes reach the network or what an interface
  should report.
* Examples: refusal codes steer the continuation (`rejection_steers`); an early acceptance at 9
  (`before_nine`); all roots and a repeat (`all_names`); a late frame of 8 among frames of 9
  with the report (`delayed`).

Boundaries. Two sendings and one point of adaptation; `8 / 2^64` is for this event only. The
report is a strong observer for authenticity, the accepted material with its derived masks
included; it is not a model of what a device shows and gives no secrecy. Outside: three or more
sendings and further points of adaptation (three: section 3.19; eight: section 3.20), a second
value chosen after the report, adaptation within a segment, feedback from states, counters or
child decisions, child names, secrecy, availability, delivery of confirmations to Alice, restarts
and stored state, whole sessions. The bench runs eight first segments at the limits 0, 1, 3 and
none in both modes (section 6).

### 3.18 The strict root report from the input and the root acceptances

`proofs/StrictReport.lean` concerns the reference receiver in strict counting, from an empty
buffer with exactly the eight masks under 8 to 15, for any input, any hash, any mask values, any
starting counter and any check limit, no limit included.

* The cut. In strict counting every complete set under a name below `2^31` costs one check while
  the limit is not reached, whatever its outcome, and a set under a name from `2^31` costs
  nothing (`free_counter`). So the point where the limit is reached is computed from the
  complete sets, the starting counter and the limit (`paid`, `denied`, `tally`). Before it the
  receiver decides and spends masks as without a limit (`split_report`, `same_accepts`); from it
  on, every root decision is `limit` and no mask is spent (`blocked`, `blocked_report`).
* `from_bytes`: the ordered root report is `predictStrict` of the complete sets of the input, the
  starting counter, the limit and the eight lists of acceptances under 8 to 15, and the counter
  after the last decision is `tally` of the sets. No state, mask value, hash or decision under
  another name is an argument. `same_report`: two hashes and two lists of masks with the same
  input and the same root acceptances give the same report, on any run.
* `refusal_codes`: the names and codes of the report (`status`, without the material) are
  `publicCodes` of the sets, the starting counter, the limit and eight bits, "something was
  accepted under this root". The full report also needs the accepted material with its
  confirmation frames.
* Loose counting. `loose_differs`: one input, the same masks, limit 3 and the two toy hashes of
  section 3.17 give the same root acceptances and different codes, so the statement fails there;
  `strict_equal` is that example in strict counting. Examples: a starting counter above the limit
  (`starts_over`), a repeat before the limit (`repeat_before_stop`), a name from `2^31`
  (`reserved_name`).

Boundaries. The eight bits and the accepted material carry information of their own: nothing
here says that they are public, secret or visible on the network, and timing is not modelled.
The result is a reason to prefer strict counting where refusals should be predictable from known
inputs and acceptances; its cost for availability is that a repeat without a mask can use the
last check. The bench's default counting is not changed.

### 3.19 Any number of points of adaptation, and three root sendings

`proofs/Boundaries.lean` and `proofs/TripleBound.lean` give two results.

* Limits at many boundaries. A strategy is a finite list of `Step`s; each sees its own memory,
  the bytes sent so far and all decision rows of the receiver on them from the start, and
  returns new memory and new bytes (`follow`). For two ordered limits, one counting mode, one
  starting state and one strategy: `split_rows` and `split_bytes` give that on a common input
  either the rows agree or the ordered acceptances at the tighter limit are a prefix of those at
  the larger one for any two continuations, and `many` that for any finite list of steps, each
  limit choosing its own continuations, all acceptances in order, under every name and with
  material and confirmation frame, at the tighter limit are a prefix of those at the larger one;
  `many_name` gives it under each name. The rows include the states: this compares runs and is
  not a probability bound for a strategy that reads states.
* Three sendings. `ThreeRoots.Plan`: Alice sends under 8, 9 and 10 the values `x`, `y`, `z`,
  fixed before the draw with the label, mode, counter and the strategy's functions; one secret
  uniform hash key and eight independent uniform root masks. The first segment is a function of
  the tag of 8; the second of the tags of 8 and 9 and of the report on the first segment; the
  third of the three tags, the first report and the report on the first two segments. The
  reports are `RootFeedback.report` at the run's limit. `fault`: at 8, 9 or 10 a nonempty list
  of acceptances other than Alice's single result under that name over the whole input
  (material and confirmation frame compared); any acceptance at 9 on the first segment; any
  acceptance at 10 on the first two; any acceptance at 11 to 15. An early acceptance counts even
  with the right value; a part of a set of 10 before the third sending, a late correct
  completion, refusals and acceptances under child names are not in the event.
* Limits first. `direct` writes the plan as `follow` of two steps; `ordered_three`, `safe` and
  `triple_mono` carry the absence of a fault from a larger limit to a tighter one at every draw.
* Simulation without a limit. `modelOne`, `stageTwo`, `modelTwo`, `stageThree`: the reports and
  the input computed from the public tags alone, the first report from the tag of 8, the second
  from the tags of 8 and 9, assuming that a sent root accepted exactly when its first complete
  set is Alice's value with the honest tag and no other root accepted. `clean`: with no charge
  at 8, 9 and 10 and no acceptance at 11 to 15 on the simulated input, the actual reports and
  input are the simulated ones and there is no fault; nothing is assumed of the simulation on a
  run that already has a fault. `distinct_cases`: an early complete set at 9 or 10 and a later
  first set exclude each other, since a rejected early set spends the mask.
* Counting. `book`: at every draw the fault indicator is at most three charges plus the guesses
  at 11 to 15. `left_tag`: for each key the masks of the other two sent roots are replaced by
  their public tags, so each charge is bounded for every fixed value of the other two tags; no
  uniformity of the key after an observation is assumed, and a future tag never enters an
  earlier choice. `one_target`: a sent root costs one term, a blind guess of its mask when its
  set came early, a forgery otherwise; `cost_three` and `five` give `3 / 2^t` and `5 / 2^t`.
  `triple_free`, `triple_limit`, `pilot3_three`: `2^t · triples ≤ 8 · total` without a limit and
  at every fixed limit, counting mode and starting counter; `8 / 2^64` for `IC-PILOT-3`.
* Three flights. `flightsThree`: the second segment passes frames of the sendings under 8 or 9,
  the third of those under 8, 9 or 10, so earlier unread honest frames can arrive late without
  their bytes being known; `three_inputs` shows that the three segments are the moves applied to
  the flights of `Attempt.flightOf`, and `pilot3_flights_three` gives the bound for every triple
  of fixed value shares and tag-splitting masks.
* Examples: three honest sendings with and without a limit (`honest_three`); the limit changes
  both continuations (`both_boundaries`); an early acceptance at 10 (`early_ten`); a set of 10
  split over the first and third segments (`partial_ten`); a rejected set of 10 spends its mask
  (`rejected_ten`); a late frame of 8 in the third segment of three flights (`late_three`).

Boundaries. `many` holds for any finite number of points of adaptation; the bound `8 / 2^64` is
proved here for three sendings under 8, 9 and 10 in this order, two points of adaptation and
values fixed in advance, for this event only; up to eight sendings in any fixed order are in
section 3.20, which contains this experiment. Outside: a value chosen after a report, adaptation
within a segment, feedback from states, counters or child decisions, child names, secrecy,
availability, delivery of confirmations to Alice, restarts and stored state, whole sessions. The
bound is a sum and is not shown to be tight. The bench runs six three-segment experiments at the
limits 0, 1, 2, 3 and none in both modes (section 6).

### 3.20 Eight root sendings in any fixed order

`proofs/Octet.lean` bounds one event of up to eight root sendings with seven points of adaptation.

* Schedule. `Schedule`: a label, a counting mode, a starting counter, an order of names, Alice's
  value for every name and a strategy, all fixed before the draw; one secret uniform hash key and
  eight independent uniform root masks under 8 to 15. Stage `n` (zero based) releases the tag of
  the name at position `n` if it is a root not seen before (`visible`), and appends any envelopes
  the strategy chooses from the tags released through stage `n`, the input so far and every
  earlier report, newest first; the first stage has no report and the eighth has seven (`advance`,
  `path`). A report is `RootFeedback.report` at the run's limit on the whole input so far, from an
  empty buffer: every root decision with the reason of a refusal, the accepted material and the
  confirmation frame. A repeated name releases nothing, and no mask ever serves a second value; a
  slot with a name outside 8 to 15 is an extra point of adaptation without a release (`idle`); a
  root missing from the order is never released. The strategy knows the values.
* Event. `wrong`: a root accepts anything on the input of the stages before its release, or has a
  nonempty list of acceptances other than Alice's single result over the whole input (material and
  confirmation frame compared); for a root missing from the order every acceptance counts.
  `breachAt`: some root from 8 to 15 is wrong. `eight_event` states it stage by stage for the
  order 8 to 15, without a simulator. An early acceptance counts even with the right value;
  incomplete sets, refusals, a late correct completion and child names are not in the event.
* Simulation and charges. Without a limit, `model` and `simulatedAt` compute the reports and the
  input from the released tags alone. `no_lookahead`: changing a tag not yet released leaves the
  simulated run up to its release unchanged, memory included. `chargeAt` charges a root for a
  complete set before its release that passes, whatever its value, or, if there is none, for a
  changed first set that passes on the whole simulated input; a rejected early set spends the
  mask, so no root is charged for both. `single` and `coupled`: with no charge the real run
  without a limit is the simulated one at every boundary; `account`: the event indicator is at
  most the sum of the eight charges.
* Limits. `as_follow` writes the run as `Boundaries.follow`; `at_limit` and `limit_safe` carry the
  absence of a wrong root from no limit to any fixed limit, each run adapting to its own reports.
  `all_prefixes`: at one draw, no event without a limit is equivalent to `SafeEverywhere`, that
  is, at every fixed limit, every boundary and every prefix of the input there, each root has
  accepted nothing or, only after its release, exactly Alice's result. The strategy is the same
  function in every run and gets no limit as a parameter; a limit that changes within a run is not
  covered.
* Counting. `leave_one`: for each key the masks of all roots other than the charged one are
  replaced by their tags, roots missing from the order included, whose tags serve the count only;
  the charge is then bounded for every fixed value of the other tags (`cost`, through
  `ThreeRoots.one_target`). No uniformity of the key after an observation is assumed, and no
  independence of the charges. `all_roots`: `2^t · countBad ≤ 8 · total` for any exactly XOR-
  universal family; `pilot3_schedule`, `pilot3_eight`: `8 / 2^64` for `IC-PILOT-3` at every fixed
  limit, counting mode and starting counter; `sample_size`, `positive_total`, `pilot3_61`: the
  number of all draws, that it is positive, and `2^61 · countBad ≤ total`, that is `2^-61`.
* Consistency. `liftThree` embeds the plans of section 3.19 as the order 8, 9, 10; `three_paths`,
  `three_event`, `three_count`: the same three inputs, the same event at every draw and the same
  count, for any family of hashes.
* Flights. `flights`: the strategy sees the views of the released flights and the report history
  and chooses moves on any released sending; moves on a sending not yet released are dropped
  (`dropped`). `segment`: each stage is the moves applied to the flights of `Attempt.flightOf`;
  `pilot3_network`: the bound. The value shares, tag-splitting masks and read routes of every
  flight are fixed in advance.
* Examples: the reversed order (`reverse_accepts`); an early correct acceptance under 15
  (`early_even_if_exact`); an acceptance under a root missing from the order (`absent_check`);
  eight acceptances with the report history read at each stage, and the last choice changed by the
  limit 6 (`feedback8`); the first sending completed at the last stage between the two frames of
  the eighth (`late_eight`); an extra boundary between the sendings of 8 and 9 that stops the
  second at the limit 0 (`pause_feedback`).

Boundaries. The bound is for this event, with values and an order fixed before the draw and each
root sent at most once. Outside: a value or an order chosen after a report, a limit changed within
a run, child decisions and child names, secrecy, availability, delivery of confirmations to Alice,
restarts and stored state, whole sessions. The report contains the accepted material with its
derived child masks: a strong observer for root authenticity, and the reason why this argument
does not carry over to child rounds as it stands. The bound is a sum and is not shown to be tight.
The bench runs six eight-segment experiments at the limits 0, 3, 6 and none in both modes (section
6).

### 3.21 Sequential renewal, delayed confirmations and online key material

These are separate games from the eight-root stream in section 3.20. The namespaces are
`Retry.Renewal`, `Retry.Renewal.Post` and `Retry.Renewal.Live`. The source of each bound is
the corresponding Lean definition of the experiment. Conditions from different games cannot
be freely combined.

**Experiment.** Start with eight independent uniform masks named 8 through 15, an independent
uniform key for the round hash, a fixed eight-byte label, an empty buffer and a fixed initial
counter c. Each step has an independent uniform raw word. The counter is a parameter of a
fresh experiment. It does not import a database checkpoint. A finite horizon r counts attempted
steps of this game. Let q be r without a check cap and min(r, max(0, L − c)) with receiver
cap L. Here q counts possible *receiver checks*, unlike the confirmation index in section 3.2.

- `Refresh`, `RenewWire`, `ReserveView`, `Returns`, `Frontier` and `TransitFlow` develop the
  transition, refreshed reserve and byte-level correspondence. `Ledger`, `DualView`,
  `FreshOutputs`, `TransitDemo` and `DeferredAck` supply distribution results, examples and
  delayed availability of children. These earlier games have different feedback and action sets.
- In `PostNetwork` the sender can use a child after the first candidate for its parent has
  matched. Later candidates for that wait have no effect, including after an incorrect first
  candidate. A candidate can depend on subsequent observations. The probability accounting
  charges even a successful guess that the schedule never exploits. `LaterGuess` fixes the
  suffix of the ideal book when counting a guess against a rejected word. `Matching` combines
  that charge with the receiver discrepancy. An unsolicited check may target any live receiver
  name, including one unavailable at the sender after loss or delay of a confirmation.
- `RoutePair.segment_exact` (declaration `Post.segment_exact`) runs the receiver window on a
  public prefix that completes no name, followed by a final frame completing the selected
  name. The hidden share can be shifted as a whole or replaced as a whole. The claimed tag
  can be chosen. An unsolicited set uses a fixed final value, with no hidden input. The
  adversary may see the full masked tag for a sender slot. This is a conservative observation
  in the game. The book also contains dummy entries for the count over unsolicited checks.
- The name must be live at the receiver, within wire range and enabled for this action. An
  invalid choice or exhausted budget ends the experiment. `Post.orphan_denied` and
  `Post.orphan_detected` in `PostTrials` cover a receiver-only child. Even a rejected check can destroy availability.
  `Live.missing_then` gives the local missing-mask state and counter to any continuation.
  The probabilistic experiment of this section still stops there. Section 3.22 continues it.
  Both the general endpoint and the dedicated batch interface now treat a complete set
  without a receiver mask as an ordinary counted refusal.

**What the observer sees.** `Post.real` in `JointIssue` runs byte windows. Its output contains
the receiver book with ACKs and accepted chunks, Alice's credits by sending slot, and the
remaining receiver masks. The final test can also use the round hash key. Alice's private
workspace and remaining masks are excluded. `Post.agreement` gives the direction from an
Alice credit to an equal Bob entry at that slot outside the error event. A lost ACK can leave
only Bob with the block. This does not imply that any application received a key.

**Bounds.** For tag width t and raw width D, the normalized error bound is
`e = 2q / 2^t + q / 2^D`. A bad result includes acceptance of an unsolicited set or deviation
of Alice's credits from the receiver book and first-candidate rule. `Post.network_auth` and
`Post.network_replace` in `RiskLimit` give e for this error and 2e for the difference of
test probabilities in either direction. Replacement uses the same fresh block for matching
copies. In this game the strategy sees ACKs or refusals and public tags during the run.
The blocks are observed by the terminal test. `KeyPieces` gives the uniform cut into 32
ordered 256-bit keys from 1024 bytes without the trailing tag pad. It does not implement a grant.

**Online variant.** In `LivePolicy`, `LiveBudget`, `LiveNetwork` and `LivePrivacy` the next
choice may use the entire current receiver entry, including the accepted block. The current
ballot can use the current ACK and previous entries. Later ballots can use the current block.
`Live.steerNet` applies the offset before selecting the next move and `Live.exhibit` applies
the same offset to both copies in that slot. `Live.Ideal.uniform` is an exact identity for
each fixed offset schedule in the ideal game. `Live.online` averages over an independent tape
of uniform XOR offsets, one per slot, and `Live.fresh_step` gives the uniform law for a fixed
accepted block. `Live.changes_future` checks a case where this changes the next name.

For profile 6, `Live.wide_auth` bounds error by e and `Live.wide_online` bounds distinguishing
advantage by 2e in this adaptive source experiment. Here t = 128 and D = 8704. For q = 2^20,
e = 2^-107 + 2^-8684. This compares the source with a randomized source. It does not promise
that a block deliberately exposed to an observer remains unknown to that observer.

**Fresh draws.** `Post.fresh_layout` in `SplitTapeLaw` splits a
uniform 2192-byte word into 1088 and 1104 bytes. `FreshWire` applies this identity to the
actual joint counts via `Live.sampled_eq`. The plan and the test can depend on all sharing
coins. `Live.send_bytes` identifies the two encoded envelopes of an honest send, using the
first route's independent value and tag shares and the second route's XOR complements.
`Live.sender_contract` instantiates the bounds for `launch` of a schedule of such sends.
This assumes fresh independent inputs. Hardware randomness and equivalence of generators
are outside the proof.

**Grant example.** `LiveUse` uses roots 8 and 9, immediate forwarding of their ACKs and separate
payload and carrier blocks. `Live.grant_feedback` lets the rest of the plan depend on the
32 keys and a sealed control packet. `Live.grant_roundtrip` checks count and honest opening.
It does not prove correctness of the grant text, application binding or a database release.

**Limits.** No bound here covers arbitrary separate inputs across concurrent sends, partial
rewriting of hidden shares, cross-name reassignment, recovery after missing masks beyond
section 3.22,
the sender's own answer limit, grant tampering in this adapter, crash recovery, rollback,
automatic composition over rotations, the consuming cipher or a deployed network.
See [the batch contract](pilot/CORE.md) for the more restrictive local evaluation API.

### 3.22 Continuation after a missing receiver mask

`Onward`, `OnwardNet`, `OnwardPrivacy` and `OnwardWire` (namespace `Retry.Renewal.Onward`)
define a separate game. It does not weaken or replace section 3.21.

**State.** The receiver keeps its actual `State`. A second pool holds masks that the receiver
spent on an unsolicited check while the sender may still use them. Both pools start from the
eight independent uniform roots, the second one empty. The key of the round hash and every
fresh word are independent and uniform. Counting is strict.

**Steps.** Every step is one receiver check of a complete set and costs one unit of the
receiver budget `q = min(r, max(0, L - c))`.
- A sending step uses a name that the sender never sent before and that is a root or a child
  of a parent whose first candidate matched (`ogate`). The plan sees the masked tag. If the
  receiver holds the name, the step is the earlier check. Otherwise the receiver answers
  `noMask` (`Onward.stalled`): the counter advances, nothing else changes, and the sender's
  mask leaves the second pool.
- An unsolicited step carries a fixed set without hidden input and shows the zero tag. If the
  receiver holds the name, the reference refuses and the mask moves to the second pool. The
  actual acceptance of such a set is an error. Its cost is counted over the uniform mask
  (`Onward.forge_once`), not over the hash key. Otherwise the receiver answers `noMask`.
- One first candidate per sent name, chosen at any later time, as in section 3.21. A candidate
  matching a refused or unanswered sending slot is an error (`Onward.late`).
`Onward.run` uses the second pool to check whether a step is admissible. Section 3.23
proves that these multiplicity checks can be dropped from the reference experiment.

**Coupling.** `Onward.run_eq` shows that, outside the error event, the actual byte run
(`Receiver.window` on every check, the sender's store and private log) produces the reference
book and receiver reserve, also across `noMask` answers and unsolicited checks.
`Onward.pay_net` and `Onward.coupled` add the sender's credits.

**Bounds.** With tag width `t` and raw width `D`:
- `Onward.frame`, `Onward.late`, `Onward.onward_limit`: the error event has probability at most
  `2q/2^t + q/2^D` for any finite plan.
- `Onward.wide_net`: profile 6 (`t = 128`, `D = 8704`), an accepted unsolicited set or a
  sender credit that differs from the receiver book and first candidate. For `q = 2^20` the
  bound is `2^-107 + 2^-8684`.
- `Onward.Ideal.uniform`, `Onward.wide_online`: blocks shown to the plan before its next
  choice and to the final test are replaced by blocks shifted with an independent uniform
  offset per slot, the same offset for both copies. The difference of test probabilities is at
  most twice the bound above, in either direction. `Onward.zero_tape` shows that the zero
  offset tape gives the original plan and view.
- `Onward.sender_contract`: the same two bounds for honest sends with the actual split of a
  uniform 2192-byte draw into the round word and the first route's shares.

**Examples.** `Onward.resumed` runs a refused unsolicited set under root 8, the sender's own 8
answered by `noMask`, and an accepted root 9 with both children held. `Onward.forged_flagged`
forces an accepted unsolicited set on a degenerate hash and the event flags it.
`Onward.capped` stops at the counter limit.

**Limits.** Strict counting only. A sending that the receiver never processes, several hidden
words in flight, partial rewriting, cross-name reassignment and loose counting are outside this
game. The sender's remaining reserve is excluded from the final view. An unsolicited check
can still spend a mask. The sender learns only that no ACK came. Availability is outside
the guarantee.

### 3.23 Direct replacement and shared traces

All names below are relative to `Retry.Renewal.Onward`. The assumptions and limits of
section 3.22 apply to the probability bounds.

**Explicit replacement.** In `Redraw.lean`, `Direct.experiment` draws one independent uniform
block per step. With replacement enabled it substitutes that draw for the accepted payload
before the plan chooses its next move. It also substitutes the same draw for each present
copy in the final view. Tags, confirmations and absence of a copy are preserved. The
experiment uses the same tape length even when a draw goes unused. `Direct.feedback`
checks that the first draw can change which root the next step uses.

For the reference process `Direct.trial_eq` fixes the initial state, hash and protocol
randomness and sums over the replacement tape. At each step the XOR translation of a
uniform draw has the same counts as a fresh draw. Induction applies to the continuation
selected with that value. `Direct.direct_shift` lifts this equality to the reference
network and both copies. `Direct.exact_reference` gives equality of reference test counts
with replacement on or off.

Each real experiment costs at most one error bound in comparison with its own reference.
`Direct.wide_direct` therefore bounds the difference between the real source and direct
replacement by `2ε` in either direction. `Direct.sender_direct` uses the honest 2192-byte
layout. These are bounds on the source game. The two replacement methods need not agree
on faulty views. For instance, a shared offset preserves a difference between two unequal
copies while a fresh assignment removes it (`Direct.unequal_copies`).

**Common domain.** In `CommonTrace.lean`, `Bridge.earlier` maps the same adaptive moves to
section 3.21. `Bridge.shared` evaluates a path condition on the earlier byte machine.
Before the check limit, the requested name must occur once at the receiver and must not
have been probed earlier. Each sender name must be fresh. `Bridge.real_common` gives
equality of the resulting views after replacing the earlier machine's synthetic tag at
unsolicited steps by the public zero. Credits and the final receiver reserve are unchanged.
`Bridge.verdict_common` equates the two error predicates. For sender-only paths
`Bridge.sends_equal` needs no projection. The kernel examples `Bridge.projection_needed`
and `Bridge.excludes_stale` show why raw equality and unconditional equivalence would
overstate the result. This comparison does not condition a probability bound on a path.

**Admission.** In `Admission.lean`, an invariant on the union of the two reference pools
retains each unused root and each unused child of a recorded successful send. A probe
can move a mask between pools. A send consumes its parent. A funded parent must have a
successful entry. `Admission.reference_unfiltered` removes the union multiplicity tests
for every reference plan compiled from a network starting at the eight roots.
`Admission.actual_unfiltered` compares the real view with this reference outside the
error event. The sender gate, wire range and receiver budget still apply.

### 3.24 Lost slots and rotation

Names in this section are relative to `Retry.Renewal.Onward.Lifetime`.
The experiment in `LifetimeWire.lean` includes a separate tape for permanently lost
transmissions. The processed tape follows sections 3.22 and 3.23 with strict counting,
profile 6, an initially uniform round hash key and eight independent uniform masks.
The processed plan has `r+3` slots. Let q be the smaller of that depth and the check
limit, or the full depth without a limit. Let l be the number of missing slots.
Fix both sizes and the configuration before the run. Coins are independent across slots
and sessions. A public controller may adapt subsequent sessions using its state.

**Two results.** For any finite horizon n the following bound applies to each result.

```
n * ((2*q + l) / 2^128 + q / 2^8704)
```

- `lifetime_failure` bounds a true halt with the terminal test set to false. A discrepancy
  in the processed book or credits (`broken`), or a correct candidate for a lost slot,
  causes a true halt. Insufficient rotation credits cause a false halt if no error occurred.
- `lifetime_wire` bounds the difference in acceptance probabilities, in either direction,
  between this stopped experiment with an arbitrary final Boolean test of the controller
  and its directly redrawn **reference** experiment. Both sides use the derived seed.
  The reference supplies an independent uniform draw at each slot, using it for each
  present copy. This comparison differs from comparing two real games in section 3.23.

**What may be lost.** The missing slots have no receiver transition. They never complete,
even later. There is at most one final matching-name candidate per slot. It may depend on
the processed view, hash key and all exposed shares. Missing slots cannot fund children.
Treat a send that Bob processed but whose ACK disappeared as a processed slot instead.
For each missing draw the visible body is a fresh 1104-byte share XOR a shift chosen
before seeing that share. Zero gives the first route. The word and masked tag concatenated
give the complementary shift (`other_body`). The shift may use the entire hidden tape and
previous observations. `lens_uniform` and `wire_sum` remove these shifts and split the
2192-byte inputs. The plan can depend even on the exposed sharing coins in advance.
`lost_bound` then charges l/2^128 for guesses, including when no receiver check was spent.
`Session.point` uses the existing fault event once for both agreement and replacement.

This is a separate-slot abstraction. The controller must account for sender names already
spent on losses, never send again under them and never use their children. No equivalence
to erasing arbitrary network events or to a live Python scheduler is claimed. In particular
a partially retained frame later used in a completed set cannot be declared lost.
Neither the hidden route nor the complete masked tag of a missing slot may be revealed.
Use a fixed allowance with unused slots padded by independent inputs and no candidate.
Do not condition the bound on observed losses or on a successful transition.

**Handoff.** The first three processed slots are reserved. `blind` hides their block
values from the online continuation while retaining replies and presence. `hand` drops
the first three book and credit entries from the view passed to the next controller.
It may otherwise see the remaining view, including the final receiver pool and old round
hash key. Only three present sender credits allow continuation. `same_seed` identifies
the corresponding receiver entries outside the error event. From three 1024-byte
payloads in slot order, skip 1040 bytes, take 1104 for the round key and 128 for the roots.
`uniform_cut` and `reseed` prove exact refresh in the reference. `Chain.lifetime` uses
that identity at each induction step, including early halts. No independence of real
successive seeds is assumed.

The handoff is private, synchronized and atomic in this game. The result excludes the
data key, grant and ticket channels, receipt checks, label binding, peer coordination,
persistence, entropy generation, late delivery of missing frames, overlapping attempts
and availability. Use [CORE.md](pilot/CORE.md#rotation-first-evaluation) for the narrower
implementation exercise. The proof covers neither its code nor general reserve selection.

### 3.25 Control sessions with documents

Names here are relative to `Retry.Renewal.Onward.Lifetime.Transition`. The following
experiment has a different interface from section 3.24. It models **control-only**
sessions with a single designated ticket carrier per session. The state passed to the
next session now includes the data hash key. The controller does not see block values.
The application must keep grants, application traffic and other uses of this data key
out of the transition. This restriction is essential to the proof.

For n such sessions, `lifetime_documents` bounds the gap of the terminal tests in either
direction. `lifetime_alarm` bounds a true halt with terminal test false. Both bounds are

```
n * ((2*q + l + 1) / 2^128 + q / 2^8704 + 8 / 2^512).
```

Use the same sampling, strict checking and separate permanent-loss assumptions as in
section 3.24, with q now capped by the full processed depth r. The additional unit in
the 128-bit term pays for a changed ticket. The last term pays for at most eight complete
receipt guesses. These are unconditional bounds. Neither availability nor success after
conditioning on a completed transition follows.

* **Names.** `closed` replaces every block value passed to a continuation by zero,
  preserving acceptance, replies and the visible round information. `publicView`
  redacts both copies. A controller may choose the carrier (>10) from this view.
  `ready` checks that the selected credited sending slots are precisely 8, 9, 10
  and the carrier in this order. Unrelated checks can appear before or between them.
  A refusal does not supply a block. `pick_law` reduces the selected draws to a
  fixed number of independent blocks with a common multiplicity for every test.
  `backed` and `Post.no_unbacked` give the matching receiver entries outside the
  round discrepancy. No global ordering test on the receiver's first three checks
  is needed here. Failure to obtain the four credits ends the experiment.
* **Ticket.** The 1024-byte text is XORed with the carrier pad. Its ciphertext is
  authenticated with the old 1040-byte Toeplitz key and the carrier's 16-byte tag pad.
  The wire identifier is restricted externally to the one designated name. A single
  proposed ciphertext and tag may depend on the legitimate packet. `ticket_check`
  relates verification to equality or the charged substitution event. All passing
  changes are counted, even if the decoder would subsequently reject the text.
  Exact XOR universality gives the additional term 1/2^128. A lost ticket can be
  represented by no delivery. Opening another carrier or trying a second seal is outside.
* **Receipt.** `material` splits the three 1024-byte payloads into a 2272-byte next
  secret, a 736-byte receipt key and four 16-byte masks. `normalize` eliminates the
  pad and mask translations even for a digest that depends on the full next secret.
  Before receipt disclosure the strategy chooses up to eight guesses from the ticket.
  These follow the history of failed comparisons. `before_issue` relates them to
  membership of the expected string. After disclosure the policy may deliver or withhold
  the correct receipt. It can use its value to decide whether the chain continues.
  No assertion is made here about delivery deadlines or the exact remaining retry count.
* **Composition.** `Stage.close` pays once for the source discrepancy and missing slots.
  `send_close` and `send_fresh` are evaluated on the redrawn reference, where
  the old data key remains independent. `combined` and `refresh` give the hypotheses
  of `Chain.lifetime`. The real step uses the old data key and carries the computed
  secret forward. The ideal step requires the original packet and excludes premature
  opening. Neither step reveals the new secret to the controller.
* **Bytes and scope.** `configure` uses carrier 11, the profile 6 text, two supplied
  eight-byte labels, and four 720-byte parts over the exact receipt fields and secret.
  `documents_used` identifies the emitted fields with the arguments of the game.
  The vector in `pilot/DocumentVectors.lean` uses these functions. Python compares
  its own 1044-byte ticket and 64-byte receipt on the same fixed public fixture.
  This is one byte comparison. Parsing arbitrary inputs, agreeing on the carrier,
  provisioning, deriving the label, ruling out collisions, atomic persistence, the
  chronology of the control channel and Python equivalence remain separate obligations.
  In particular the game starts ticket processing at an actual offer with matching
  credits. It does not cover a receiver taking unsolicited tickets before an offer.

In the optional bounded store the receiver also remembers the largest accepted name.
`overtaken` proves a monotonicity fact about such a counter. This neither classifies
all timeouts as permanent nor simulates the Python filter in the probability game.
A slot can still complete after a timeout but before a larger name is accepted.
The final application session, ordinary grants, resealing and online feedback of
application blocks are outside the new bound. See [the bench contract](pilot/CORE.md#bounded-control-chain).

### 3.26 Streaming issuance and rotation

The new experiment in `Retry.Renewal.Onward.Lifetime.Transition.Stream` allows
immediate feedback and an actual derived handoff in the same epoch. Use the
[stream interface](pilot/STREAM.md) with a trusted management path. The earlier
grant protocol and the control-only chain in section 3.25 have separate bounds.

For a finite horizon H, including the last application epoch, the bounds for
`lifetime_stream` and `stream_alarm` are both

```
H * ((2*q + l + 1) / 2^128 + q / 2^8704 + 8 / 2^512).
```

The first theorem compares the terminal Boolean test in either direction with
the direct-redraw reference. The second bounds a true halt when the terminal
test is identically false. This is an unconditional stopped experiment. The
reference replaces accepted material by fresh independent blocks before
feedback. The same draw supplies the matching credit. The theorem concerns
indistinguishability from fresh keys under use. An observer given a key can
of course read it. It says nothing about the security of a consuming cipher.

* **Sampling and observations.** Use the profile 6 layout, strict counting,
  unread-route and edit assumptions, shared initial secret and separate
  permanent-loss tapes of sections 3.24 and 3.25. The wire input per slot
  contains 2192 fresh bytes. The processed depth bounds q together with the
  check cap. Charge l separately, conservatively up to the full start cap.
  There is a single first comparison per missing attempt. The controller sees
  the visible trace including replies and accepted application values. Its
  end-of-epoch observation also includes the old round hash and final receiver
  mask pool. It never gets the control payloads or the old data hash as inputs.
* **Adaptive separation.** `StreamDraw.shield` (file name followed by short
  declaration name) hides payloads below 12 from each continuation. A block
  for an application ID can change the very next step. `shuffle` exchanges
  independent draws only on hidden steps, by induction on the adaptive tree.
  `StreamSelect.selected` gives a common multiplicity for every test after
  fixing the visible history. `StreamMix.compare_step` uses this identity
  before averaging over the old data key. No independence of the schedule
  from previously visible application keys is assumed.
* **Agreement.** Outside the round discrepancy, `matching` identifies the
  receiver row backing any sender credit. `StreamBridge.custody` equates the
  normal reserve used by the machine with the selection from sender credits.
  The receiver may hold additional unmatched values. A one-time local request
  must refer to the same credited ID and provisioned pair. The model does not
  authenticate this request. Network grants and data messages using the ticket
  key are excluded throughout, including the terminal epoch.
* **One check of carrier 11.** With credits 8, 9, 10, 11 the normal branch
  uses the ticket and receipt from section 3.25. The alternate branch chooses
  one packet from the visible history before seeing any offer, including when
  Bob alone has 11. It charges every passing tag and terminates. `blind_count`
  counts exactly one tag-mask guess in 2^128. The branches are exclusive.
  The silent branch also terminates. A policy cannot check a packet in the
  early branch and then continue to a normal handoff in the same experiment.
  Failure to open a ticket ends the chain. No reseal is covered.
  Raw marker 4 checks exact document equality, which implies a passing tag.
  With carrier 11 but missing seed blocks at Bob, charge a check without
  a matching eligible offer to the early branch, even for a forwarded packet.
  This requires its pre-offer information restriction. A packet selected using
  an offer outside that restriction is not justified by this observation.
  The [local controller](pilot/CONTROLLER.md) rejects unrelated tickets earlier.
* **Composition.** `Rounds.close` accounts for processed rounds and permanent
  losses. `combined` adds the document fee. `regenerate` establishes fresh
  next state in the reference, even for a test of the full secret and public
  state. `machine` uses the computed 2272 bytes at the next step in the real
  run. At a normal stop the test may use the application view before the
  attempted handoff. On success the policy can retain ticket and receipt
  observations for later tests. On an alarm the experiment returns true.
  Arbitrary observations of aborted document exchanges are outside this test.
* **Local refinements.** `ticket_iff` and `receipt_iff` characterize the Lean
  parsers on all byte strings. `exact_ticket` equates canonical packet equality
  to the full expected plaintext and tag test. `unique_label` uses a public
  non-wrapping interval within one lineage. `permanent`, `stale_check` and
  `trace_floor` concern a separate monotone admission gate with faithful
  reopens. `receipt_cap` counts only the first eight eligible comparisons.
  `exact_cut` proves ordered lossless 32-byte chunking. These local facts and
  differential tests do not prove a refinement of every Python execution.

* **Serial accounting.** In `StreamAccounting.lean`, a span contains one settled
  start or background traffic. Each arrival carries its verification decision
  and an externally supplied attribution bit. `Accounting.balance` conserves
  the check budget, partitions starts into processed and missing, and bounds
  the former by charged checks and the latter by starts. `cannot_return`
  excludes later acceptance of the settled name. This projection assumes a
  close fence, possibly redundant after success. It does not reconstruct
  attribution, masks, credits or a strategy from packets. See the
  [accounting rules and test coverage](pilot/CONTROLLER.md).

* **Shared decisions and trace validation.** `StreamRules` proves equality
  between six decision trees and their lowered conditional expressions.
  `Machine.receiver_exact`, `answer_exact` and `serial_exact` (in the
  Machine namespace) concern public name effects. `validate_iff` characterizes
  the projected post-state checker. The build compares the emitted Python
  source and tests actual Core histories. [Scope and trusted
  boundary](pilot/CONFORMANCE.md). Re-delivery of a saved control send must not
  expand the visible set of shares across transmissions. Persistent comparison
  state requires trusted storage and at most one charged comparison per send.

* **Publication.** `StreamPublication.lean` proves the registered site order,
  refusal after revocation and supersession of an owner at a new claim.
  Local-first retirement assumes a durable local commit. Transaction order,
  freshness of owner IDs and fidelity of the ledger remain assumptions.
  In the extended single-pair model, StreamCommit.transaction_no_repeat
  proves no repeated (epoch, block name) in responses to a finite sequence
  of serialized registry transactions. It assumes faithful atomic inserts,
  one persistent site history and correct attribution of returned blocks.
  StreamReturn.trace_ids and no_repeated_slot extend that result to the
  decoded (label, name, index) slots of registered release responses.
  The build checks the statement sequence of Controller.release. Since
  section 3.27 the operations of that sequence also carry their Lean meaning
  into the proofs, and release_command and witness_sat state what the sequence
  does to the store and to the site row. The fixed reservation and the decoding
  of a response into (label, name, index) slots remain assumptions; the decoding
  is one of the locked texts of host_table.LOCKED.
  This is neither a whole-program proof nor a claim that independently
  sampled strings cannot coincide.

Use a trusted controller for authenticated IDs, fences, phase changes and
activation. It must enforce an order compatible with the processed and missing
slots. Arbitrary concurrency, the assignment of every network history to
those slots, mixed legacy grants, timing, the database, rollback, side channels,
availability and conditioning on completed handoffs remain outside the claim.

### 3.27 The program of the controller against the specification

The sections above are about models. This one is about the program that ships:
`pilot/controller.py` with `pilot/oem_pilot.py`, `pilot/core.py` and
`pilot/site_ledger.py`, in the registered managed profile 6 with marker 4. The
claim is a safety claim: for every admissible finite execution, what the program
shows is the shown part of one history of a specification of the pair, and the
files at the end represent the state that history reaches.

* **What is compared with what.** `scripts/host_ast.py` translates 81 methods of
  those four files, statement by statement, from the Python syntax tree into
  `proofs/HostSource.lean`, and the build regenerates that file and compares it
  with the source (`scripts/check_rules.py`, step 4 of `scripts/check.sh`).
  Unknown syntax is an error, not a silent skip. Decorators and argument lists
  are compared as well. A leaf of the translation is one SQL statement, one file
  operation or one byte comparison; its Lean meaning is written by hand in
  `scripts/host_table.py` and `scripts/host_lifecycle.py`. Thirty-eight further
  functions, among them the transaction wrapper, the `with` protocol of `Core`, the hash class and
  the file primitives, keep their hand-written meaning and are locked by the SHA-256 of
  their text (`host_table.LOCKED`), with the Lean name of that meaning recorded
  beside each one. A call from a translated method to a project function that
  has neither a translation nor a lock nor a recorded reason stops the build
  (`host_ast.covered`; the comparison is by the short name of the function).
  Planted-defect runs over the proofs are what found the need for that rule.
  What the sources say outside the bodies of their functions is compared with a
  stored hash as well (`host_ast.skeleton`, `host_table.SKELETONS`): imports,
  constants, base classes, decorators, fields, method names, signatures, and
  the `global` statements of the bodies. A change there stops the build until
  the meaning of the names in the translated bodies is read again.
* **Execution model.** `HostRuntime.lean` gives the monad of the translation:
  a result (`ok`, `raised`, `died`), an environment of faults, sample bytes,
  identifier tokens and caller choices, and a world of store files, anchors,
  staged files, handles, the policy and the site row. Every storage operation
  may refuse, write late, lose the process or do both. A transaction restores
  the part it holds; losing the process clears the handles.
* **The trust base, named.** The Python interpreter and parser, the translator
  and the hand-written leaf meanings; SQLite (atomic commit, primary keys and
  `total_changes`); the file operations of the operating system (a failed
  `os.replace` did not replace); the byte functions, which appear as an
  arbitrary structure `Crypto` of which only determinism is used; identifier
  strings as triples; identifier tokens as naturals.
  Section 3.32 replaces the interpreter, the parser and the translator in this list by a machine for
  the captured bytecode and its primitives.
* **What is proved.** `every_history` is the statement above, for any sample
  bytes, token order, faults, caller behaviour and restarts. The per-command
  statements behind it are `start_command`, `receive_command`,
  `finish_command`, `settle_command`, `recover_command`, `release_command`,
  `offer_command`, `rotate_command`, `open_command`, `revoke_sat`,
  `provision_sat`, `create_sat` and `witness_sat`. Of the history itself:
  `program_shows_once` (the identifiers of all shown batches are distinct),
  `program_keys` (each shown batch stood whole, with equal keys in both
  devices), `program_stays_stopped`, `shown_served` and `heirs_agree`. The
  earlier command automaton of `StreamMachine` is a conservative restriction:
  `old_start`, `old_receive`, `old_finish`, `old_fence`, `old_settle` map the
  specification's steps onto it, and `old_keeps_credit` says why the extension
  is needed rather than a translation along it.
* **Excluded from the model.** More than one live controller of the same pair,
  writers outside the controller, restored or cloned store files, a commit
  reported as successful and later lost, exceptions from asynchronous signals,
  the unregistered mode, the raw `Core` and grant interfaces,
  `hand_over(again=True)` and the offline `recover_stream_anchor`.
* **Not vacuous.** The claim is safety, so a program that always refused would
  satisfy it. `pilot/check_host.py` runs the translated controller of
  `HostSource.lean` with the profile-6 byte functions (`pilot/HostRun.lean`)
  beside the Python controller on the same random scripts and compares every
  result and the whole contents of the stores, the policy and the site row.
  Step 14 of `scripts/check.sh` runs six scripts of eighty commands.
* **The transfer to the probabilistic experiment is not finished.**
  `HostChance.lean` states what is missing. A `Peer` is one participant of the
  environment, fixed before any word is drawn: its only input is what the
  program has shown so far, so it is one causal strategy for all outcomes of
  the randomness. `peer_history` says every run under a `Peer` is an admissible
  finite execution. `Mirror` is the remaining premise, written out as a
  structure: one translation of a draw into the program's bytes, one event of a
  program run, and the statement that the program's experiment and the chain of
  `stream_alarm` agree on every key and every draw. `host_chance` proves that
  from such an agreement the program's experiment obeys the bound of section
  3.26 with the same constants, and nothing more. `Mirror.atRest` is the only
  instance, at horizon zero. Section 5 lists what it would take to build one
  that says anything about a sending step. Section 3.28 takes another route for
  one fixed client: it compares the runs of the translated controller with the
  game `byteMachine` directly, without `Mirror`.

**The test of the ticket text.** After `take_over` has found the frame equal to the only ticket that
the session can get, it decrypts the block and tests its text: the prefix, the version, the purpose,
the codes of the profile and of the issuer, both labels, the number of names, zeros after them, their
order and the direction. The translation evaluates this test operand by operand (`ticketTest` in
`proofs/HostStore.lean`), with the leaves listed under "Trusted leaves", in the order of the source and with an exception where Python indexes
outside the text. For the byte functions of profile 6 (`proofs/HostTicket.lean`):

* `ticket_accepted`: a frame of 1044 bytes, the only length that `parse_frame` accepts there, that
  equals the expected ticket has the names 8, 9 and 10 and passes the test. The theorem has no condition on the
  carrying chunk. In the model a chunk shorter than 1024 bytes gives a shorter frame, which cannot
  equal one of 1044 bytes, and any longer chunk gives a frame of 1044 bytes, since the tag always has
  16. CPython's `_ticket` raises `ValueError` for every chunk other than one of 1040 bytes
  (`xor_bytes`, and the width test of the tag), and the transaction is rolled back. A store written
  by this code holds only chunks of 1040 bytes, but this theorem does not assume it: for another chunk
  the model refuses, committing the deletion of chunk 11, or accepts, where CPython raises. That no
  reached store holds another chunk is `history_sized` (`proofs/HostSizes.lean`).
* `takeover_refused`: when the files of the receiver hold a store and its handle agrees with it and is
  Bob's, the checking transaction of `take_over` answers "refused" only if the carrier is not 11, or
  the carrying chunk is not there, or the frame is not the expected ticket, or one of the chunks 8, 9
  and 10 is not there. The test of the text is never the reason. The theorem says nothing about runs
  that end with an exception or a lost process.

These statements are about the translation and the Lean byte functions. That the leaves of the test
render the Python operands is read, not proved; a comparison of `ticketTest` with the condition cut
out of the source and run by CPython is part of step 4 (`scripts/check_ticket.py`).

### 3.28 Four epochs of the fixed client

Section 3.27 is a safety statement about the program; section 3.26 and the sections before it
are statements about games. This section joins the two for one fixed client: the translated
controller of section 3.27, run by a fixed sequence of commands, against the game `byteMachine`
over four epochs. Names are relative to
`Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch`. The model modules are
`HostGame`, `JournalGame`, `Dispatcher`, `Online`, `Six`, `Launch` and `Registry`; the proofs are
in `proofs/Fixture/`, with a proof map in `proofs/Fixture.lean`.

* **The program and its randomness.** The host is the translated controller of
  `HostSource.lean`, run by `Execution.experiment` with the byte functions of profile 6 as Lean
  definitions (`profile6`). Before the first command it is provisioned from a 2272-byte seed
  (`initial`, `withSeed`). Each epoch draws one random bundle from `randoms 6 0`: six 2192-byte
  words, one for each sending, and a replacement tape for the ideal side of the game. `supply`
  gives the host the six words only; the replacement tape never reaches it. `hostScore` counts
  over every 2272-byte seed and every tape of four bundles. A uniform seed is a uniform key of
  `fullKeys` (`HostGame.seedLaw`, used by `seed_and_trace`), so both sides count over the same
  pairs of key and tape.
* **The fixed client.** `Fixture.system` is the client `Fixture.fixed` with the slot order
  `Fixture.slots`, the boot record `Fixture.boot` and the policy `Fixture.specimen` (strict
  receiver with check limit 24). The client issues `Fixture.command`, 23 commands per epoch:
  reopen; six trips of `start`, `receive` with the two frames just shown and `finish` with the
  answer just shown, under the names 8 to 13; a local release of the keys of names 12 and 13;
  in epochs 0 to 2 an offer, a rotation with the document just published and a close; in epoch
  3 a revocation and two closes. After 92 results it issues nothing (`Fixture.stopped`). The
  environment of every command names no storage fault (`Fixture.env`). The client delivers
  every frame in order, at once and unchanged.
* **What the observer sees.** `visibleLog false` keeps, for each trip, the frame of route
  `false` (the first frame of the pair), the answer, and each published document. It drops the
  frame of the other route, the released key batches, verdicts, epoch markers and every other
  local result. A test is any Boolean function of this log.
* **The two sides of the game.** `byteMachine` draws a key from `fullKeys` and one bundle from
  `randoms 6 0` per epoch. Its real side (`false`) runs the byte-level epoch `byteEpoch`. The
  ideal side (`true`) uses `Retry.Renewal.Onward.Lifetime.Transition.Stream.hybrid` from
  `proofs/StreamMix.lean` with both switches set to `true` (section 3.26). The round uses the
  independent replacement tape and the handoff uses the reference rule.

**Results.**

* `fixture_all`: for every key `k` of `fullKeys` and every tape `cs` of four bundles,
  `check Fixture.system (initial Fixture.system k) k cs = true`. At each of the four epoch
  boundaries the host's network log equals the log the game predicts, the game never refuses
  the round of this client and never raises its alarm. This is the premise `ok` of
  `four_epochs`, in the same form. The proof evaluates the 92 commands of the translated
  controller, one step lemma per command (`Fix.e0s0` to `Fix.e3s22`), from an abstract
  description of the process (`Fix.Desc`) with the places of later epochs kept empty
  (`Fix.FarC`); `Fix.host_all` composes them into the four host epochs. On the game side,
  `emit_some` shows that the round is never refused (`honest_fix`: every slot is sent and the
  local payment list equals the one reconstructed from the book), and `emit_epoch` gives the
  game's log of one epoch.
* `fixture_link`: for every key and tape of the support, the host experiment finishes with a
  trace `xs`; for every test, the real side of `byteMachine` on that key and tape returns the
  value of the test on `visibleLog false xs`; and the identifiers of all shown batches are
  distinct. This is `to_experiment` with its premise from `fixture_all`. The identifiers are
  distinct; that the key values are distinct is not stated.
* `fixture_bound`: with `D = fixtureScale w`, `E = fixtureSlack w`, `w = (WC.words 512).length`
  and `M` the number of pairs of key and tape,

  ```
  D * hostScore ≤ D * ideal + E * M,
  D * ideal ≤ D * hostScore + E * M + E * M.
  ```

  Here `hostScore` is `hostScore Fixture.system 4 test` and `ideal` is the score of the ideal
  side of `byteMachine` over four epochs. This is `four_epochs fixture_all`, with the numbers of
  `online_privacy` for `n = 4`. `Fixture.Status` checks that its type is the conclusion of
  `four_epochs` (by `rfl`) and that it reads as above with `fixtureScale` and `fixtureSlack` (by
  rewriting with their definitions).
* `fixture_four_epochs`: the same statement, through `online_privacy` and the simulation
  `Fix.fixture_sim` (the invariant `Fix.Inv` at live epoch boundaries and the stop `Fix.Quiet`
  after the fourth epoch), without `check`. The two paths share the definitions and the host and
  game lemmas; they are two compositions, not two independent proofs.
* `Fixture.Numbers`: `fixture_charge` (`charge Fixture.system.cfg 6 0 = 12 * 2^8704 + 6 * 2^128`),
  `fixture_scale` (`scale = 2^128 * 2^8704`), `fixture_support_pos` (`M > 0`) and
  `fixture_slack_small` (`2 * E * 2^121 < D`).

**As probabilities.** Divide both inequalities by `D * M`. With a uniform 2272-byte seed and a
uniform tape of four bundles, let `H` be the probability that the test accepts the host's network
log and `I` the probability that it accepts the log of the ideal side. Then

```
H ≤ I + ε,   I ≤ H + 2ε,   ε = E / D = 4 * (13 / 2^128 + 6 / 2^8704 + 8 / 2^512),
```

so `|H - I| ≤ 2ε < 2^-121`. The value of `ε` follows from `fixture_charge` and `fixture_scale`.
The coefficient `ε` has the numerical form of the bound in section 3.26 with horizon 4, `q = 6`
and `l = 0`; here the two directions cost `ε` and `2ε` respectively. The division is done here,
not in Lean; Lean states the integer form and `fixture_slack_small`. The uniformity of the seed
and of the tape is part of the statement: `hostScore` and the game count every seed and every
tape once.

**Scope.** The statement is about four epochs of one fixed client of the registered managed
profile 6, run by the Lean translation of the controller with the Lean byte functions of profile
6, with an environment without storage faults, against one observer of route `false`.

* It is not a statement about CPython, SQLite or the operating system. The link from the
  Python source to `HostSource.lean` is the translation and trust base of section 3.27; the
  Lean byte functions are compared with the Python ones by the vectors of section 6.
* It does not cover other clients or command orders, an adversary who delays, drops, reorders
  or replaces frames, storage faults, lost processes and restarts, other observers, or more than
  four epochs (section 3.29 states these results for any admissible session cap). The
  scheduling freedom of the earlier games is not used here: the client of this section
  delivers everything at once.
* The bound compares two experiments on what one network observer sees. It is not a probability
  that the product, a device or a key is compromised, and it says nothing about availability,
  timing, frame sizes, side channels or key storage.

### 3.29 Any admissible number of epochs of the fixed client

The client of section 3.28 runs four epochs because its pair is provisioned with session cap 4.
The controller rotates only while `depth + 1 < session_cap` (`Core.rotationAllowed`, translated
from `core.Core._rotation_allowed`), and `Fixture.boot` and `Six.newDev` fix the cap at 4. This
section states the results of section 3.28 for a pair provisioned with session cap `n` and a
client that uses all `n` sessions. Names are relative to
`Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch`; the proofs are in
`proofs/Fixture/N*.lean`.

**The client and the pair.**

* **Three changes to the system of section 3.28.** `Fixture.systemN n` is that system with:
  - the boot record `bootN n`, which provisions the pair with session cap `n`; the registry
    reserves the labels 24 to `23 + n`;
  - the driver `fixedN n`, which issues the commands of `n` epochs: offer, rotate and close in
    every epoch but the last, and revoke, close and close in the last;
  - the policy `specimenN n`, which rotates while fewer than `n - 1` documents are published.

  `systemN 4` is `system` by `rfl`.
* **Admissible caps.** `Adm n` requires `1 ≤ n` and `21 n + 2 < 2^63`.
  - Request `j` of epoch `e` carries the serial `21 e + j`, and the controller refuses a request
    whose serial is not below `2^63`. `Adm n` keeps every serial of the last epoch below that
    bound. The largest admissible cap is `439208192231179800`.
  - `Adm n` is slightly stronger than the controller's own serial bound (the last request is
    `j = 19` of the last epoch) and has the same largest `n`.
  - The other limits that depend on `n` follow from `Adm n`: the label of a successor and the
    reserved labels up to `23 + n` fit in 64 bits, and in the model provisioning accepts the cap
    because `1 ≤ n < 2^63` (`boot_okN`).
  - The check limit 24, the start cap 20 and the anchor marks apply per store and do not grow
    with `n`, because every epoch opens a fresh store. The registry starts empty, so the
    reservation of the labels 24 to `23 + n` overlaps nothing.
* **How it is proved.**
  - One set of step lemmas with a symbolic epoch `e` covers every epoch: `Fixture.NStep0` to
    `Fixture.NStep5` for the 23 commands of a rotating epoch, and `Fixture.NLast` for the
    revocation and the two closes of the last.
  - They were derived from the concrete step lemmas of section 3.28 by a script that is not
    part of the repository: numbers that change between epochs became linear functions of `e`.
    Their correctness rests only on Lean's check for a symbolic `e`.
  - The boundary `boundG` takes the store mark as a parameter, so the provisioned state (mark 1)
    and the state after a rotation (mark 2) are the same lemma set.
  - The facts about `e` that the controller checks come from the hypotheses by `omega` (the
    request serial, the label width, the session cap) or from the formulas of the boundary
    `startN` (nonzero identities, fresh stamps, the released pairs of earlier epochs:
    `ia_ne`, `ib_ne`, `pend_lt`, `spent_lt`).
  - `hostRunN` composes the lemmas into every epoch `e < n`. `Fix.fixture_simN` is the
    simulation of section 3.28 for `n` epochs, with the invariant `InvN` and the stop `QuietN`
    after `23 n` commands.

**Results.** For every `n` with `Adm n`:

* `fixtureN_all n`: `check (systemN n)` returns `true` for every key of `fullKeys` and every tape
  of `n` bundles.
* `fixtureN_link n`: for every key and tape of the support, the host experiment finishes with a
  trace `xs`. For every test, the real side of `byteMachine` returns the value of the test on
  `visibleLog false xs`. The identifiers of all shown batches are distinct; that the key values
  are distinct is not stated.
* `fixtureN_bound n`: let `D` and `w` be as in section 3.28, `E1 = epochSlack w`, and `M` the
  number of pairs of a key and a tape of `n` bundles. Then

  ```
  D * hostScore ≤ D * ideal + n * E1 * M,
  D * ideal ≤ D * hostScore + n * E1 * M + n * E1 * M,
  ```

  with `hostScore (systemN n) n test` and the ideal side of `byteMachine` over `n` epochs. This
  is `online_privacy` at horizon `n`. Section 3.28 has a second composition through
  `four_epochs`; it is not generalized here. `fixtureN_all` also comes from the simulation.
* `epoch_slack_small`: `2 * epochSlack w * 2^123 < fixtureScale w`.

`fixtureN_support_pos n` states that the number of pairs `M` is positive, so the division below
is defined. `Fixture.NStatus` checks that `fixtureN_all 4` proves the statement of `fixture_all`
and that `fixtureN_bound 4` has the type of `fixture_bound`. It also checks the boundary of
`Adm`.

**As probabilities.** As in section 3.28, `H ≤ I + ε_n` and `I ≤ H + 2ε_n` with
`ε_n = n (13/2^128 + 6/2^8704 + 8/2^512)`, so `|H - I| ≤ 2ε_n < n · 2^-123`. At `n = 4` this is
the bound of section 3.28. For the largest admissible cap it is below `2^-64`.

**Scope.** Only the number of epochs changes; the rest of the scope of section 3.28 holds as it
is. That scope is one fixed client, honest immediate delivery, one observer of route `false` and
no storage faults. The statement is about the Lean translation of the controller with the Lean
byte functions.

* **Identifier tokens.** The model represents identifier tokens by natural numbers (the trust
  base of section 3.27), and the fixed environment gives command `i` the distinct tokens `32 i` to
  `32 i + 31`. The program draws random hexadecimal strings instead. The statement covers this
  one token sequence. That the run depends on the tokens only through equality, and that random
  tokens do not collide, is not proved.
* **One pair.** The registry of the model starts empty and holds this one pair.
* **Not a probability of compromise.** The bound compares two experiments on what one network
  observer sees. It is not a probability that a device or a key is compromised.

### 3.30 The Python controller against its translation: the call tree of `Controller.start`

Section 3.27 compares the Python controller with `HostSource.lean` through a translation of its
syntax tree, and the meaning of each translated statement is trusted to be the meaning of the
Python statement. This section checks the statements and the control flow of that step for the
call tree of `Controller.start`: twenty methods and functions and the generator context manager
`Endpoint._step`, of the 81 methods that section 3.27 translates. The leaves are not checked
(see below). Names are relative to `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Py`;
the proofs are in `proofs/Python/`.

**What is compared with what.**

* **A semantics of the Python subset** (`Python.Sem`). Values are `None`, `bool`, `int`, `bytes`,
  `str`, tuples, lists and object references. The constructs are:
  - `not`, which returns a Boolean; the short-circuit operators `and` and `or`, which return an
    operand; conditional expressions, chained comparisons, `is None` and `is not None`, and
    `==`: `True == 1`,
    sequences of one kind compared element by element, a list never equal to a tuple, handles
    and stream positions compared by identity and by fields. `==` and the truth value of another
    object are outside the model (section 3.31, "Types on the paths");
  - `+` on integers, byte strings and tuples, `-` and `*` on integers, `<`, `<=`, `>` and `>=` on
    integers, where a Boolean is 0 or 1, slices of byte strings, tuples and lists with negative and clamped bounds, `x[i]` on a
    tuple or a list for a constant `i ≥ 0` (`itemAt`), and comprehensions and
    generator expressions, evaluated eagerly into a list. Generator expressions represented by
    `.comp` in this dump are consumed by `tuple`. Other generator uses, including those in `any`
    and `executemany`, occur within trusted leaves;
  - assignment with unpacking of tuples and lists of two or more names, `if`, `for`, `return` and
    `raise`;
  - `with`: a generator context manager runs the body at its single `yield`;
  - `try` whose handler re-raises, a catching `try: body` / `except Exception [as x]: handler`
    whose handler need not re-raise (`Stmt.tryExcept`, used by `Controller.revoke`, section
    3.31), and calls with positional arguments.

  A program runs in the monad `M` of the translation, with the same environment of faults,
  coins and tokens and the same world of files and process memory. Exceptions are not typed:
  every exception is the outcome `raised`, so `try: body except E: raise F` is `body`.
  - `except Exception` catches every `raised` outcome of its body. This is a modelling choice:
    CPython's handler lets pass the exceptions that are not instances of `Exception`
    (`KeyboardInterrupt`, `SystemExit`, `GeneratorExit`), which the model does not have. A lost
    process (`died`) passes through without the handler, and so do a normal outcome and a
    `return` of the body. This is the translation's `attempt` (`attempt_eq_catchRaised`). The
    dump refuses a handler of any other class that does not re-raise.
  - The handler runs on the locals from before the `try`, where CPython keeps what the body
    bound before it raised. The dump refuses a `try` whose body may bind a local that is read
    outside the body: a Python name it stores, the target of an augmented assignment, or the
    output of a statement leaf in its dump (`shares.append(x)` writes `shares`); a read is a name
    load or the target of an augmented assignment. It also refuses a `try` that holds a `yield`.
    So the difference does not arise in the dump. The re-raising `try` has the same check for
    the reads of its handler. A `try` leaves the function only if its body and every handler do
    (`host_ast.ends`, for the dump and the translator alike).
  - The name of `except Exception as x` is the placeholder `.obj .other` in the handler, a value
    other than `None`, and is unbound after the handler, as in CPython.
  - `raise X(...)` and `raise X(...) from y` raise without evaluating the exception or its cause.
    CPython evaluates both first. The dump accepts only operands without effect: names,
    constants, operators, comparisons, `and`/`or`, subscripts, tuples, lists, f-strings, and
    calls by name of an exception class (a builtin subclass of `Exception`, or one of the four
    modules whose body is a docstring or `pass`) or of `str`, `repr` and `len`. The same holds for
    a `raise` inside the text of a table entry.
    An evaluation that fails raises in CPython as well.
* **The syntax of the 21 functions as CPython parses it** (`Python.Ast`). It is written by
  `scripts/python_dump.py` from the Python sources and compared with them in step 4 of
  `scripts/check.sh`.
  - A call of one of the 21 functions stays a call: the callee runs as Python, and the value it
    returns flows on.
  - The dump binds the arguments of a call as CPython does for the calls of the tree: the
    receiver of a method, the positional arguments, the keyword arguments and the constant
    defaults. It refuses a call with more positional arguments than parameters, a keyword that
    repeats a positional argument, keyword arguments out of parameter order (CPython evaluates
    arguments in source order, the call in parameter order), and an argument after a default that
    is not a constant. The semantics itself ignores extra values passed to a body.
  - A call is resolved by the name of the method. The tree has no subclass that overrides one of
    its methods. That is read from the source; step 4 stops when anything outside the function
    bodies changes (`host_table.SKELETONS`, section 3.27): a base class, an overriding method, an
    import, a rebinding in a class or module, a field of a dataclass, a constant. A rebinding made
    inside a function body, such as `setattr` on a class, is not looked for.
* **Leaves.** A subtree that matches an entry of `scripts/host_table.py` is a leaf. Its meaning is
  the Lean text of that entry, which is also the meaning the translation gives it. Both sides of
  every theorem use the same leaf, so no theorem here checks a leaf. A leaf is one of these:
  - one SQL statement, one file operation, one attribute of a handle or of the controller;
  - a refusal that the environment may choose, for an entry of kind `c` (`mayRefuse`);
  - a fact of the profile, which becomes a constant (`host_table.FIXED`: the store is managed
    and streaming, a session cap and a start cap are set, and others). The theorems are about
    stores of that profile.
  - an entry whose Lean text ignores part of its Python text, for example
    `width = 4 if ep.stream or self._transition() else 3`, which is `let width := 4` (the store
    is streaming), or `random_bytes(width)`, which is `coin`. Each one is named in the notes of
    the dump, except type tests and tests of `None` fixed to a constant.

  Some entries give the translation's representation of a value rather than the Python value,
  for example a number for `None` or a bool for a truthiness test. For three kinds of syntax the
  dump uses Python itself instead of such an entry: constants assigned to locals, conditional
  values of the status dict, and bare local names. Two representations reach a caller:
  - `RoundFrames(b"", routes)` is represented by its routes, and `tuple(x)` by `x`. So
    `Endpoint.start` returns the list of its routes where CPython returns a `RoundFrames`
    whose `routes` is a tuple, and `ep.start(name).routes` in `Core.start` is that list.
  - A one-element unpacking `x, = leaf` is the assignment `x = leaf`, where the leaf yields
    the element.

  Inside a function, some leaves give a list where Python has a tuple or an iterator (the pair
  of anchor identities, `range`, `zip`); the code that uses them consumes them at once.
* **Encoding** (`Python.Enc`):
  - numbers are `int`, byte strings `bytes`, roles the strings `"alice"` and `"bob"`;
  - pairs are tuples, lists are lists, handles are object references;
  - the dict returned by `Core.status` is the tuple of the five keys the translation keeps, and
    `status()[key]` is the call of `status()` followed by the read of the component of that key
    (`statusKey`): the dict of a handle of Bob, with `None` under `remaining_starts` and
    `remaining_answers`, is never decoded as a whole;
  - the owner of a pair in the site ledger is an `OwnerId` (`Python.Rows`): the translation's
    number 0 is Python's `None` (the default `owner=None` of `witness`, and `NULL` in the column
    after `reserve`), any other number is a text. This holds for the `owner` parameter of
    `witness`, the owner column of a row and `self._owner`.

  A leaf decodes its arguments to Lean values. A value that does not decode, for example a
  negative number where a natural number is expected, and an operation outside the subset (`+` on
  lists, `is` against a value other than `None`, the truth value of an object the model does not
  know) end the run with an unsupported outcome of their own (`bad`), which is not an exception of
  the model. Section 3.31 ("Types on the paths") states that the runs of the controller do not end
  there.
* **Agreement.** `EqOn P p q` says that `p` and `q` give the same outcome, environment and world
  from every environment and every world that satisfies `P`.

**Results.**

* **One theorem per function** (`Python.Leaves`, `Python.Step`, `Python.Start`,
  `Python.Witness`, `Python.CoreStart`, `Python.Authorize`, `Python.ControllerStart`). The
  Python body, run on encoded arguments, gives the encoded result of the translated function.
  The specifications of the callees are hypotheses about the method table.
* **`status()` of Alice: `Core_status_sem`.** For a handle of Alice whose store satisfies
  `StartsWithinCap` (the start counter does not exceed the start cap of the handle), `status()`
  returns the encoded status.
  - Without the condition the two values of `status()` can differ. Python computes
    `rotation_starts - starts` in integers; the translation computes it in natural numbers,
    which cut a negative difference to 0, and `Core.start` refuses when the value is 0.
  - Python checks the condition when it opens a store (`Endpoint.__init__`) and keeps it when
    it spends a start (`UPDATE ... WHERE value<?`). Section 3.31 proves a weaker form in every
    world that the translated controller reaches: for each opened handle that is fresh for its
    store (`CapFits`, `history_capFits`). That is enough for `start`; the other trees need no
    condition (`Core_status_int`).
* **`status()` of Bob: `Core_status_bob`.** For a handle of Bob, `status()` returns the status
  with `None` under `remaining_starts` and `remaining_answers`. The translation has numbers
  there. In the tree, the only call of `status()` on Bob's handle is in `_authorize`, which
  discards the result.
* **`witness_auth_path`.** `site_ledger.witness` as `_authorize` calls it gives the translation's
  `witness`. The call passes `owner=` and `expected=(stamp,)` by keyword; the other keyword
  parameters are at their defaults. The function here begins with Python's own test
  `if path is None: return`, written by hand in place of the leaf of the dump (`witnessPathAst`).
* **The whole tree.** `startProg C n` is the Python program of the 21 functions in which every
  call runs the body of the callee, at most `n` calls deep.
  - `endpoint_start_composed`: from every environment and world, the subtree of
    `Endpoint.start` gives the encoded result of the translation.
  - `core_start_composed`: the same for `Core.start` on every world where its handle satisfies
    `StartsWithinCap`. The role Alice is not assumed: it follows from the success of
    `_side("alice")`, and only reads come before `status()`.
  - `controller_start_composed`: the same for `Controller.start` on every world where the first
    handle of the controller satisfies `StartsWithinCap`. The decorator `_guard` is a frozen leaf.
    The roles Alice and Bob that the two calls of `status()` in `_authorize` need are not assumed
    either: they follow from the success of `_identities`. The condition on the store reaches
    the call of `status()` because `witness`, `status()` and the rest of `_authorize` keep the
    controller memory, the role and start cap of every handle, and the device part of every
    store (`SigKeep`).

**What the theorems rest on.**

1. **The parser and the semantics.** CPython's parser (`ast`), and `Python.Sem` against CPython
   on the constructs listed above.
2. **The leaves.** The meaning of every leaf is the Lean text of its table entry and is not
   checked here. Some meanings are right only under a condition on the store. The leaf for
   `SELECT max_checks-checks, max_answers-answers` in `Core.status` computes only
   `max_answers-answers`, and in natural numbers where SQLite subtracts integers; they agree
   while `answers ≤ max_answers`, and `Core.start` refuses when `remaining_answers` is 0.
3. **Python that the translation leaves out, and the dump with it.** In `Core.status`, two reads
   (`masks` and `released`) are not run, the `checks` column is not computed, and 17 of the 22
   values of the dict are not evaluated. A read that is not run consumes no fault of the environment, where
   CPython's read could fail.
4. **The frozen functions.** `_guard`, `publish`, the transaction wrapper and the other texts
   locked in `host_table.LOCKED`.
5. **Placeholders** for values with no Lean counterpart. The pair of paths of `*_files(...)` is
   the handle of the files (the store path) and the placeholder `.obj .other` (the anchor path);
   a constructor `Core(...)` is `__init__` run on that handle, and `_Store(...)` in
   `Core.__init__` is `Endpoint.__init__` on the handle of the Core. The theorems are proved with the
   placeholder `.obj .other` in these places, and the bodies do not read them, except the
   registry path, which only the test `path is None` reads:
   - the registry path of the controller, which is a value other than `None`;
   - the class of a class method;
   - a default that is not a constant (`secrets.token_bytes`);
   - the database connection `db` of `witness`.

   The controller object `self` is an arbitrary value: its attributes are read from the
   controller memory. A `Core` and its endpoint are one handle. The request ranges over
   `Loose Request`: a `Request` with integer epoch and serial and text fields, or any other
   value. A `Request` whose fields have other Python types is not covered; for it, the type tests
   of `_authorize` are leaves fixed to `false`.
6. **Numbers for texts.** The owner, stamp and pair of the site ledger, the session label, the
   anchor identities and the text fields of the policy and of the request are text or bytes in
   Python and numbers in the translation, with 0 for `None`. A one-to-one map makes `==` and
   truthiness agree. For the owner the map is written out (`OwnerId`): `None` is 0, so
   `witness(..., owner=None)` against a row whose owner is `NULL` is equal on both sides, as in
   Python. An owner `""`, which Python never stores, has no value.
7. **The call depth.** The tree is five calls deep, and every composed theorem holds for every
   larger bound.

**Not covered.**

* The other translated methods: section 3.31.
* `witness` with no registry (`path is None`), which the translation does not model.
* A semantics of `return` after the `yield` of a generator, or of a second `yield`.
* The string `"waiting_for_receipt"`, which the translation maps to the same status word as
  `"waiting_receipt"`; the encoding writes that word as the second (section 3.31).

### 3.31 The Python controller over whole histories

Section 3.30 composes the call tree of `Controller.start`. This section composes the other entry
points, removes the conditions on the world for the worlds that the controller reaches, and joins
all eleven commands into one statement about whole histories. Everything that section 3.30 says about
what is compared with what, the encoding and what the theorems rest on holds here as well, except
that in `prog` the decorator `_guard` and `_publish` run as Python (below) and the trees are six
or seven calls deep. Names
are relative to `Retry.Renewal.Onward.Lifetime.Transition.Stream.Host`; the proofs are in
`proofs/Python/`.

**Coverage.**

* `scripts/python_dump.py` dumps all 81 translated functions into `Python.Ast`, and step 4 of
  `scripts/check.sh` compares the dump with the sources.
* The dump writes some statements as Python where the translator's table has an entry, so that the
  calls in them run as Python: in `Controller.rotate`, `a.offer_rotation(*left)["state"]`,
  `b.take_rotation(ticket, *right)`, `x.activate(taken["document"], a.session)["state"]` and
  `with Core(*left)`, `with Core(*right)` (`DUMP_PY` in `scripts/python_dump.py`; `*left` passes
  the pair of paths of `left = _files(...)`, and a key of the dict that a handoff returns is a leaf
  over its value); in `Controller.release`, `not self._agree(issued, fetched)`; in
  `Core.take_rotation`, `self.status()["state"] not in ("frozen", "closed")`, a leaf over the
  state read from `status()`; in `_local_batch`, `ep._take_chunk(name, purpose="local")`; in
  `Controller._matches`, the two tests that return `False`, operand by operand; in `create` and
  `_new_store`, the call of `provision`; and in `provision`, the tests of `None`, the opening row
  `tuple(opening) + (RECEIPT_ATTEMPTS,)`, whose constant the dump reads from the source, and the
  identity of the anchor file. In `hand_over` and `take_over`, the statements that call
  `_paths`, `_new_store`, `_take_chunk`, `_successor` and `_finish` are Python, and
  `return refused(...)` is the body of the nested function `refused`. Each substitution is named in the
  notes of the function, except type tests and tests of `None` that a table entry fixes to a
  constant.
  `Controller.release` has one leaf of the dump alone: `issued.request` is `requestOf issued`
  (the joined history, below).
  One leaf runs a translated function: the loop over the recovery rows in `Endpoint.__init__` is
  `Endpoint.reload` of `HostSource`, which calls the translation's `fromRaw` and leaves out Python's
  tests of the frame lengths and names. No other leaf does.
* 80 of the 81 functions (all but `Controller.release`) have a theorem of their own
  (`Python.Methods`): the body, run on encoded arguments, gives the encoded result of the
  translation, with the specifications of the callees as hypotheses, some under a condition on the
  store or on the arguments, stated in the theorem.
  Such a theorem says nothing about the callees. Only the composed theorems below are about whole
  call trees; for `Controller.release` that is `controller_release_composed`.
* `prog C n` (`Python.Program`) is the table of the 81 dumped functions, in which every call runs
  the callee as Python, at most `n` calls deep. The composed theorems cover the trees of
  `Controller.__init__` and `provision_pair` (from every environment and world; for
  `provision_pair` a registry other than `None` and `1 ≤ label + sessions`), `Controller.close`,
  `revoke` and `_fail` (from every environment and world), and `start`, `receive`, `finish`,
  `recover_prefix`, `settle` with both its branches and `_select`. Inside these trees every call of
  a translated function runs as Python, `status()[key]` included, except the `fromRaw` of that one
  leaf.
* The decorator `_guard` of `start`, `receive`, `finish`, `recover_prefix` and `offer` runs as
  Python in `prog` (`Python.Guard`). The dump does not cover decorators, so the body of
  `guarded` is written by hand as syntax of `Python.Sem` (`guardAst`): the call of the
  undecorated method, then `self._publish(req.serial)`, then its value. Step 4 of the check
  compares the text of `_guard` with a stored SHA-256, and the methods of `Controller` that
  carry the bare decorator `_guard` with these five (`guard_source`). The hash only detects a
  change of the Python text; that `guardAst` renders it is checked by reading. The binding of
  `wraps`, the other decorators and a rebinding of `_guard` in the module or the class are covered
  by `host_table.SKELETONS` (section 3.27). The Lean list of wrapped methods in
  `progTree` is kept in step with the checked list by hand. So the dumped `_publish`, with `_marks`, `_floor`, `_stage`, `_commit`
  and `witness`, runs as Python after these commands. `_publish` agrees with the translation on
  the worlds where the policy row agrees with the controller memory and the serial
  (`PolicyAgrees`); `_authorize` leaves the row so, and the rest of each body keeps it, so the
  composed theorems need no further condition. Section 3.30 keeps the frozen leaf
  `Controller.guard` in `startProg`.
* `controller_revoke_composed`: `Controller.revoke` run as Python gives the encoded result of the
  translation from every environment and world.
  - Its two blocks `try: ... except Exception as exc: local_error = exc` (and `site_error`) are
    the catching `try`; the translation writes each as `attempt` and keeps a Bool where Python
    keeps the exception or `None`. The tests `local_error is not None` and
    `site_error is not None` are dumped as Python, not as their table entries.
  - `if self._registry is not None` is the table leaf `true` (the controller's registry is the
    placeholder `.obj .other`, a configured path); the call of `witness(..., revoke=True)` runs as
    Python with that placeholder.
  - `updated.rowcount` is the row count of the update (the representation `_x.rowcount` of the
    table), `local_error = site_error = None` is two assignments, and `status = ...`, which the
    translation drops, is computed and only read by a `raise` operand, which is not evaluated.
  - `controller_fail_composed`: `Controller._fail` calls it and raises, from every world.
* `controller_settle_composed` covers both branches of `settle`: with `retire_pair=True` and an
  outstanding name below 12 Python calls `revoke`, run as Python, and returns the string
  `'retired'`. The dump writes that string as Python; the table entry `'"retired"'`, which
  writes the translation's `true`, is not applied. `settleVal true` is `'retired'`.
* The other three commands (`Python.CommandTrees`), from every environment and every world unless
  said otherwise:
  - `controller_offer_composed` (calls at least seven deep): `Controller.offer` with its decorator
    run as Python, and so do `offer_rotation` and `hand_over`.
    `_publish` agrees because the policy row agrees with the serial after the body: `_authorize`
    leaves it so and `offer_rotation`, the store that `hand_over` provisions included, keeps the
    row, the pair and the epoch (`okInto_offerBody`, `Python.CommandKeep`);
  - `controller_release_composed` (six deep): `_matches` runs as Python; `_publish(req.serial,
    names)` runs as Python with the names (`prog_publish_names`, whose `witness` is
    `witness_commit_names`), and the policy row agrees because `_select`, `issue_local`,
    `fetch_local` and the tests keep it, and `_fail` never returns (`okInto_releaseBody`);
  - `controller_rotate_composed` (six deep): `Controller.rotate`, with `hand_over`, `take_over`,
    `provision` and the activation of the new store run as Python. `open_with_receipt` agrees
    from every world (`Endpoint_openWithReceipt_sem`), also on an opening row with no check left.

**The worlds that the controller reaches** (`Python.ReachBound`, `Python.Reachable`).

* `history_world_bounded`: in the world after any list of commands of the translated controller
  (`Process.history` from `provisioned`, for any provisioning parameters and environments), every
  store has its start counter within its start cap and its answer counter within its answer cap,
  and every opening row has at least one receipt attempt left. The proof goes through the
  specification. The initial state satisfies the bounds, each of the 25 steps keeps them, and the
  files represent the state of a history (`every_history`).
  - `history_capFits`: in those worlds, every handle that is fresh for its store has a start
    counter within the handle's cap.
  - `history_answers_bounded` gives `answers ≤ max_answers`, the condition under which the leaf
    `max_answers-answers` subtracts as SQLite does.
* `history_sized` (`proofs/HostWidth.lean`, `proofs/HostSizes.lean`): the widths of the key material in
  the same worlds (`Sized`). In every store in place and in every successor under a staging name the
  round key has 1104 bytes, the data key 1040, every chunk 1040, every mask 16; a recovery row of
  Alice is two frames of 1108 bytes and one of Bob is an answer of 20 bytes, all beginning with the
  name of the row; an opened handle has keys of the same widths, and its pending sends are 1040, 16,
  16 and 16 bytes. If the byte functions have the widths of `Shapes`, which `profile6` has, the key of
  an opening row has 736 bytes and its masks 64, and a recorded document has 1044 bytes for the
  issuer and 64 for the taker.
  - The proof does not go through the specification: every function of the translation leaves such a
    world in every outcome when it starts in one (`Sizes.*`), so the widths hold inside a command too.
  - There is no condition on the environment. A sample of the model can have any length; the code
    refuses a wrong one. `pair_sample` and `start_sample`: `provision_pair` returns, and
    `Endpoint.start` returns frames, only when the first sample has the 2272 or 2192 bytes asked for.
  - `takeChunk_run`, `whole_run`, `named_chunks`, `two_routes` (`Python.Sizes`): the blocks that
    `take_over`, `hand_over` and `_local_batch` read have 1040 bytes, the three named blocks and the
    two routes are there after the tests of the code, and no default of `getD` is read.
  - `source_history_sized`, `online_sized`: the same at the end of every history of the source
    program (`Python.SourceRun`).
* Python's `status()` from every world (`Core_status_int`): in the model it returns the status
  with `remaining_starts` the integer `rotation_starts - starts`, which can be negative, and with
  the remaining answers given by the leaf in natural numbers (CPython's integers agree with it
  while `answers ≤ max_answers`, as in every reached world). Its components
  `state` and `outstanding` are the translation's on every world (`StatusAt`). The trees of
  `receive`, `finish`, `recover_prefix`, `settle` (both branches; `revoke` reads no status) and
  `_select` read only those two components, and `_authorize` discards the dicts it reads. So these trees agree with the
  translation from every environment and every world (`controller_*_any`). `start` reads the
  remaining starts. It agrees on every world in which every handle satisfies `CapFits`: the body
  of `Endpoint._step` runs only on a handle that is fresh for its store.
* `controller_start_reachable` (for `startProg` of section 3.30 and for `prog`),
  `controller_receive_reachable`, `controller_finish_reachable`,
  `controller_recoverPrefix_reachable`, `controller_settle_reachable` and
  `controller_select_reachable`: each tree agrees with the translation in the world after any
  list of commands of the translated controller, from every environment, with no condition on the
  world. The condition of `settle` on its arguments remains: the position is a Python value that
  decodes to the position of the translation. `controller_revoke_composed` holds from every
  world, so `revoke` needs no reachable form.

**Whole histories** (`Python.PyHistory`).

* `Process.pyHistory` runs the Python model over a list of commands as `Process.history` runs
  the translation. Each command other than closing calls its entry in `prog` on encoded
  arguments (`Process.pyNext`). An exception raised by a command of a running controller leaves it running and shows nothing; one
  raised by the constructor, or a lost process, ends the process, and closing ends it without a
  call. `revoke` returns `None`, which
  the translation does not show, so the process keeps no value for it. The constructor gets the values
  `root` and `registry`. The controller object is any value `v`, and calls may be `n+7` deep for
  any `n`. The process keeps the Python value of each call.
* The commands covered (`Command.Covered`) are construction, closing, `start`, `receive`,
  `finish`, `recover_prefix`, `revoke`, and `settle` with any `retire_pair` (a `Loose Bool`:
  Python's `True`, `False`, or the placeholder of any other value) when the position
  has a Python value (`posVal`). A position has one if it is not a `StreamPosition`, or if it is
  one whose session is a natural number and whose generation and name are integers at least 0.
  `release`, `offer` and `rotate` are not covered here (the joined history below covers all
  eleven); for a list that contains one, `Process.pyHistory` gives nothing.
* `pyHistory_eq`: from the process that the translated provisioning leaves, the Python process
  over any list of covered commands ends in the same process (the same files and memory). It
  returns the Python values of what the translated controller shows (`Shown.py`: the encodings
  of section 3.30, and for `settle` the string `'retired'` after a retirement and the value `None`
  of an application settlement).
* `pyProvisioned_eq`: `provision_pair` run on the Python model ends in the same process as the
  translated provisioning, for a registry other than `None` and `1 ≤ label + sessions` (the last
  label `label + sessions - 1` is not negative, so both compute it alike).
* **`python_every_history`.** Assume a registry other than `None` and `1 ≤ label + sessions`.
  Then,
  for any samples, tokens, faults, caller behaviour and restarts in the environments, and any
  list of covered commands, `provision_pair` and then the controller, both run on the Python
  model, return the Python values of the shown part of one history of the specification from a
  common fresh seed, and the files at the end represent the state that history reaches. This is
  `every_history` of section 3.27 carried from the translation to the Python model.
  - `n` is any number (calls at most `n+7` deep). The controller object `v` and `root` are any
    values and are not read: the controller's attributes are the controller memory of the
    world, and the files are the handles of the translation. `registry` is read only by
    provisioning, as `registry is not None`; the controller's own registry is the placeholder
    `.obj .other`, a configured path.
  - Python's texts and byte strings (client, purpose, pair, label, session) are the
    translation's natural numbers, and Python's type checks on them are refusals that the
    environment may choose.
* It rests on everything listed in section 3.30 (the parser and `Python.Sem` against CPython,
  the leaves, the reads that the translation leaves out, the frozen functions other than
  `_guard` and `_publish`, the placeholders, numbers for texts), on the hand-written
  syntax `guardAst` of `_guard` and the test `if path is None` of `witnessPathAst` (step 4 compares
  the Python text of both with stored forms, see "Source bindings" below), and on everything `every_history` rests on (section 3.27).

**The joined history of all eleven commands** (`Python.Joined`). Names here are relative to
`Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Py.Joined`.

* **One step.** `next C n v root registry m e c` runs the command `c` in the process `m`. Nine
  commands (`start`, `receive`, `finish`, `recover_prefix`, `settle`, `revoke`, `release`, `offer`,
  `rotate`) are, while the controller runs, one call of their entry in `prog` on encoded
  arguments, calls at most `n+7` deep (`Process.pyCall`): a value is kept (except that of
  `revoke`), the outcome `raised` leaves the controller running and shows nothing, a lost process
  ends it. A process that is not running is left as it is. The entries of `start`, `receive`,
  `finish`, `recover_prefix` and `offer` are the hand-written wrapper `guardAst`, which calls the
  dumped body. `construct` is one call of `Controller.open` on a process whose handles are cleared:
  its value is not kept, and `raised` ends the process, as a lost process does. `close` calls
  nothing: it clears the handles and ends the process, and the dumped `Controller.close` has its
  own theorem (`Program.prog_close`).
  - `release r xs`, `offer r` and `rotate r t` call `Controller.release`, `Controller.offer` and
    `Controller.rotate` of `prog` (`Python.CommandTrees`);
  - `settle r p b` is `Process.pyNext` on `settle r (normal p) b`. A position with no Python value
    (`posVal p = none`: a `StreamPosition` whose fields have other types or are negative) is
    represented by `.other`, the placeholder `.obj .other` of a value that is not a
    `StreamPosition`. `settle_normal`: the translation's `Controller.settle` is the same
    computation on `normal p` as on `p`, since no such position equals an outstanding spot. That
    CPython's `settle` raises on such a position as on `.other` (by its type tests or its
    comparison with the outstanding position) is read from the source, not proved;
  - every other command is `Process.pyNext` of the previous section.

  The step returns the Python value of what is shown (`showVal`): `Shown.py`, except that a batch
  is its encoding `enc b`. A value that does not decode, an operation outside the subset, an unbound local, an unknown
  name and a call deeper than the bound are not `raised`: they are the unsupported outcome ("Types
  on the paths", below), which in the history functions would look like a lost process. `readValue`, which `history` uses, gives `none` both for a command that shows nothing
  and for a value that does not read back; by `next_eq` the second does not happen in these
  processes.
* **`next_eq`.** In the process after any list `pre` of commands of the translated controller
  from the translated provisioning (`provisioned`, any parameters and environment), one step of
  `next` on any of the eleven commands with any environment takes the step of `Process.next` and
  returns `showVal` of what it shows. There is no condition on the command, its arguments or the
  world; `n`, `v`, `root` and `registry` are any. For `start`, `receive`, `finish`,
  `recover_prefix` and `settle` the theorem uses the reachable theorems above; the others hold
  from every world.
* **`history_eq`.** For any boot record `b`, list `pre` and list `cs` of commands with their
  environments, the joined history (`history`: the steps of `next`, each Python value read back by
  `readValue`) from the process after `pre` is `Execution.trace` of the translated controller over
  `cs`: the same process at the end and the same shown value, or none, for each command.
* **`live_eq`.** For any participant `p` (`Peer`) and words `ws`, the interactive run `live`, in
  which `p` chooses each command from the values that this interpreter has returned, is `trace`
  over `p.script`, the commands that `p` chooses against the translated controller.
* **`all_histories`.** Assume a registry other than `None` and `1 ≤ label + sessions`. For any
  boot record and any list of commands of all eleven kinds with their environments,
  `provision_pair` run as Python (`booted`, calls at most `n+7` deep) and then `history` give a
  process `z` and values `ys`, and there are states `st0` and `st` with
  `Initial label limit starts sessions st0`, `History C st0 (ys.filterMap id) st` and
  `Represents z st`. This is `python_every_history` without `Command.Covered`, with the shown
  values read back from the Python values.
* **`experiment_eq`.** Under the same two conditions, for the profile `profile6`, any participant
  `p`, boot record `b` and words `ws`: the online run (`online`: Python provisioning, then `live`)
  gives `(z, xs)`, `Execution.experiment b p ws` gives `(t, xs)` with the same `xs`,
  `Represents z t` and `SafeSize t` hold, and the identifiers of the issued batches are distinct.
* **`pointwise` and `bound`**, for the fixed client of `n` epochs of section 3.29
  (`Fixture.systemN n`), a registry other than `None` and `Adm n`:
  - `pointwise`: for every key `k ∈ fullKeys` and tape `cs ∈ tapes 6 0 n`, with the seed
    `pack k`, the statement of `experiment_eq` holds, and for every test the real side of
    `byteMachine` on `k` and `cs` is the test of the visible log of `xs`;
  - `bound`: the two inequalities of `fixtureN_bound` hold with `score` in place of the host
    score. `score` counts, over every 2272-byte seed and every tape of `n` bundles, the runs of
    the joined history whose network log passes the test; `score_eq` shows that it is the host
    score. Calls may be `depth+7` deep for any `depth`.
* In `release`, `issued.request` is represented by `requestOf issued` (`Python.Records`): the batch
  with no identifiers and no keys. Its Python value is `((session, generation, names), (), ())`,
  the value of a `LocalBatch` with empty tuples, where CPython passes the
  `LocalRequest(session, generation, names)`. The dumped `fetch_local` decodes its argument as a
  `Batch`, and its type tests of the request are table leaves fixed to `false`. The translation
  passes the batch itself; `Core.fetchLocal` reads only the label, the generation and the names
  (`fetchLocal_fields`, `fetchLocal_request`). The leaf is the entry `issued.request` of
  `DUMP_LEAVES` in `scripts/python_dump.py`, applied in `Controller.release` only and named there
  as a representation; `regressions` checks that it is accepted there and that
  `fetched.request`, `issued.identifiers`, and the same text in `Controller.agree` are refused.
  Since the type tests are fixed, the model does not tell `fetch_local(issued)` from
  `fetch_local(issued.request)`; step 4 does, since after that change the dump differs from
  `Python.Ast`.
* These theorems rest on everything that `python_every_history` rests on and on the trusted
  leaves listed next.

**Source bindings.** Step 4 regenerates [SourceBindings](proofs/Python/SourceBindings.lean)
with [source_bindings.py](scripts/source_bindings.py). It reads the parameter lists of
the 81 Python definitions, specializes five recognized decorators for positional calls
and checks the initial guard of `witness`. It takes the order of entries from `Program`
and checks exact coverage. The source-to-Lean name map, parser, recognizers, default
argument conventions and representation of values remain trusted. The result starts
after argument normalization. It does not implement arbitrary Python argument binding.

* `Py.SourceBindings.program_eq` proves equality of the generated and original method and
  generator tables at every call depth. Unrecognized names raise in both tables.
* [SourceRun](proofs/Python/SourceRun.lean) uses the generated table for provisioning
  and for calls from the eleven commands. Closing is still a process operation.
  `all_histories` and `experiment_eq` inherit the registry and label conditions above.
  `pointwise` and `bound` keep the same fixed client, honest delivery, horizon and
  observations as their `Joined` counterparts. This adds no probability claim for
  arbitrary command histories.
* [check_bindings.py](scripts/check_bindings.py) compares runtime and parsed signatures
  and exercises decorator order, context exit and an absent witness path in Python.
  These tests do not prove that CPython implements `Python.Sem`.

**Types on the paths** (`Python.Supported`). The semantics, the programs and every theorem about
them take a parameter `[Stop]`, of which nothing is assumed: the environment in which a run ends
(`bad`) when it meets something that the model does not have. That is an operation on values
outside the subset, a value that a leaf does not decode, an unbound local, another number of
arguments, an unknown function name, a call deeper than the bound, the truth value or `==` of an
object the model does not know, or a part that the dump calls never run. `raise` is kept for the
places where CPython raises.

* `Supported m e w`: from `(e,w)` the run has one result for all values of the parameter.
  `Stopped m e w`: it ends with `bad`. `not_stopped`: the first excludes the second, and
  `bad_not_supported` shows that the first is not always true.
* `history_supported`: after provisioning and any list of commands with any environments, all run as
  Python, the run of the entry of any next command, with any arguments of the command (a value of another
  type, `None` included, is the placeholder `.obj .other`) and any environment, is supported and not
  stopped, for a registry other than `None` and `1 ≤ label + sessions`.
  `online_supported` says it for every call of an online run, and `command_supported`,
  `construct_supported` and `provision_supported` for single calls from every world in which the
  numbers of the stores are within their caps (only `start` uses it; every reached world satisfies it).
* The theorems of the joined history, of `SourceRun` and of the bound hold for every value of the
  parameter. For whole histories that alone does not exclude an unsupported place, because the
  history functions drop the environment; the statements above are about the single runs for that
  reason.
* Where a `None` does occur, the model has its CPython meaning: `None["state"]` in `rotate`,
  `record["new_store"]` in `_finish` and `fetched.identifiers` in `_agree` raise (`someM`). In
  `Controller.__init__` Python would store a `None` from `witness` without an exception; that it does
  not occur there is proved (`witness_isSome`).
* Booleans are the numbers 0 and 1 in `+`, `-`, `*`, in comparisons and in slice bounds, as in
  CPython. No theorem depends on it.

Not covered. "Not stopped" is about the end of a run. Nothing goes on after `bad` in a sequence, in
the two forms of `try` and in the wrappers of a `with` block (`bind_died` and the lemmas after it);
that no single leaf swallows it is read from the dump, not proved. That the hand-written meaning of a
leaf is right on the values it decodes is not proved either, and `is None` of an unknown object other than a caller's argument is taken as false. A few leaves
fix an answer where CPython would raise: `routes[i][j]` in the receiver and `row[0][:block]` in
`take_over` read a default for a missing element (`getD`); after the earlier tests of the same body no
default is read (`two_routes`, `named_chunks` in `Python.Sizes`). A session label of eight bytes is a number in the model; a comparison
of a number with bytes, also in the same place of two tuples or two lists at any depth, is outside the
model (`Val.numBytes`), so none occurs.

**Trusted leaves.** Every part of the eleven commands and of `provision_pair` in `prog` whose
meaning is not the Python text run by `Python.Sem`. Each item ends in a label: the Lean theorem
that is its bridge, or "open: read, not proved". A comparison of a text or of a hash in step 4
detects a change of the Python source; it is not a proof of what the source means.

1. **No translated function is a trusted entry.** All 81 are dumped, and `prog` runs each
   through its dumped body (`witness` with its first test replaced, item 5). Two things in `hand_over` and `take_over` stay outside:
   - `self._again(...)` in the branch `if again:` of `hand_over` calls a method that is not
     translated, so the call raises in `prog`. `Endpoint_handOver_sem` is stated for
     `again=False`, which `Core.offer_rotation`, the only caller among the translated
     functions, passes. For `again=True`:
     open: read, not proved.
   - The placeholders `.obj .other` for the texts of the names of the spent keys and for
     `hashlib.sha256(ticket).digest()`, which the dumped bodies of `_successor` and `_remember` do not
     read. Python's `_remember` writes both into the row of `transition`; the model's record leaves
     these columns out. The theorems of these two hold for any value there: `Endpoint_successor_sem`,
     `Endpoint_remember_sem`.
2. **The leaves of the dump**, whose meanings are the Lean texts of the entries of
   `scripts/host_table.py` and `scripts/host_lifecycle.py`, and of `DUMP_LEAVES`, `OVER_CALL`
   and `OPAQUE` in `scripts/python_dump.py`. Both sides of every theorem use the same leaf, so the
   theorems do not check them. One of them runs a translated
   function (`Endpoint.reload`, which calls `fromRaw`: Coverage, above). Step 4 compares the
   dump with `Python.Ast`, so a change of the Python text of a leaf is detected, and
   `regressions` checks for the leaves of the dump alone what they accept and refuse. By kind:
   - SQL statements on a device store, the policy and the site ledger (`Sql.*`, `Policy.*`,
     `Site.*`), and the context managers of their transactions (`transaction`, `connection`).
     Open: read, not proved.
   - File operations: the anchor and the staged files (`readMark`, `publishMark`, `moveStaged`,
     `peek`, `look` for the existence of files). Open: read, not proved.
   - Attributes of the controller, a Core and its endpoint (`self? Control.*`, `attr`, `setAttr`,
     `closeHandle`), where a Core and its endpoint are one handle, and the recovery
     loop `Endpoint.reload`. Open: read, not proved.
   - The `with` protocol of `Core` (`coreBlock`, `Python.Records`, in `rotate` and
     `provision_pair`): `__enter__` returns the handle, `__exit__` closes it, never raises and never
     suppresses an exception. `withCore_eq` links it to the translation's `withCore`.
     Step 4 recognizes the four method bodies. `Py.SourceContext.block_eq` proves the
     modelled entry, exit and close sequence equals `coreBlock` on success, exception
     and process death. The bodies in that module
     and its rule of the `with` statement (`runBlock`) are written by hand; step 4 compares the
     Python bodies with texts stored in `source_bindings.py`, not with the Lean ones. `runBlock`
     drops the value of `__exit__`, which CPython reads to suppress an exception; here it is `None`
     (`leave_eq`). Treating the endpoint as the same handle, and clearing the pending data and
     closing the database as `closeHandle`, which never fails: open: read, not proved.
   - Refusals that the environment may choose (`mayRefuse`, entries of kind `c`), and random
     values (`token`, `coin`). Open: read, not proved.
   - The operands of the test in `take_over` that the decrypted block is a ticket of this session
     and version. The test itself runs as Python, operand by operand, and `Endpoint_takeOver_sem`
     proves it equal to `ticketTest` (section 3.27). Each operand but the first (a slice and a comparison of the semantics) reads a leaf: a byte (`byteAt`,
     which raises outside the text), the codes 6 and 1 or 2 of `ROLLOVER_CODES` and `ROLE_CODES`, the
     eight bytes of a label (`long`), "no byte other than zero", "strictly ascending" for
     `names != sorted(set(names))`, and "Alice sends under every name" for `_sends`.
     Open: read, not proved.
   - The facts of the profile (`host_table.FIXED`), constants such as `true` for "the store is a
     stream store", and the type tests of a value whose type is fixed here (`type(batch.request)
     is not LocalRequest` is `false` in `_matches`), and what `_new_store` passes on of the store it
     rotates: `_batch_only` is `true`, `status` is `false`, the direction is `"alice-to-bob"`.
     `profile_sources` checks the arguments of the calls that create the stores, by name.
     The leaves that write the rows of `config` and `options` in `provision` leave out the name of
     the profile, the direction, `strict`, `status`, the flag `anchor` and `CONTROL_VERSION`: no
     theorem says what Python stores for them. Open: read, not proved.
   - The decision trees of `stream_rules` (`rule Dispatch.*`): `scripts/rule_ast.py` writes them
     from the parsed Python expressions and compares them in step 4. Open: read, not proved (the
     translation of the six expressions).
   - Byte operations (`slice`, `number`, `word`, `xorBytes`), the cryptographic functions of the
     profile (`C.receipt`, the round hash in `Endpoint.roundTag` and `Endpoint.verify`),
     `heldSecret` and `nextLabel`. In `take_over`, `C.ticket` and `xorBytes` are total, where Python
     raises on two lengths that differ. Open: read, not proved.
   - `issued.request` as `requestOf issued` for `fetch_local`: `fetchLocal_request`.
   - The count of receipt checks that `open_with_receipt` writes back (`UPDATE opening SET
     attempts_left=?`): the leaf takes Python's integer and stores it as a natural number. SQLite
     stores the integer, which is -1 on a row with no check left; the model stores 0. Both are at
     most 0, and the row is deleted before the transaction ends. Open: read, not proved.
   - `status()[key]` as a component of the tuple of the kept keys (`statusKey`):
     `Core_status_sem`, `Core_status_bob`, `Core_status_int` for the tuple; that the other keys of
     the dict are not read: open: read, not proved.
   - The other representations: a dict as the tuple of the keys the translation keeps (`Answer`,
     `Handover`), the value of `activate` as its state (`Word`), `None` or a `LocalBatch` as
     `Option Batch` (`type(batch) is not LocalBatch` is `batch.isNone`), `OwnerId`, the handle of
     the files for a pair of paths (`Ref.mk role depth`, the anchor path being `.obj .other`), the
     profile `PILOT_6` as `.obj .other`, and the staging name `staged(path)` as the pair of the
     text `"staged"` and the handle (`Enc Slot`, `Python.Records`). Open: read, not proved.
3. **The frozen functions**: the 38 functions and classes of `host_table.LOCKED` (among them
   `Profile`, whose properties are the widths, `transaction`,
   `_files`, `_row`, `_record`, `_whole`, `_held_secret`, `_ticket`, `_result`, `_read_mark`,
   `_publish_mark`, `move_once`, `peek`, `xor_bytes`, `ToeplitzHash` and the cuts of the receipt),
   which the leaves use through hand-written Lean definitions. Step 4 compares the text of each
   with a stored hash and so detects a change. `_guard` is one of them; in `prog` its body is
   `guardAst` (item 4), and the dumped `_publish` runs as Python. Open: read, not proved.
4. **`guardAst`**, the body of `_guard`, written by hand. Step 4 compares the text of `_guard` with a
   stored SHA-256 and the methods that carry it with a list (`guard_source`), and so detects a
   change of either. `SourceBindings.dispatch_eq` proves that the wrapper which
   `source_bindings.py` writes for each of the five methods, with the parameters read from the
   source, is the one in `prog`. The script holds that wrapper as a template written by hand beside
   the stored text of `_guard`. That either renders `_guard`: open: read, not proved.
5. **`witnessPathAst`**, the dumped `witness` with Python's own test `if path is None: return` in
   place of the table leaf `false`, written by hand. For a path other than `None` it is the
   dumped body: `witness_path_ne`. Step 4 recognizes the Python test and the generated
   branch agrees with the table by `SourceBindings.bind_witness`. That the
   branch renders the test, Python identity and the representation of a path: open: read, not proved.

**Where Python and the translation differ.** For each difference: whether a call of the
controller can reach it, whether its caller can see it, and what closes it.

* **Integers against natural numbers.**
  - `status()` computes `rotation_starts - starts` and the SQL leaf of the answers computes
    `max_answers - answers`, in integers; the translation computes both in natural numbers.
    In the worlds that the controller reaches the answers difference does not arise
    (`history_answers_bounded`), and the starts difference does not arise for an opened handle
    that is fresh for its store (`history_capFits`), the only kind on which `start` reads it.
    The other trees read neither value (`Core_status_int`).
  - `Endpoint.open_with_receipt` computes `left -= 1` in integers, so on a row with no check
    left it is -1 where the translation has 0. The dump keeps the integer, and the leaf that
    writes it back stores a natural number ("Trusted leaves", item 2). Both sides then delete the
    row and give the store up, so the body agrees with the translation from every world
    (`Endpoint_openWithReceipt_sem`). In the reached worlds a row has at least one check left.
  - `reserve` computes `last = label + count - 1` in integers. Python refuses a label of eight
    zero bytes and a count below 1 before it subtracts; in the dump those checks are refusals the
    environment may choose. The theorems of `reserve` and `provision_pair` assume
    `1 ≤ label + count` (`1 ≤ label + sessions`), a condition on the arguments that every
    argument Python accepts satisfies.
* **`Core.offer_rotation` with `again=True`.** Python raises, because the profile sets a session
  cap; the translation has no such argument and hands the session over. No call passes `again`:
  the dump binds the default `False`, and the theorem of `Core.offer_rotation` is for
  `again=False`, so a call with `True` would break its proof.
* **`None` where the translation returns a value.** `Controller._select` returns `None`; the
  translation returns the checked names, and its `Controller.release` reads them where Python
  reads its own argument. `controller_select_composed` states the Python value. On the
  application path `Controller.settle` returns `None` where the translation returns `false`, and
  on the retirement path the string `'retired'` where it returns `true`;
  `controller_settle_composed` states the Python value (`settleVal`).
* **The keys of a refusal of `take_over`.** Python returns `reason` and `final` as well; the
  translation keeps the state and an empty document (`Answer`), so a change of `reason` or `final`
  is not detected. `Core.take_rotation` and the controller do not read them; `pilot/link.py`,
  which is outside these theorems, does.
* **The names of `release`.** Python accepts only a tuple of names. `.val xs` stands for a tuple and
  is written as the list `enc xs`; the type test is inside the leaf `blockNames`, so the model does
  not tell a list from a tuple. A Python list given as argument is represented by `.other`.
* **Exceptions that `revoke` records.** Python keeps the exception (or `None`) in `local_error`
  and `site_error`; the translation keeps a Bool. In the model the exception is the placeholder
  `.obj .other`, and only `is not None` and the cause of a `raise` read it. Its `except
  Exception` catches every exception of the model; a CPython exception that is not an
  `Exception` would pass there, and the model has none. The dump refuses a `raise` of such a
  class; one that CPython itself raises, such as
  `KeyboardInterrupt`, is outside the model.
* **The owner of a site row.** `provision_pair` passes `owner=None` to `witness`, and the reserved
  row has a `NULL` owner. The encoding `OwnerId` writes the number 0 as `None`, so the dumped
  `witness` compares `None` with `None`, as Python does.
* **The order of `_floor` in `_publish`.** Python calls `self._floor()` only after the row of the
  binding agrees with the controller's pair, depth and serial; the translation calls it first.
  When the row does not agree both raise, but the translation reads three more times, each of
  which may meet a fault, so a lost process there is `died` in the translation where Python
  raised. `Controller_publish_sem` holds where the row agrees (`PolicyAgrees`), which
  `__init__` establishes, and which `_authorize` establishes and the bodies of `settle` and of
  the four decorated commands keep (`okInto_startBody` and the others).
* **Two status words.** The translation maps `"waiting_receipt"`, a state of `status()`, and
  `"waiting_for_receipt"`, a state that `open_with_receipt` returns, to one word, which the
  encoding writes as `"waiting_receipt"`. Step 4 of the check (`receipt_words` in
  `scripts/python_dump.py`) checks two syntactic facts. No comparison in the four sources has
  either string, or a literal tuple, list or set that contains one, as an operand. The
  controller reads the value of `activate` only as `[...]["state"] != "opened"`. A branch
  through a name, a substring test, `match` or another call path would not be detected.
* **Facts of the profile.** The dump and the translation treat every store as streaming, managed
  and strict, with both caps set (`host_table.FIXED`). The leaf of `Endpoint.finish` leaves out
  the test `seen["profile"] != self.profile.name`. Step 4 (`profile_sources`) checks three
  calls by name:
  - `provision_pair` is the only caller of `create`, with `stream=True`, `managed=True` and both
    caps passed through;
  - `create` is the only caller of `provision` in `core.py`, with `PILOT_6` and strict counting,
    and `controller.py` does not call `provision`;
  - in `Endpoint`, `_new_store` is the only caller of `provision`, and it copies the profile,
    strict counting, streaming, management and both caps of the store it rotates.
  Under the arguments of the theorems the caps are integers. So the stores that these calls
  write have streaming, management, strict counting, both caps and the profile of the store they
  came from, and the dropped test cannot fire on them. Not checked: `mark` and `anchor` not
  `None`, calls through attributes, other modules, the module-level functions of
  `oem_pilot.py`, and stores written by anything else.
* **Bob's `status()`.** Python returns `None` under `remaining_starts` and `remaining_answers`
  for a handle of Bob; the translation returns numbers. The dump reads one key of the status at
  a time (`statusKey`), and the sources read those two keys only in `Core.start` and in the
  refill planner, both after `_side("alice")`. Bob's whole dictionary reaches only
  `Controller.status()`, which is not translated.
* **A registry.** The translation of `provision_pair` always reserves and witnesses a site row;
  Python does so only when `registry` is not `None`. `provisionPair_composed` and
  `python_every_history` assume a registry, the registered profile of section 3.27.

**Not covered.**

* In `python_every_history`, the commands `release`, `offer` and `rotate`; the joined history
  covers all eleven commands, and what in them is trusted is listed under "Trusted leaves".
* Exception types: `except Exception` catches every exception of the model, and a handler of a
  other class that does not re-raise is refused by the dump, and a bare `except:` is refused as
  well.
* A `StreamPosition` given to `settle` whose fields have other types or are negative, except
  through its representation by `.other` in the joined history.
* `provision_pair` with `registry=None`.
* That CPython runs the parsed bodies as `Python.Sem` does, and the meaning of the leaves
  (section 3.30 and "Trusted leaves" above).

### 3.32 The captured bytecode over whole histories

Sections 3.30 and 3.31 run the parsed Python text in a Lean semantics, with leaves written by hand.
This section runs the code objects of CPython 3.13.14 instead. The names are in `BCRun` and
`BCRun.Final`; the machine is in `proofs/PyBC/`, everything else in `proofs/BCRun/`.

**What runs.**

* `scripts/bytecode_dump.py` imports the four modules in CPython 3.13.14 and writes the code objects
  of the 81 functions, with the 28 code objects nested in them, and that of `guarded`, the function
  which the decorator `_guard` puts around five of them, as Lean data (`proofs/PyBC/Gen/`). It also
  writes the values of the constants that they read; `BCRun.Constants` proves that the tables of the
  machine hold these values and no others. Step 15 of `scripts/check.sh` writes all this again and
  fails if anything differs. With another version of the interpreter the script refuses, and the
  check ends with code 2, incomplete.
* `PyBC.Machine` executes the instructions: the value stack, the exception table, local variables,
  closure cells, calls, generators. `BCRun.call C d` is the program made of all captured functions,
  with calls nested at most `d` deep. `BCRun.callF` is the same with a limit of instructions for
  each frame; it is computable, and it is the machine that is compared with CPython.
* What the instructions call outside the 81 functions is a primitive (`PyBC.Ops`, instance
  `BCRun.prims`): attributes, operators, containers, the statements of SQLite, files, hashes, and
  the functions of the project that are not translated: 36 functions of the package, among them some
  reads of tables, the writing and moving of files, the receipt functions and `stream_rules.py`, are
  Lean text here and not bytecode. `docs/BYTECODE_ACCOUNT.md` lists every primitive with its
  definition, with what is trusted about it, and with the number of times that the comparison below
  has used it.
* `boot`, `step`, `history` and `online` (`BCRun.Run`, `BCRun.History`) make one Python call from a
  command, run it, and read the result. The command `close` is the exception: it ends the process
  and runs no code. They call no function of the controller's translation and mention no parsed text
  and no expected result (`BCRun.Pure` checks this). They share with the runtime of the translation
  the type of the disk (`World`), the way a failure decision is taken (`Env.fault`), what a rollback
  restores (`Part.restore`), the empty store and some functions on bytes and tables. On these the
  two sides agree by definition, and an error there would not show in any theorem.
* A failure of a disk operation is a decision of the surroundings: the operation raises before or
  after its effect, or the process is lost before or after it. A lost process leaves the files.
* A run that meets an operation without a definition is `wrong` from there on, for all later
  commands. Running out of instructions or of depth is `wrong` as well. A few primitives differ from
  Python or SQLite in cases that the account names. One of them is reached: if provisioning stops
  inside the transaction of the policy, the policy file is there without its table; Python then
  opens it and fails at the first statement, and the machine already refuses to open it. So a
  failure that the surroundings put at one of the operations between shows in Python and not here.
  For every such run there is a run of the machine with the same ends and files, the one where the
  failure comes at the first operation, and the theorems speak about all surroundings.

**What is compared.** The result of a command is a value of `Shown`, or nothing: a command that
raises, a command of a lost or closed process, and the return of `revoke` or of the constructor all
show nothing. `End` keeps these apart: a command returned a value, raised, lost its process, or was
not a call at all. The theorems below speak about both. The class and the text of an exception are
not compared: the translation has only one.

**With failures.** For every byte primitive `C`, every initial numbers, every list of commands and
all surroundings, starting with a root directory that does not exist and a registry that holds no
pair:

| Theorem | Statement |
|---|---|
| `history_sim` | The bytecode shows what the translation (`HostSource`) shows for the same commands, random bytes and tokens, and the last processes are related by `Same`: the same files, and a live controller for a live controller. The decisions about failures in the run of the translation are its own. |
| `history_ends` | In the same comparison every command, and provisioning, ends in the same way (`End`). |
| `all_histories` | The process is not `wrong`. What was shown is a history of the specification from an initial state, and the files represent the state that it reaches. It has no hypothesis. The specification does not name the command, the serial or the client: a result is tied to its command by `history_sim`, not by this theorem. |
| `never_wrong` | No process on the way is `wrong`, after any number of the commands. |
| `online_history` | The same for a peer that chooses each command from what it has seen, on the bytes of profile 6. In every store of Bob the round key has 1104 bytes and each mask 16 (`SafeSize`), and no key identifier is shown twice. |
| `finishes`, `agree` | With enough instructions the computable machine ends every history with this outcome; whenever it ends without `wrong`, its outcome is this one. |

These theorems are about safety. A controller that refuses every command would satisfy them, because
the translation may refuse at every operation that can fail. The next group excludes that.

**Without failures.** Here the translation runs in the same surroundings as the bytecode, so the two
runs are compared with nothing left open; the last row of the table names its one exception.

| Theorem | Statement |
|---|---|
| `step_exact` | One command, from any process that a reachable process of the translation represents: the same result, the same end, and related processes. |
| `exact_after` | The same after any history with any failures and lost processes before it. |
| `history_exact` | A whole history without failures from provisioning: the same results, related processes. |
| `online_exact` | The same for a peer that chooses its commands, on the bytes of profile 6. |
| `step_counted`, `history_counted`, `online_counted` | `step_exact`, `history_exact` and `online_exact` without the condition `Settles` below. Here the surroundings of the translation differ in one decision: at each `settle` for a block that Bob has accepted or fenced already, it is told that Bob's change count has moved. Nothing else differs. `online_counted` asks of the peer that it gives every command without failures whatever it has seen, `online_exact` only for the commands of the run. |

Their conditions are on the numbers of the provisioning (`BootFits`), on the process of the
translation before the command (`Fits`, `Free`, `Settles`; all four are decidable), and on the byte
primitives (`Shapes`):

* `BootFits`: numbers that Python accepts at provisioning: names that are not empty, at least five
  starts, a check limit of at least five, at least one session, and labels that fit into eight
  bytes. `Fits`: the numbers in the stores are those that SQLite and the eight-byte labels can hold,
  with room for the changes of one command.
* `Free`: the place of the next store is free, or holds what an unfinished rotation to this place
  has left. At any other file Python refuses, and the translation may refuse. The theorems about one
  command or after any history ask for it (`step_exact`, `exact_after`, `step_counted`). A history
  without failures leaves no such file (`Tidy.reached`), so the others do not.
* `Settles`, for the first four theorems: the command is not a `settle` for a block that Bob has
  accepted or fenced already. He has accepted it in the ordinary case of a lost answer, and he has
  fenced it if an earlier `settle` lost its process before Alice's part. There Python writes the
  value that is there already, SQLite counts the row as changed, and Bob's change count is larger by
  one than in the translation in the same surroundings, which compares contents and leaves the count
  open. The three theorems named `.._counted` cover it: they say which decision of the translation
  stands for the count (`counted`). `BCRun.Final.LostAnswer` computes a history of 19 commands with
  such a `settle` on both sides, with toy byte primitives.
* `Shapes C`: the byte primitives give strings of the widths that Python checks. `profile6_shapes`
  proves it for profile 6.

**The fixed client and the bound.** For the fixed client of section 3.29, `client_boot` proves
`BootFits` and `client_fits` proves `Fits` wherever no store waits under a staging name, which is
what the proof needs, for every admissible number `n` of epochs, every seed of 2272 bytes and every
tape. This client never calls `settle`, so `Settles` holds (`client_settles`).

* `pointwise`: on every key and every tape the network log of the bytecode is the log of the real
  side of the game `byteMachine`.
* `score_eq`: the number of runs that a test accepts is the same for the bytecode and for
  `SourceRun.score`. It assumes `Adm n`, which `SourceRun.score_eq` does not: with 2^63 sessions
  Python refuses to provision, and the translation without failures does not.
* `bound`: the inequality of `SourceRun.bound`, with the same terms, for the score of the bytecode.
  As there, the client, its schedule, the observed route, the tokens and the absence of failures are
  fixed, and the two sides are experiments, not devices.

**What the theorems rest on.**

1. **The machine.** That `PyBC.Machine` executes an instruction as CPython 3.13.14 does, that the
   arguments of a call are bound as CPython binds them (`bindArgs`, and `bindStar` for `guarded`),
   and that the dump shows the code objects, the decorators and the constants that the interpreter
   runs with.
2. **The primitives.** That each does what its Lean definition says. SQLite, the file system, the
   hash functions and the 36 functions of the package that are primitives are here.
3. **The disk.** That the type `World` is enough: it holds the rows and files that the controller
   reads. It does not hold, for example, some columns that no captured function reads, options that
   never change, the difference between a missing and an empty table, or a store or policy file
   before its first commit; section 12 of the account has the full list with a reason for each.
   `ROLLBACK` and the closing of a connection cannot fail here.
4. **The dispatcher.** That a command is the Python call that `BCRun.Run` makes, and that a value is
   read back as it says there.
5. **One root directory and one registry.** `rootV` and `registryV` stand for their path objects.
   The root directory does not exist and the registry holds no pair when provisioning starts.

`Python.Sem`, the parsed text and the leaves of sections 3.30 and 3.31 do not occur in the
statements of this section. The proofs use the parsed text only as an intermediate step that the
kernel checks (`SameRuns`).

`pilot/check_bytecode.py` tests items 1 to 4. It runs random commands on the Python controller in
CPython and on the same code objects in Lean, and compares how every command ended, its result and
the contents that `World` holds. With `--faults` disk operations fail and processes are lost, and
the number of operations of every command is compared too. For this the harness stands between the
program and the disk: `write_durably` and `move_once` are replaced by versions with two points of
failure each, so the two real ones are compared without failures only; `_tables` is replaced in most
scripts by one that makes the table `intent` first; and ten other functions that are primitives here
are wrapped so that each fails as one operation. `--sweep` lets every operation of provisioning and
of every command fail once in every way that it can fail; it takes long and is not part of
`scripts/check.sh`. `--changed` runs altered code objects and requires that the comparison notices
them. These are tests, not proofs.

**Not covered.**

* Two processes on the same files at the same time, threads, signals, and a process that is lost
  while SQLite or the file system is inside one operation in another way than the four decisions
  above.
* A controller object that is used after its `close()`. In Python its `revoke()` still marks the
  registry; here `close` ends the process.
* A registry with other pairs. Python refuses to provision labels that overlap with theirs.
* `registry=None`, and paths to another place.
* Arguments of other types than the translation knows, except as one opaque object. In particular a
  list of frames, which `receive` accepts in Python, has no representation: only a tuple has.
* Memory and time: `MemoryError`, `RecursionError`, durations and side channels.
* The modes of the package other than the managed streaming profile 6, `Controller.status`, the
  command line tools, and the JavaScript peer.
* Recovery by an operator after a crash between the commit of a store and the write of its anchor
  (`pilot/CONTROLLER.md`, "Offline recovery"). The histories here contain the crash, not the
  recovery.

## 4. Assumptions that are not theorems

### 4.1 Conditions on the site

* Route observation. In every attempt the adversary observes at most `m` of the `m + 1` routes.
  Which routes a single observer or a coalition can see is a fact about the site. The model fixes
  the reading at the moment of sending; a route read later, after the attempt was sent and by
  what happened since, is a site condition, not a move of the model.
* Edits on unread routes are shifts or whole replacements. Where an attacker can overwrite part
  of a frame on a route it does not read, Bob's answer may reveal bits of the round, and such a
  route has to be counted as read.
* Randomness. All secret randomness is uniform, independent and unknown to the adversary. The
  bench draws it from the operating system or from a pre-collected pool; whether the source has
  these properties is evidence the site provides.
* One-time material. Each mask and data key is used at most once per device. The model's devices
  never go back; a store restored from an older copy, or a second running copy, is outside the
  model. The bench imitates a monotonic counter with an anchor file, which a joint restore
  defeats.
* Budgets. `r` and `q` are indices of the model strategy. They are bounded by provisioned limits
  only if the device counts every complete round set given to Bob and every answer given to Alice
  out of turn, whether or not a check follows (strict counting on the bench). That this counting
  bounds the indices is an argument with tests, not a theorem.
* Provisioning and keys at rest. The preloaded secret, and any reserve of keys made at
  provisioning, are produced unobserved. The model has no adversary that reads a store.
* Local outputs. Reports printed on a device (file length, SHA-256 of the file) and, in sessions
  with status frames, the receiver's unauthenticated publication count are not observations of the
  model; the count shows record boundaries.

### 4.2 What the strategy types forbid without a hypothesis

These restrictions are part of the definitions (`Veil.VPlan`, `Routes.XPlan`) and appear in no
hypothesis of a theorem.

* The set of routes read for an attempt is named at sending (in `XPlan`, the number of reads is
  named before the first read, and the routes are chosen one by one); no route is read after
  sending, and reading cannot stop early depending on what was read.
* A route is read whole: value share and tag share together.
* An edit is a shift or a replacement by a value the adversary names; part of a packet cannot be
  replaced while the rest is kept, and an unread packet of another attempt cannot be inserted.
* All `m + 1` routes of an attempt are delivered in one step, and the mask number at delivery is
  the number at sending.
* In `VPlan` the string brought to Alice is fixed no later than Bob's answer; the late-answer games
  lift this for one comparison per attempt.
* Restarts happen between steps, never in the middle of a device step.
* Time, frame sizes and incomplete sets of frames are not steps of the game.
* The strategy has no randomness of its own.

## 5. What is not proved, and known limits

* Until section 3.27 no theorem was a statement about the Python or JavaScript programs.
  Section 3.27 states one about the controller of the registered managed profile 6, through a
  translation of its source whose trust base is named there, and section 3.32 states the same for its
  captured bytecode, on a machine and with primitives defined in Lean. It is a safety statement about
  admissible finite executions, not a probability, and it covers neither the JavaScript peer nor
  the other modes nor the interfaces that section excludes. The Lean reference
  receiver (section 3.6) is a program about which theorems are stated; its relation to the
  game is proved for the local computation of `land` (section 3.7) and for the first attempts
  of a session, with any number of own windows of the adversary before the first decision on the
  target (sections 3.8, 3.9, 3.11 and 3.12), and probability bounds are carried to two events of
  its output in the first root attempt and to their union (sections 3.13 and 3.14), and to one
  event of two root attempts with one hash key and one point of feedback, with any fixed check
  limit and with every root decision as feedback (sections 3.15 to 3.17), and to one event of
  three root sendings with two points of feedback (section 3.19), and to one event of up to eight
  root sendings in any fixed order with seven points of feedback (section 3.20); not for whole
  executions, and
  the whole queue of the bench (eviction by age and number) is not proved.
* Chains of the joint game have no profile-form theorem: there is no `pilot3_…` instance for
  chains, and the numbers are added over the links.
* For chains, the comparison world for supplied keys is an average over value tuples. There is no
  explicit game for chains; an explicit game exists for one session (`Ask.pilot3_ask`,
  `Fresh.pilot3_joint_ask`) and for two sessions (`FreshTwo.pilot3_spare_ask`,
  `JointTwo.pilot3_joint_two_ask`, the latter with values on all blocks and a share of tickets at
  most `2^-64`).
* Open question. Whether, for the strategies of the model, there is a game with a string that does
  not depend on the key, for the comparison with tuples without tickets, is not decided. The
  example on a two-bit block, in one session of the game `Carry.veilG`, shows two things.
  `JointChain.spy2_plain_not_fresh`: for the strategy `spyKey2`, which reads the only route and so
  violates the reading condition (`JointChain.spy2_reads`), the identity of the form
  `Ask.ask_sum` fails for the subset `{0, 1, 2}` of values: the average of the explicit game over
  any non-empty list of strings differs from the average over the subset. This refutes the
  identity for a subset as a statement about all strategies with `Ask.Once`.
  `JointChain.quiet2_plain_fresh`: for the strategy `quietKey2`, which does not read the route, the
  identity holds for any list of values. Other strategies are not enumerated. In the example the
  dependence on the key is visible to `spyKey2` because it reads the pad; whether it is visible
  to strategies of the model in another way (through the receiver, which opens a delivered packet
  with its own copy, and through the rollover rule, which reads the history) has not been
  investigated. The example says nothing about an approximate comparison.
* There is no explicit comparison sum with values on all blocks for three or more sessions;
  `JointChain.joint_spare_mixed` adds the share of tuples with tickets as it is.
* Payoffs after a matched late answer, and continuations after a stopping event, are bounded
  parameters. The devices after such an event are not modelled; that their behaviour is a
  bounded continuation is a reading of the definition. A bad-outcome bound is not a statement
  that both sides hold a supplied key: an adversary can leave a key with one side only.
* `Joint.XTame` is wider than its justification, and there is no lemma that reduces an arbitrary
  strategy to that form. `Routes.Flat` is not removed. There is no lemma that every ordinary
  strategy is an `XPlan` strategy with the same count; for ordinary strategies the earlier
  theorems remain.
* When the adversary does not know Alice's string, a late string is compared only if nothing was
  named at delivery. That naming one string and bringing another is not a behaviour of the line
  in front of the device is an argument, not a theorem.
* The adversary's memory is a record in the log written by its own strategy. The next session
  receives the log after the rollover without the round observations and sees what was read only
  through such records. Four outcomes of steps are not written to the log; that the next session
  can compute them is a reading, not a lemma.
* The ticket text depends on the run, while the streams of the model are fixed before the game.
  The model reads a run as streams that hold every possible ticket block, with a strategy that
  requests the right one; `Adaptive.device_eq` and `Compose.compose_eq` prove that a device that
  composes these blocks itself gives the same counts. That the strategy can compute the bench rule
  "hand out the smallest unused key" is an argument, not checked in Lean.
* In the model both sides of a rollover use one secret; the receipt's comparison of the two
  secrets on the bench is not part of the theorem.
* The bounds are sums and are not tight. In a rolling session the coefficients include the
  replacement of the next secret by a uniform one; in the last session overlapping events are
  added.
* Not covered at all: data in both directions within a session, cancellation of a rollover,
  availability (an active adversary can always stop a session), a general liveness theorem,
  timing and frame-size leakage, the profiles `IC-PILOT-1` and `-2` against reading in flight,
  and whatever another cipher does with a supplied key.

* The transfer of section 3.27 to the probabilistic experiment of section 3.26 is not proved.
  Sections 3.28 and 3.29 prove a transfer for one fixed client, over four epochs and over any
  admissible number of epochs fixed at provisioning, to the game `byteMachine` and not to the
  chain of section 3.26; other clients, an adversary that controls the delivery, storage faults
  and restarts are outside it. For the general case
  three premises are missing, and `HostChance.lean` is where they would have to be discharged.
  First, that the byte functions of the program are the functions the chain evaluates: the
  profile-6 layouts of `pilot/oem_pilot.py`, modelled in `pilot/HostRun.lean`, against
  `Post.wideHash` (`proofs/RiskLimit.lean`) and the envelope layouts. In Lean,
  `Host.HashBridge.hash_eq` and `tag_eq` (`proofs/HostGame.lean`) relate the accumulator and the
  byte tag to the bit-level Toeplitz definition. In particular, `round_eq` identifies
  `profile6.roundTag` with the tag using `Post.wideHash` for a 1104-byte key, a 16-byte pad and
  a 1088-byte input. The correspondence between the executing Python implementation and those
  Lean functions still relies on tests and trust in the translation; the executable layouts
  are compared with the reference vectors by `pilot/test_pilot.py`.
  Second, that the sending steps of a run under a `Peer` are the steps of one `Wide` plan, with
  the same names, masks and receiver decisions; the obstacle is that a release of application
  blocks has no step in the earlier command alphabet (`old_keeps_credit`), so the plan has to be
  built against the extended specification of section 3.27, not transported along that automaton.
  Third, that the event `Mirror.bad` of a program run is the alarm of the chain; the program
  model has no adversary, so this one cannot even be stated inside it and has to come from the
  model of section 3.26. Until all three hold, the numbers of section 3.26 are statements about
  the model there, not about a run of the program.
* The claim of section 3.27 is safety only. It says nothing about availability, about timing, or
  about what an adversary learns; and a program that refused every command would satisfy it. The
  differential runs of `pilot/check_host.py` are evidence against that for the histories they
  check, and they are tests. For the fixed client of sections 3.28 and 3.29 there is
  also a proof: `fixture_link` and `fixtureN_link` show that its run finishes, and `fixture_all`
  and `fixtureN_all` that its network log at each epoch boundary equals the log the game
  predicts. For the captured bytecode, `history_exact` and `history_counted` (section 3.32) say that without
  failures and under conditions on sizes it does what the translation does, for every list of commands.

## 6. Relation of the bench to the model

The bench (`pilot/`) consists of a Python endpoint and a two-process harness over three
transports, a JavaScript implementation written from `pilot/SPEC.md` and the vector files, and
tests. The relation of the Python and JavaScript programs to the model is by vectors and
tests, not by proof; the Lean reference receiver run by the bench is the exception of
section 3.6.

* Reference bytes. `pilot/Vectors.lean` evaluates the Lean definitions of the wire profiles and
  prints frames, tags, the rollover cut and the receipt. `scripts/check.sh` compares this output
  with the stored `pilot/vectors*.json` files and with the Python code (144 tests in
  `pilot/test_pilot.py`). This establishes agreement on the listed inputs.
* Scenarios. `pilot/test_link.py` (62 tests) runs two processes over TCP, UDP and a spool directory
  and replays loss, change and reordering of frames, late confirmations, restarts, limits,
  restored stores, key supply and rollover. This establishes that the programs behave as the
  rules say in those scenarios.
* Interoperability. `pilot/test_interop.py` runs the Python endpoint against the JavaScript
  implementation; it needs Node.js and is not part of `check.sh`. The JavaScript implementation
  keeps its stores in memory, so storage, restarts and anchors are not checked by it.
* Whole batches. Fifteen tests in `pilot/test_core.py` cover release, rejection, rotation and
  storage boundaries. Seven tests in `pilot/test_lifetime.py` cover the reserved mode and
  integer accounting. Ten tests in `pilot/test_documents.py` cover bounded chains,
  document bytes, late frames and non-replacing publication. Thirteen tests in `pilot/test_stream.py`
  cover streaming epochs and a Lean comparison of the gate and payload cut. Seven more envelope scenarios in `WideReceiverTests` compare the
  profile 6 Lean receiver and Python. The JS comparison for profile 6 runs in the separate
  interoperability suite.
* Reference receiver. `pilot/test_receiver.py` has 42 base cases for profile 3. In all of them the Lean reference
  receiver (sections 3.6 to 3.8, run as the stream `Landing.windows`) and the Python receiver
  (`link.RoundSets` and
  `Endpoint.receive_round`, the code the bench process runs) get the same envelopes; compared
  are, per window, the outcome, name, decision, confirmation frame and number of inputs
  consumed, and at the end the counter and the names of the masks held and of the partial
  sets. The values of the masks, the contents of partial sets and the issued material are not
  compared directly. The values of both child masks are exercised: after round 8, rounds 16
  and 17 are accepted only with the masks that accepting round 8 stored. Round 17 is from the
  reference vectors; round 16 is made at test time by the Python sender on synthetic values,
  and the same sender reproduces rounds 8 and 17 of the vectors byte for byte. Two cases keep
  a frame of round 8 from an earlier window: the honest frames that follow are accepted if the
  kept frame is the honest one, and refused in the tested case where it differs in one bit. The JavaScript implementation has
  no envelope layer and no limits: in the 32 cases without a limit it gets the full sets the
  Python assembly produced (48 sets in 28 cases), and its decisions, confirmation frames and
  final mask names are compared. Every case has a written expectation of the outcome, name
  and decision of each window; 17 cases also of the counter and the partial names. Two cases
  put a set of the name 9 with a wrong tag before the honest round 8: mask 9 is spent, and
  round 8 is accepted without a limit and refused at a strict limit of one check. One case puts
  a set of the name 32, which no place has, before round 8: no mask is spent, the masks are
  those of round 8 alone, and with strict counting the counter is 2. Two cases spend mask 9
  once before round 8: its set comes twice (the second finds no mask), or one frame of it
  stays in the buffer while a set of 32 decides. Seven pairs of runs, in both counting modes,
  follow the experiment of section 3.15: both receivers get a first segment, the Lean receiver's
  answer at name 8 chooses the continuation, and both get the whole concatenated input in one
  run, with a written expectation for both runs. Round 9 is made by the Python sender after the
  confirmation of round 8. The pairs cover two honest roots, a late round 8, a set of 9 across the
  boundary, a complete 9 before 8 (a fixture for the time boundary, not a claim that the second
  sending is available early), a wrong tag under 9 before 8 after which the correct round 9 finds
  no mask (it is accepted on a fresh receiver), a child round between, and silence followed by 9.
  Four such experiments run at the check limits 1, 2 and none in both counting modes (section
  3.16): at each limit the Lean receiver's answer at 8 chooses the continuation, the accepted
  names are written for each mode and limit, the accepted rounds at a smaller limit, in the
  order of acceptance, are a prefix of those at the next larger one (a check stronger than
  `adaptive`, which compares each name), and where the continuation changed (among them a set of
  32 charged by strict counting with limit 1, and an early 9), the receiver at the smaller limit
  accepts nothing after the first segment.
  Eight first segments run at the limits 0, 1, 3 and none in both counting modes (section 3.17):
  at each limit the Lean receiver's report of root decisions on the first segment chooses the
  continuation, also by the reason of a refusal, with six branches in all. Both receivers are
  compared on the windows and on the reports, with written reports for the main branches and for
  a limit reached at the start; the accepted rounds grow with the limit as above. Two segments
  differ only by an accepted or a refused child set before a set of 32: in loose counting with
  limit 3 the later refusal under 10 is `limit` in one and a wrong tag in the other; in strict
  counting and without a limit the reports agree. The bench does not compare the accepted
  material.
  Twelve inputs in strict counting at the limits 0, 1, 2, 3, 8 and none (section 3.18): for both
  receivers, the names and codes of the root decisions and the final counter are computed from
  the input, the limit and eight bits of root acceptances alone, with the bench's own envelope
  parser and assembly; all four root codes occur. This tests the projection on these inputs.
  Six three-segment experiments at the limits 0, 1, 2, 3 and none in both modes (section 3.19):
  round 10 is made by the Python sender after the confirmations of 8 and 9; the Lean receiver's
  report on the first segment chooses the second segment and its report on the first two the
  third. Both receivers are compared on every prefix and on the root reports, with written
  reports and accepted names, an early round 10 (a fixture for the time boundary, not access to
  a future tag), a rejected set under 10, round 10 split over the three segments and a child
  round; the accepted rounds in order grow with the limit, and where a limit changed the second
  or the third segment, the smaller limit accepts nothing after it.
  Six eight-segment experiments at the limits 0, 3, 6 and none in both modes (section 3.20):
  rounds 8 to 15 are made by the Python sender, each after the confirmation the Python receiver
  formed for the one before; after each segment the Python receiver's report on the input so far
  joins a history, and the next segment is chosen from the whole history. The plans are a replay
  of 8 once a report lacks an acceptance, round 8 completed at the last segment between the frames
  of 15, the order 15 down to 8, an early round 15 (a fixture for the time boundary, not access to
  a future tag), an extra boundary with no new round and round 15 never sent, and a child round.
  The Python receiver runs on every prefix and the Lean receiver, in one run, on every prefix of
  the replay plan and on the whole input of the others; where both ran they are compared as above
  and on the root reports, every accepted root carries the confirmation its sender accepted, the
  accepted rounds in order grow with the limit, and the replay continuation changes at each of the
  seven boundaries.
  Further tests check that `pilot/Receiver.lean` refuses a configuration of the wrong size, a pair
  with other than two elements and an unreadable file with exit code 2, and prints no part
  of an input value.
  This establishes agreement on those inputs; the proof covers only the Lean function.
* Classification. `pilot/TRANSITIONS.md` lists every transition of the game and every device
  action and marks each as a theorem of the model, an engineering rule with a test, or open.

What the tests do not establish: that the programs implement the model on all inputs; durability
of one-time use under power loss, restore or cloning on real storage; the quality of a randomness
source; timing behaviour; or any property of the bench as a product.
