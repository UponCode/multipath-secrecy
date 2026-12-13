# Soundness and scope

This document states what the Lean development establishes, under which model, and what it does
not establish. It is written for a reader who wants to check each claim against the source.
Theorem names are given as `Module.theorem`, where `Module` is the file `proofs/Module.lean`.
Most modules declare their contents in the namespace `Retry.<Module>` (for example the full name
of `Carry.pilot3_carry` is `Retry.Carry.pilot3_carry`); `Multipath`, `Necessity` and `Toeplitz`
use their own names as namespaces. Every module header has the sections "What is proved", an
account of the model or assumptions, and "What is not here"; where this document and a module
header differ, the header and the Lean statement are authoritative.

No external audit of the proofs, the model or the code has been performed.

## 1. What is machine-checked, and the trusted base

What is checked is that each stated theorem follows from the definitions. The check consists of
four parts, all run by `bash scripts/check.sh`.

1. The Lean 4.36.0 kernel accepts every module, built with `warningAsError = true`.
2. The audit in `proofs/Audit.lean` collects, for every declaration of the 65 project modules
   (auxiliary declarations included), the axioms it depends on, and fails if any is outside
   `propext`, `Classical.choice`, `Quot.sound`. An unfinished proof appears as `sorryAx` and
   `native_decide` as `Lean.ofReduceBool`, so both are rejected; so is any custom `axiom`. The
   module list of the audit is the same as in `lakefile.toml`.
3. Every public theorem of those modules is exported with all its dependencies by `leanexport`
   and re-checked by the independent kernel `nanoda`, with the same three axioms permitted and
   any other axiom a hard error. The names are passed in chunks; the script compares the number
   of checked names with the number of public theorems and fails on a mismatch. Private lemmas
   are not exported by name; they are checked as dependencies of the public theorems that use
   them. If `nanoda_bin` is not found in the toolchain the script exits with code 2 and the
   check is incomplete.
4. Bench steps (section 6), which do not bear on the proofs.

In the last complete run the axiom audit covered 10 643 declarations and nanoda re-checked
3 695 of 3 695 public theorems.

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
(`w + 1 = 64`); `IC-PILOT-4` is the same with two routes; `IC-PILOT-5` has 128-bit tags. Theorems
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

* No theorem is a statement about the Python or JavaScript programs. The Lean reference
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

## 6. Relation of the bench to the model

The bench (`pilot/`) consists of a Python endpoint and a two-process harness over three
transports, a JavaScript implementation written from `pilot/SPEC.md` and the vector files, and
tests. The relation of the Python and JavaScript programs to the model is by vectors and
tests, not by proof; the Lean reference receiver run by the bench is the exception of
section 3.6.

* Reference bytes. `pilot/Vectors.lean` evaluates the Lean definitions of the wire profiles and
  prints frames, tags, the rollover cut and the receipt. `scripts/check.sh` compares this output
  with the stored `pilot/vectors*.json` files and with the Python code (127 tests in
  `pilot/test_pilot.py`). This establishes agreement on the listed inputs.
* Scenarios. `pilot/test_link.py` (60 tests) runs two processes over TCP, UDP and a spool directory
  and replays loss, change and reordering of frames, late confirmations, restarts, limits,
  restored stores, key supply and rollover. This establishes that the programs behave as the
  rules say in those scenarios.
* Interoperability. `pilot/test_interop.py` runs the Python endpoint against the JavaScript
  implementation; it needs Node.js and is not part of `check.sh`. The JavaScript implementation
  keeps its stores in memory, so storage, restarts and anchors are not checked by it.
* Reference receiver. `pilot/test_receiver.py` has 42 cases. In all of them the Lean reference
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
