# Multipath Secrecy

Two devices share a short secret. Can they agree on more secret bits, even if someone listening in has unlimited computing power?

It depends on what the listener can hear. Suppose they see every message and the devices have independent sources of private randomness. If the devices must always agree and the new key must stay perfectly secret, the key can be no longer than the secret they started with. [Here's the proof for our model](proofs/Necessity.lean).

Now give the devices two routes. The sender picks a fresh random block and a random mask of the same length. It sends the mask over one route and the block XORed with the mask over the other. The receiver XORs the two messages to recover the block. [Either message alone tells a passive listener nothing about the block](proofs/Multipath.lean).

[That idea is decades old](docs/RELATED_WORK.md). What happens when a reply arrives late, a device restarts, or the two devices need to set aside part of what they've just agreed on for the next session? That's where most of the work in this repository begins.

## From the proof to the program

Our first proof for the controller used a translation of the Python code into Lean. We wanted to know whether the same bound would hold for the instructions Python actually produced.

We captured the code objects that CPython 3.13.14 generated for 81 functions and a wrapper. Then we wrote a machine in Lean to run them.

For one client, we proved that the bound carries over. The client follows a fixed schedule, messages arrive unchanged and on time, and storage never fails. Each epoch is one session. The observer records traffic on the first of two routes, the replies and the public documents used to switch sessions.

Pick any yes/no test of that record. Over `n` epochs, the probability of a yes differs by less than `n · 2^-123` between the real and ideal experiments. The proof covers every positive `n` with `21n + 2 < 2^63`. [SOUNDNESS §3.32](SOUNDNESS.md#332-the-captured-bytecode-over-whole-histories) explains the experiments and the separate results for crashes and disk failures.

## Before you rely on this

At least one route must stay out of sight on every attempt. Nothing in the software can check that for your network. The devices also need fresh, independent, uniform randomness that the observer cannot see.

The bound above is about the observer's record. The keys handed to the application are not in that record, and the number is not the chance that a key gets stolen.

We trust that our Lean machine does what CPython does. We also trust our descriptions of SQLite, the file system, the hash functions and 36 helper functions of our own. The full check runs about 2,200 commands on both sides and compares the results, half of them in scripts with injected disk failures and killed processes. That is testing, and it can miss things. [The account of the bytecode](docs/BYTECODE_ACCOUNT.md) goes through every item.

Nobody outside the project has audited any of it. The license covers evaluation only. Use throwaway data.

## Try it

With Python 3.8 or later, you can try the three-route demo. It sends a file between two local processes using TCP, UDP and a shared folder. The proof above uses a different, two-route setup.

```sh
python -B pilot/link.py run --file pilot/vectors.json --out received
```

The copy ends up in `received/record-000000.bin`. Everything runs on your machine, so this shows the mechanics and not the secrecy.

Our last full check took 86 minutes and used a few more tools. [Reproducing the checks](#reproducing-the-checks) lists them.

## Where to go from here

* [SOUNDNESS.md](SOUNDNESS.md) describes the model, the assumptions and what is not proved. Read it before quoting any number from this page.
* [Result at a glance](#result-at-a-glance) is the table of theorems and bounds.
* [pilot/CONTROLLER.md](pilot/CONTROLLER.md) shows how to use the controller, [pilot/CORE.md](pilot/CORE.md) covers the two-route batch interface under it, and [pilot/SPEC.md](pilot/SPEC.md) has the wire format.
* [docs/RELATED_WORK.md](docs/RELATED_WORK.md) says who did which part before us.

## Result at a glance

Notation. `r` bounds, on every path of the adversary strategy, the number of deliveries of
attempts plus the rounds the adversary composes itself; `q` bounds the number of steps
`early`, which in the late-answer games also carry the late comparisons (a delayed delivery of an
assigned answer by a step `confirm` does not spend it);
`p` is the number of shared round masks at the start of a session. These are budgets of the
strategy in the model, written as indices of its type. A tag has `w + 1` bits. Every bound below
is stated in Lean as "count multiplied by `2^(w+1)` is at most another count multiplied by
`2^(w+1)`, plus a coefficient times the number of all variants"; read as a difference of
probabilities it is the coefficient divided by `2^(w+1)`. The profiles with 64-bit tags, `IC-PILOT-3` (three routes) and `IC-PILOT-4` (two routes), have
`2^64` in the denominator; the theorems named `pilot3_…` and `pilot4_…` state those cases. Module names below are file names in `proofs/`; most modules declare their contents in the
namespace `Retry.<Module>`.

| Theorem | Meaning in plain words | Bound |
| --- | --- | --- |
| `Multipath.partial_view_perfect_secrecy` | Passive adversary, one round, at most `m` of `m + 1` routes observed: for any two keys and any observation, the number of mask tuples producing that observation is the same (perfect secrecy in counting form). | exact equality |
| `Necessity.all_tapped_cannot_grow`, `Necessity.deterministic_split_leaks` | With all routes observed, perfectly secret keys (counting form) on which the parties always agree cannot exceed the shared secret in length. For a deterministic, correctly decodable encoding of the key alone, each pair of distinct keys can be distinguished on some single route; the route may depend on the pair. | necessity of both assumptions |
| `Veil.toeplitz_veil` | One session, adversary reads up to `m` routes of each attempt in flight and edits all of them at delivery: the receiver publishes something other than a prefix of the stream, a bad outcome occurs, or an early answer matches. | `r/2^v + 4r·(2^-(8(s+1)+v+c+2(w+1)) + 2^-(w+1)) + q/2^c` |
| `Carry.pilot3_carry` | Two data streams of the same shape cannot be told apart by any test on the log, with arbitrary bounded continuations after the two stopping events; two-sided. | `(19r + 3q)/2^64` |
| `Supply.pilot3_spare`, `Ask.pilot3_ask` | Keys handed to another cipher, requested by the strategy at any time, against an average over uniform spare blocks; against an explicit game with fresh strings when the strategy requests each spare block at most once and no block beyond them; two-sided. | `(19r + 3q)/2^64` |
| `Rollover.sessions_tilt` | A chain of any number of sessions, each started from unused keys of the previous one with a ticket and a receipt; one-sided comparison of two worlds. | sum of `19r + 3q` (last) and `60r + 10q + γ` (each rollover), over `2^(w+1)` |
| `ChainBad.chain_bad` | Bad outcome (accepted forgery of a round, data packet, ticket or grant; matched early answer; diverged copies; receipt named before issue) anywhere in such a chain. | sum of `11r + 2q` and `60r + 10q + γ`, over `2^(w+1)` |
| `JointChain.joint_sessions_both` | The joint adversary (chooses routes one by one by what it has read, brings late answers, records what it read) over a chain of any number of sessions; two-sided. | sum of `19r + 3q + 4(p + 3r)` and `60r + 10q + γ + 4(p + 3r)`, over `2^(w+1)` |
| `JointChain.joint_chain_bad` | Bad outcome anywhere in a chain of the joint game; a matched late answer counts as far as a bounded payoff parameter counts it. | sum of `11r + 2q + 2(p + 3r)` and `60r + 10q + γ + 2(p + 3r)`, over `2^(w+1)` |
| `JointChain.joint_spare_chain` | Key supply in a chain of the joint game, against the average over a list of valid value tuples; two-sided. | the bound of `joint_sessions_both` |
| `Receiver.pilot3_complete`, `Receiver.parse_sound`, `Receiver.decide_check` | For one `IC-PILOT-3` assembly window, the executable Lean receiver parses envelope bytes and decides on the first complete set. It uses `Pilot.receiveVeiled` when the name can have children, Bob holds the mask and the check is within budget; otherwise it refuses (no children, no mask, limit). The assembly theorems allow an empty or valid partial buffer and exclude eviction. Starting with an empty buffer, the receiver accepts the three honest envelopes in route order when the session label, round key and mask match, the name can have children and the check is within budget (`Receiver.pilot3_honest`). The bench runs this very function. | functional correctness, no bound |
| `Landing.window_land_answer`, `Landing.stream_lands`, `Landing.strategy_edits_from_view` (earlier name `device_strategy_is_land`, kept) | For one attempt in flight, the model maps the shares the adversary reads to a fixed sequence of envelope operations: deliver the honest frames late, repeated or not at all, shift or replace a share whole, add envelopes of its own. The edits depend only on what it read and the public parameters. Starting from an empty buffer without eviction, if the receiver first decides on that attempt's name while the name is eligible and the check budget is available, its decision agrees with the game's local `land` calculation (`Veil.vAcc`, `Veil.vTheir`, `Veil.vReply`) using Bob's current device mask, if present. Excluded by the model: changing the header of a frame that was not read, and overwriting part of an unread share. This row does not establish that the game reaches that step or that a full device run inherits the game's bounds. | functional correspondence, no bound |
| `Attempt.decision_from_view`, `Attempt.first_attempt_closed`, `Attempt.first_attempt_device`, `Attempt.first_attempt_game`, `Attempt.second_children` | The first attempts of a session, same adversary. Whether the receiver decides on an attempt's name is computable from what the adversary read (`ready`: a frame of the name on every route, honest or its own). The plan of one attempt keeps the place of the mask in the game's pool apart from the name on the wire, which the dictionary of `Devices.lean` binds; the two numbers can coincide later in a session but have different meanings. For the first root attempt, with a terminal continuation on non-delivery, the game selects `land` exactly when the receiver has a complete set for the target wire name. The target mask agrees, and the receiver returns the local `land` answer unless its check budget is exhausted. Separately, Bob's masks agree after two matched, sequential start/land pairs at distinct roots in either order, with no check limit and no intervening windows. An extra window can break mask agreement if the plan omits it. In `Attempt.other_window_breaks_agree`, a wrong tag under name 9 spends Bob's mask 9 before the decision on name 8, while the plan for 8 alone keeps it. This result does not transfer the game's probability bounds to full device executions. | functional correspondence, no bound |
| `Stray.first_window_name`, `Stray.solo_step`, `Stray.one_window_root`, `Stray.one_window_root_game`, `Stray.one_window_unnamed` | One window of the adversary's own frames after the first root attempt of a session starts and before the first decision on that target attempt, no check limit. Which name the first window decides on is computable from what the adversary read. A window under the name of a root is the game's own sending at that root's place, with the key and tag of the adversary's set: the receiver accepts the set exactly when that sending passes, and the game then stops with the forgery flag set, before `land`; otherwise Bob's mask is spent on both sides and the masks agree again after the attempt lands. A window under a name no place has is no step of the plan and changes no mask. With strict counting and no check limit, a missing mask costs one check for an eligible name. A name of 2^31 or greater is refused before counting. Neither refusal changes Bob's masks, so equal masks do not mean an equal check budget. Several windows, windows between attempts, the limit and the probability transfer are not covered. | functional correspondence, no bound |
| `Trace.windows_trace`, `Trace.tuples_from_view`, `Trace.before_target`, `Trace.no_target` | Any finite number of windows of the reference receiver, on the device side only. The windows are a scan of the parsed frames: each completed window decides on the first set that becomes full, its frames leave the buffer, and later frames of the same name are assembled again; a final incomplete window contributes no decision. The ordered names of completed sets and the contents of every set under a name other than the target's are computable from what the adversary sent; Bob's decisions on them also need his secret state. Before the first decision on the target, every earlier window is such a set, and the target decision is on the attempt with the edits chosen from what the adversary read. The relation of these windows to the game is not covered. | functional description, no bound |
| `Foreign.foreign_delivered`, `Foreign.foreign_missed`, `Foreign.budget_exists`, `Foreign.foreignPlan_incomplete` | Any finite number of windows of the adversary's own sets before the first decision on the first root attempt of a session, against one plan of the game, no check limit. The plan computes the foreign sets from what the adversary sent and puts the game's own sending at the place of each set whose name has one; its budget is one number fixed before any view for the strategy, which exists because the views of a profile are finitely many, but has no useful size. If the receiver accepts a foreign set, the game's count at the node is that of a stop with the forgery flag set, before `land` or `quiet`. Otherwise Bob's masks agree after the own sendings, the target decision agrees with `land` and the masks agree after it; when the target is not delivered the plan reaches `quiet`. A shorter plan is in the next row; windows after the target, several attempts, the limit and the probability transfer are not covered. | functional correspondence, no bound |
| `FirstSeen.short_eval`, `FirstSeen.plan_eq`, `FirstSeen.session_eval`, `FirstSeen.short_delivered`, `FirstSeen.short_missed`, `FirstSeen.short_incomplete` | The same windows against a shorter plan: only the first own sending at each of the seven other root places is kept, so the plan has a `start`, at most seven own sendings and one step for `land`, whatever the strategy. After a rejected own sending a repeat at that place changes neither the game's ledger nor its pool, so the shorter plan reaches the same first passing sending, ledger and pool as the full one; with closed continuations the two plans have the same count from the start. The receiver's first accepted foreign set has the name of the place of that sending (the full sending, ledger and pool are compared between the two game walks); if there is none, the target decision agrees with `land` and the masks agree after it, and without delivery the masks agree with the receiver's final state. Seven is the maximum length of the plan's list in this model of the first root attempt (the list can be empty); it does not bound the receiver's checks, work or inputs. A continuation that reads the budget left can tell the plans apart, and the first appearance, not the last, must be kept. No probability is transferred. | functional correspondence, no bound |
| `ForeignBound.pilot3_foreign`, `ForeignBound.seven_bound`, `ForeignBound.toeplitz_transfer`, `ForeignBound.hit_iff` | One event of the reference receiver, defined on its output: in the first root attempt of a session, the receiver accepts a set under a name other than the target's before its first decision on the target, rejected or accepted (or anywhere in the stream if there is none). With eight shared masks drawn independently and uniformly, no check limit and a strategy fixed in advance that chooses its moves from what it reads of this attempt, the fraction of outcomes with this event is at most `7 / 2^64` for `IC-PILOT-3`, for any fixed hash key and any routes read; through the game and its Toeplitz bound, with uniform hash keys and one unread route, the same event is at most `48 / 2^64`. These are two bounds for one event, not to be added. An acceptance under the target's name, a target rejected and then another name accepted, later windows, several attempts and secrecy are outside the event. | `7 / 2^64` (direct), `48 / 2^64` (through the game) |
| `TargetBound.pilot3_joint`, `TargetBound.pilot3_target`, `TargetBound.limit_seven`, `TargetBound.pilot3_xu` | A second event of the reference receiver in the same first root attempt: its first completed decision under the target's name, rejected or accepted, is an acceptance of material other than Alice's (the chunk, the confirmation string or a child mask differs; the confirmation frame is not compared). With the round hash key and the eight shared masks drawn independently and uniformly and kept from the adversary, any check limit, counting mode and starting counter fixed in advance, and a strategy fixed in advance that chooses its moves from what it reads of this attempt, without adapting to the receiver's answers, this event has probability at most `1 / 2^64` for `IC-PILOT-3`; the bound `7 / 2^64` of the previous row holds for any such limit; and the union of the two events, which may overlap, is at most `8 / 2^64`. Any routes may be read for these two events; secrecy under full reading does not follow. The reference hash is exact XOR-universal over a uniform 1,064-byte key, of which 8,511 bits are used; whether a device's key source is uniform is not proved. Later windows, several attempts with one hash key, separate confirmations, restarts and stored state are outside; two root attempts are in the next row. | `1 / 2^64` (target), `8 / 2^64` (either event) |
| `RootPair.pilot3_pair`, `RootPair.pilot3_flights`, `RootPair.root_rx`, `RootPair.conditional_second` | Two root attempts with one hash key, a different experiment from the previous row. Alice sends under 8 and then under 9, both values fixed before the draw; one hash key and the eight root masks are drawn independently and uniformly from the start and kept from the adversary; the receiver starts from an empty buffer with no check limit and reads one stream in two segments. The first segment is any function of the honest tag of 8; the second may depend on that tag, on the receiver's answers at 8 on the first segment (the accepted material with the confirmation frame it formed, or nothing) and on the honest tag of 9. No other answer reaches the strategy. One run on the concatenation decides; sets incomplete at the boundary, spent masks and later windows carry over. The event is the union of four conditions: at 8, an acceptance other than Alice's result over the whole stream; at 9, any acceptance in the first segment; at 9, an acceptance other than Alice's result over the whole stream; any acceptance at 10 to 15. Alice's result is her whole material with the confirmation frame the receiver forms; the delivery of that frame to Alice is not covered. Name 9 costs one term: either its first complete set is in the first segment (a guess of its mask) or it comes, if at all, after the second honest tag (one forgery charge). A late correct acceptance at 8 is allowed; child names, other feedback, a check limit (a fixed limit: next row), more attempts, secrecy under full reading, restarts and the whole session are outside. | `8 / 2^64` (this event) |
| `PairLimit.pilot3_limit`, `PairLimit.count_le`, `PairLimit.adaptive`, `PairLimit.pilot3_mixed` | The two-root experiment of the previous row with a check limit fixed in advance, with the counting mode and the starting counter. At each limit the actual answers at 8 of the receiver with that limit choose the second segment, so different limits can lead to different inputs. The same event of four conditions is at most `8 / 2^64` for every limit, no limit and a zero limit included. The proof compares two ordered limits in one counting mode for the same strategy: until the smaller limit is reached both receivers decide alike, and after it the receiver with the smaller limit accepts nothing in any continuation, so its acceptances under each name are a prefix of the other's even when the continuations differ; the count of the event does not decrease as the limit grows (`count_chain`). That comparison of limits (`adaptive`) holds even for a continuation that reads the full decision rows; the probability bound of this row uses only the answers at 8 (every root decision: next row). A wrapper lets the second segment pass frames of either sending, so an unread honest frame of 8 can arrive late (`mixed_inputs`). Counting modes, starting counters and strategies are not compared; availability, delivery of confirmations, secrecy under full reading, other quotas of the bench, child names and whole sessions are outside. | `8 / 2^64` (this event, any fixed limit) |
| `RootFeedback.pilot3_feedback`, `RootFeedback.proxy_good`, `RootFeedback.cap_good`, `RootFeedback.old_event` | The two-root experiment with a stronger observer. Alice still sends twice, under 8 and then under 9, with one point of adaptation, but the second segment may depend on the receiver's report on the first segment: the ordered decisions on every complete set under the root names 8 to 15, with the reason of every refusal (wrong tag, no mask, limit), repeats, and every acceptance with its material and confirmation frame. The report gives no access to the receiver's store: states, counters, stored masks and decisions under child names are not in it, though the accepted material contains the derived child masks. The same event of four conditions is at most `8 / 2^64` for every fixed check limit, counting mode and starting counter, also when the second segment passes frames of either sending (`pilot3_views`); a strategy that reads only the acceptances at 8 gives back the event of the previous row (`old_event`). The proof first compares a limit with no limit for the same strategy, then, without a limit, computes the report from the inputs and the answers at 8 until another root accepts, an outcome already in the event. At a finite limit in loose counting a refusal code under a root can depend on an earlier child decision that the report does not contain (`indirect`); for one input, hash and counting mode, once the report at a limit differs from the one without a limit, the receiver at that limit accepts nothing more (`report_halts`); two hashes are not compared, and the cause of a difference is not shown. This bounds the reconstruction; it shows no leak of a key and proves nothing about which codes a device should expose. Three and eight sendings (the last two rows), a value chosen after the report, child names, secrecy, availability, delivery of confirmations and whole sessions are outside. | `8 / 2^64` (this event, any fixed limit, every root decision) |
| `StrictReport.from_bytes`, `StrictReport.refusal_codes`, `StrictReport.same_report`, `StrictReport.loose_differs` | In strict counting the reference receiver's root report follows from the input and the root acceptances. From an empty buffer with the eight root masks, for any input, hash, mask values, starting counter and check limit, no limit included: the ordered decisions under 8 to 15 are computed from the complete sets of the input, the starting counter, the limit and the eight lists of acceptances at the roots, and the final counter from the sets alone; the names and codes alone need only eight bits, "something was accepted under this root". In strict counting every set under a name below `2^31` costs a check until the limit, so the point where the limit is reached is computed from the input; before it the receiver decides as without a limit, from it on every root gets `limit`. In loose counting this fails (`loose_differs`: the same acceptances, different codes). Nothing is said about whether the eight bits or the accepted material are public, secret or visible on the network; the bench's default counting is unchanged. | reconstruction, no bound |
| `Boundaries.many`, `ThreeRoots.pilot3_three`, `ThreeRoots.safe`, `ThreeRoots.pilot3_flights_three` | Two results. For any finite number of points of adaptation, each choosing new bytes from its own memory, the bytes so far and all decision rows (states included), the acceptances under all names in order at a tighter limit are a prefix of those at a larger one, for one strategy, counting mode and starting state, even when the continuations differ (`many`); this compares runs and is no bound. Then three root sendings under 8, 9 and 10 with one secret uniform hash key, values fixed before the draw and two points of adaptation: the first segment depends on the tag of 8, the second on the tags of 8 and 9 and the report on the first segment, the third on the three tags, that report and the report on the first two segments. The event: at 8, 9 or 10 an acceptance other than Alice's result over the whole input; at 9 any acceptance on the first segment; at 10 any acceptance on the first two; any acceptance at 11 to 15. It is at most `8 / 2^64` for every fixed check limit, counting mode and starting counter: each sent root costs one term (a blind guess when its set came before its tag, a forgery otherwise) and each other root one guess. `pilot3_flights_three` applies it to three flights whose later segments may pass frames of the earlier sendings (`three_inputs`). Up to eight sendings in any fixed order: next row. A value chosen after a report, child names, secrecy, availability, delivery of confirmations and whole sessions are outside. | `8 / 2^64` (this event, three sendings, any fixed limit) |
| `Octet.pilot3_eight`, `Octet.pilot3_schedule`, `Octet.all_prefixes`, `Octet.pilot3_network`, `Octet.three_count` | Eight root sendings with seven points of adaptation. Alice sends under the roots of an order fixed before the draw, each root at most once, with values fixed before the draw; one secret uniform hash key and the eight root masks are drawn independently and uniformly. Stage `n` releases the tag of the `n`-th root of the order, and the strategy appends any envelopes chosen from the released tags, the input so far and every earlier report (each root decision with the reason of a refusal, the accepted material and the confirmation frame, from an empty buffer at the limit of the run). A slot without a root adds a point of adaptation and releases nothing; a root missing from the order is never released. The event: some root accepts anything on the input made before the release of its tag, or anything other than exactly Alice's result over the whole input; any acceptance under a missing root counts. It is at most `8 / 2^64 = 2^-61` for every schedule and every fixed check limit, counting mode and starting counter: each root costs one term (a blind guess when its set came before its tag, a forgery otherwise), no root is charged twice, and a tag not yet released changes nothing before its release (`no_lookahead`). For the same strategy, no event without a limit is equivalent to safety at every fixed limit, every boundary and every prefix of the input (`all_prefixes`). The experiment of the previous row is the order 8, 9, 10, with an equal count (`three_count`); `pilot3_network` applies the bound to flights whose later stages may pass frames of any released sending. Values or an order chosen after a report, a limit changed within a run, child decisions and child names, secrecy, availability, delivery of confirmations and whole sessions are outside. | `8 / 2^64` (this event, eight sendings in any fixed order, any fixed limit) |

The results about the controller have their own scale and are not of the `2^(w+1)` form above (names relative to
`Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch`):

| Theorem | Meaning in plain words | Bound |
| --- | --- | --- |
| `fixture_all`, `fixture_link` | Four epochs of the translated controller under the fixed client of `Online.lean`: for every key and random tape, `check` passes at every epoch boundary (no refused round, no alarm), the run finishes, every test of the network log of route `false` has the value of the real side of `byteMachine`, and the issued identifiers are distinct. | pointwise equality, no bound |
| `fixture_bound`, `fixture_four_epochs`, `fixture_slack_small` | The same client: the probability that a test accepts the network log of the controller and the probability for the ideal side of `byteMachine`, over a uniform seed and tape. Two compositions, through `four_epochs` and through `online_privacy`. | `H ≤ I + ε`, `I ≤ H + 2ε`, `2ε < 2^-121` |
| `fixtureN_all`, `fixtureN_link`, `fixtureN_bound`, `epoch_slack_small` | The same results for a pair provisioned with session cap `n` and a client that runs all `n` epochs, for every admissible `n` (`Adm n`: from 1 to `439208192231179800`, so that every request serial stays below `2^63`). One proof, through `online_privacy`. | pointwise equality; `H ≤ I + ε_n`, `I ≤ H + 2ε_n`, `2ε_n < n · 2^-123` |
| `BCRun.Final.pointwise`, `score_eq`, `bound` | The same client on the captured bytecode of the controller: on every key and tape its network log is the one of the real side of `byteMachine`, and the bound of `fixtureN_bound` holds with the same terms. | that of `fixtureN_bound` |

`γ` is the coefficient of the added term `γ/2^(w+1)` for a receipt named before its issue; it
satisfies `2·a·2^(w+1) ≤ γ·2^κ`, where `a` bounds the number of guesses and the receipt mask has
`κ` bits (`γ = 1` for `a = 8`, `κ = 192`, 64-bit tags). Each row has
further hypotheses that are part of the Lean statement; [SOUNDNESS.md](SOUNDNESS.md), section 3,
lists them.

## Threat model and assumptions

Two devices share a preloaded secret: two hash keys and `p` round masks, uniform and unknown to
the adversary. The sender splits each fresh round value into `m + 1` XOR shares, with the round
tag split the same way, one share per route; a round yields a one-time data key, a confirmation
string and two new masks. The adversary is computationally unbounded and is any finite strategy
tree. It reads at most `m` of the `m + 1` routes of each attempt, at the moment the attempt is
sent; it delivers attempts in any order or never, shifts or replaces any route's packet at
delivery, injects rounds of its own, brings answers to the sender early or late, restarts either
device between steps, and holds the data channel entirely: it sees every data frame and
delivers, drops, reorders or repeats any of them. Data steps cost no budget.

Not theorems, but conditions on the site: which routes can be observed together; a source of
uniform independent secret randomness; one-time use of masks and keys on the device (no restored
or cloned store); strict counting on the device, which is what ties `r` and `q` to provisioned
limits. Section 4 of [SOUNDNESS.md](SOUNDNESS.md) lists these and what the strategy types forbid
the adversary without saying so in a hypothesis.

## What is not claimed

There is no proof about CPython, SQLite or JavaScript themselves. The theorems of
[SOUNDNESS §3.32](SOUNDNESS.md#332-the-captured-bytecode-over-whole-histories) are about captured code
objects on a machine and with primitives defined in Lean. That CPython 3.13.14, SQLite and the file
system behave like these definitions is tested on random and chosen runs, not proved, and another
version of the interpreter has other code objects. The results of
[SOUNDNESS §3.28](SOUNDNESS.md#328-four-epochs-of-the-fixed-client) and [§3.29](SOUNDNESS.md#329-any-admissible-number-of-epochs-of-the-fixed-client)
are about the Lean translation of the controller with the Lean byte functions, for one fixed
client without storage faults and with one fixed sequence of identifier tokens, over a number
of epochs fixed at provisioning; they do not
cover other clients, an adversary that controls delivery, or restarts, and
that CPython, SQLite and the operating system behave as the translation assumes is the trust base
of section 3.27. The build checks six
Python expressions and the statement sequence of Controller.release against
[restricted semantics](pilot/CONFORMANCE.md). The release proof assumes contracts
for its callees and covers decoded slot IDs and the site projection. The Lean
reference receiver is proved to compute the
frame parsing, the assembly and the local decision of the model; its durable writes are not.
For an adversary that acts on envelopes without changing a header it has not read and without
overwriting part of an unread share, the receiver's first decision on the name of an attempt
agrees with the game's local `land` calculation with edits chosen from what the adversary
read, while the name is eligible and the check budget lasts. For the first attempt of a
session, with the branch without delivery ending the plan, the game takes that step exactly
when the receiver has a full set of frames under the attempt's name, and Bob's masks agree on
both sides after two such attempts at different roots, one after the other, with no check limit
and no other window in between; that plan ends with a terminal `quiet` when nothing is
delivered. A second plan puts the game's own sending for one window: after the first root
attempt starts, assume an empty initial buffer, no check limit and two successive decisions,
first on another name and then on the target. If the first set is accepted, the game stops
with the forgery flag set. Otherwise the receiver's target decision agrees with `land` and
Bob's masks agree after that step. For any number of own windows before the decision on the
target, the receiver's windows are a scan of the parsed frames whose names and foreign sets the
adversary can compute, though not Bob's decisions on them. Against one plan of the game with a
budget fixed before the view, an accepted foreign set gives the count of a stop at the forged
state, and otherwise the masks agree after the own sendings and after the target lands. A shorter
plan with a `start`, at most seven own sendings (the first at each other root place) and one step
for `land` reaches the same first passing sending, ledger and pool. That a whole
execution of the devices
is one run of a plan of the game (several other windows, confirmations, restarts, the
check limit), so that the game's bounds hold for the device's executions directly, is not
proved. Two events of the reference receiver are bounded for the first root attempt of
`IC-PILOT-3`, with any check limit fixed in advance and a strategy that does not adapt to the
receiver's answers: an acceptance under another name before the first target decision (at most
`7 / 2^64`), material other than Alice's accepted at that decision (at most `1 / 2^64`, with a
secret uniform hash key), and either of them (at most `8 / 2^64`). Separately, for two root
attempts 8 and 9 with one secret uniform hash key, no check limit and one point where the strategy
learns the receiver's answers at 8, an event made of four conditions on the receiver's output is
at most `8 / 2^64`, also with any check limit fixed in advance, where a smaller limit never
raises the count of that event for the same strategy, and also when the strategy learns every
root decision on the first segment with the reasons of refusals; a similar event of three root
sendings 8, 9 and 10 with two such points of feedback is at most `8 / 2^64` as well, and so is
an event of up to eight root sendings in any order fixed in advance with seven points of
feedback, which contains the three-sending one. Equal numbers do not make the other experiments
one, and nothing follows for a whole session of any length, values chosen after feedback, child
rounds, feedback from states or child decisions, availability, or secrecy. The
receiver's agreement with the Python receiver is tested, not proved. No chain theorem has a ready form for a profile; the numbers are
added per session. For chains, the comparison world for supplied keys is an average, not an
explicit game, and whether an explicit game exists for the comparison with values without
tickets is open. Timing, frame sizes, availability, keys at rest, side channels and the
behaviour of the devices after a stopping event are outside the model. The bounds are sums and
are not claimed to be tight. [SOUNDNESS.md](SOUNDNESS.md), section 5, has the full list.

## The results in detail

Machine-checked proofs, in Lean 4, about a protocol by which two devices agree on one-time keys
over several routes and use them to send data, with information-theoretic bounds that hold against
a computationally unbounded adversary under the assumptions of the model: the devices share a
preloaded secret; their secret randomness is uniform, independent and unknown to the adversary; in
every attempt at least one of the `m + 1` routes is not observed; and the adversary is limited to
the moves and budgets of the game
([threat model](#threat-model-and-assumptions)). The repository contains the Lean development (679
modules and an axiom audit, Lean 4.36.0, no Mathlib), a byte-level specification of the wire
profiles, a reference bench in Python with a second implementation in JavaScript, and test vectors
generated from the Lean definitions. All bounds are stated as exact inequalities between counts
over finite lists of equiprobable outcomes; they refer to the model described in
[SOUNDNESS.md](SOUNDNESS.md), not to the code of the bench.

The bytecode result runs the captured code of the shipped controller. `scripts/bytecode_dump.py` writes
the code objects of CPython 3.13.14 for the 81 functions of the managed profile 6, and for the
wrapper of `_guard`, as Lean data, and a machine in Lean executes them (`proofs/PyBC/`,
`proofs/BCRun/`). For every list of commands, with failures of disk operations and lost processes,
every command returns what the translated controller returns for the same commands and random
bytes and some decisions about failures, or raises with it, or loses its process with it, and the
files agree (`BCRun.Final.history_sim`, `history_ends`). What was shown is a history of the
specification (`all_histories`). Without failures, and under conditions on the sizes of numbers
and byte strings, both show the same results and end with related stores (`history_counted`; one
decision about a change count is fixed there for some `settle` commands). For the fixed client of
`n` epochs described below the conditions are proved, and the bound given there holds for the run
of the bytecode (`bound`). No theorem has the correctness of the machine or of a function as a
hypothesis. Trusted, and tested beside CPython only: that the machine executes an instruction as
the interpreter does; what each primitive does, which includes SQLite, the file system, the hash
functions and 36 helper functions of the package; and the dispatcher that makes the Python calls.
The theorems do not compare the class of an exception.
[SOUNDNESS §3.32](SOUNDNESS.md#332-the-captured-bytecode-over-whole-histories) and
[the account of every function and primitive](docs/BYTECODE_ACCOUNT.md) give the scope.

An earlier result joins the shipped controller and the games for one fixed client. The
controller of the registered managed profile 6, translated statement by statement into Lean
(`proofs/HostSource.lean`), is run over four epochs by a fixed sequence of 92 commands from a
uniform 2272-byte seed and uniform random words. On every seed and tape the run finishes and
agrees with the real side of the game `byteMachine` on every test of what an observer of one
route sees: that route's frames, the answers and the published documents (`fixture_link`). For
every such test, the probability that it accepts the run differs from the probability for the
ideal side of the game by at most `2ε < 2^-121`, where
`ε = 4 (13/2^128 + 6/2^8704 + 8/2^512)` (`fixture_bound`, `fixture_four_epochs`,
`fixture_slack_small`). The client, its schedule of delivery, the observed route, the
identifier tokens and the absence of storage faults are fixed. The statement is about the Lean translation and the Lean
byte functions, not about CPython or SQLite, and the bound compares two experiments; it is not
the probability that a device or a key is compromised. The proofs are in `proofs/Fixture/`;
[SOUNDNESS §3.28](SOUNDNESS.md#328-four-epochs-of-the-fixed-client) states the result and its
scope. [SOUNDNESS §3.29](SOUNDNESS.md#329-any-admissible-number-of-epochs-of-the-fixed-client) states it for a pair provisioned with
any admissible session cap `n`, from 1 to about `4.4 · 10^17`: the client then runs `n`
epochs, and the bound is `2ε_n < n · 2^-123` with `ε_n = n (13/2^128 + 6/2^8704 + 8/2^512)`
(`fixtureN_all`, `fixtureN_link`, `fixtureN_bound`, `epoch_slack_small`; proofs in
`proofs/Fixture/N*.lean`).

These results are about the Lean translation of the controller. All 81 translated
functions are dumped from their parsed Python bodies, and 80 of them (all but
`Controller.release`) have a theorem against the translated program in a Lean model of the
Python subset, some under a condition on the store or the arguments, `Controller.release` a composed
one; both sides use the same hand-written leaves. The model has no exception
types: its `except Exception` catches every exception. The call trees of provisioning,
construction and all eleven commands are composed, and in every world that the controller
reaches they agree with the translation with no condition on the world (`controller_*_reachable`;
the theorems of `revoke`, `offer`, `release`, `rotate`, construction and provisioning hold from
every world).
`python_every_history` carries `every_history` (section 3.27 of SOUNDNESS) to this model, for a
registry other than `None` and `1 ≤ label + sessions`. Over any list of these commands,
`provision_pair` and the controller run on the model return the Python values of the shown part
of one history of the specification, and the files represent its state. That list has no
`release`, `offer` or `rotate`, and no `settle` whose position has no Python value.
`Python.Joined` covers all eleven commands: closing ends the process without a call, every
other command is one call of its entry in the program (the dumped trees, five of them behind the
hand-written wrapper of `_guard`). `Joined.all_histories` (whole histories) and
`Joined.experiment_eq` (the interactive experiment) assume a registry other than `None` and
`1 ≤ label + sessions`; `Joined.pointwise` and `Joined.bound`, for the fixed client of `n` epochs,
assume such a registry and an admissible `n`.
A `settle` position with no Python value is represented there by the placeholder of another
value. Correspondence with CPython, the concrete effects of the leaves
and the hand-written renderings of `_guard` and of one test of `witness` remain trusted in these
theorems; section
3.31 of SOUNDNESS lists every trusted part. The proofs are
in `proofs/Python/`, and
[SOUNDNESS §3.30](SOUNDNESS.md#330-the-python-controller-against-its-translation-the-call-tree-of-controllerstart)
and [§3.31](SOUNDNESS.md#331-the-python-controller-over-whole-histories) state the results, their
trusted base and what they do not cover.

One result about the executable reference receiver concerns a full reserve of eight
root sendings (`Octet.pilot3_eight`). Assume one secret uniform hash key and eight independent
uniform 64-bit root masks, values and an order of sendings fixed before the draw, and a strategy
that adapts at seven points to every earlier root report, refusal reasons and accepted material
included. Then the probability that some root accepts anything before its tag is released, or
anything other than Alice's exact result, is at most `2^-61`. This holds for `IC-PILOT-3` at
every fixed check limit and in both counting modes, against a computationally unbounded
adversary. It says nothing about child rounds, secrecy, availability or whole sessions.

For a two-route evaluation with 128-bit fields, see [IC Core](pilot/CORE.md). The
[online source game](SOUNDNESS.md#321-sequential-renewal-delayed-confirmations-and-online-key-material)
allows later steps to depend on accepted material. It has stricter scheduling assumptions
than the root-stream result above. The batch interface runs on disposable local stores.

## Repository layout

| Path | Content |
| --- | --- |
| `proofs/` | The Lean development includes 679 modules and `Audit.lean`. See SOUNDNESS for assumptions and scope. |
| `proofs/Audit.lean` | Axiom audit over all project declarations. |
| `proofs/Refresh.lean` through `proofs/SplitTapeLaw.lean` | Sequential renewal, delayed first confirmations and terminal key issue. See SOUNDNESS section 3.21. |
| `proofs/LivePolicy.lean` through `proofs/LiveUse.lean` | Online feedback, real and randomized source games, two-route sampling and the grant example. |
| `proofs/Onward.lean` through `proofs/OnwardWire.lean` | The game continued after a missing receiver mask: unsolicited checks, `noMask` answers, online replacement and honest sampling. See SOUNDNESS section 3.22. |
| `proofs/Admission.lean`, `CommonTrace.lean`, `Redraw.lean` | The pool checks in the reference game, agreement on shared byte traces, and a direct fresh-block experiment with feedback. See [SOUNDNESS §3.23](SOUNDNESS.md#323-direct-replacement-and-shared-traces). |
| `proofs/LifetimeWire.lean` and its imports | Profile 6, permanent losses and any finite number of sessions with three private opening slots and a synchronized handoff. [Scope and bound](SOUNDNESS.md#324-lost-slots-and-rotation). |
| `proofs/Certified.lean`, `ControlBytes.lean` and their imports | [Named reserve and single-carrier transition](SOUNDNESS.md#325-control-sessions-with-documents). The bound excludes application grants and the terminal application session. |
| `proofs/StreamLifetime.lean`, `StreamBridge.lean`, `StreamFence.lean` and their imports | [Streaming issuance and rotation](SOUNDNESS.md#326-streaming-issuance-and-rotation) in one model including the last epoch. [Trusted local request interface](pilot/STREAM.md). No network grants. |
| `pilot/lifetime.py` | Integer planning for this model. See [the optional reserved mode](pilot/CORE.md#rotation-first-evaluation). |
| `pilot/core.py`, `pilot/benchmark_core.py` | Dedicated batch interface, local sizing, rotation and measurement. |
| `proofs/HostRuntime.lean` through `proofs/HostClaims.lean`, `proofs/HostSource.lean` | The shipped controller against a specification of the pair: the translated source, the fault model of the storage, and `every_history` with its consequences. See [SOUNDNESS §3.27](SOUNDNESS.md#327-the-program-of-the-controller-against-the-specification). |
| `proofs/HostTicket.lean`, `scripts/check_ticket.py` | The test of the ticket text in `take_over`: the expected ticket of profile 6 always passes it, and the only reasons for which the checking transaction refuses; a comparison of the test with the condition of the source run by CPython. |
| `proofs/HostChance.lean` | One fixed causal participant of the environment, every run under it an admissible execution, and the premises that are still missing between that run and the probabilistic experiment for a general participant. |
| `proofs/HostWidth.lean`, `proofs/HostSizes.lean` | The widths of the key material in every world that the translated controller reaches (`history_sized`), kept by every function in every outcome; a sample of a wrong width is refused (`pair_sample`, `start_sample`) |
| `proofs/HostGame.lean` through `proofs/Registry.lean` (`HostGame`, `JournalGame`, `Dispatcher`, `Online`, `Six`, `Launch`, `Registry`) | The byte-level game `byteMachine`, executions of the translated controller under a dispatcher that observes one route, the host score, `online_privacy`, `check`, `to_experiment`, `four_epochs` and the fixed client. [SOUNDNESS §3.28](SOUNDNESS.md#328-four-epochs-of-the-fixed-client). |
| `proofs/Fixture.lean`, `proofs/Fixture/` | The proofs for the fixed client: one step lemma per command of the four epochs, the game side, the simulation, `fixture_all`, `fixture_bound`, `fixture_four_epochs`, `fixture_link`, the numbers of the bound (`Fixture/Numbers.lean`) and their exact statements (`Fixture/Status.lean`). The files `Fixture/N*.lean` state the same for any admissible session cap, with one set of step lemmas for a symbolic epoch, derived by a script that is not in the repository. `Fixture/NStatus.lean` compares `fixtureN_all` and `fixtureN_bound` at `n = 4` with the four-epoch results. The step lemma files were produced mechanically; Lean checks every proof. |
| `scripts/host_ast.py`, `scripts/host_table.py`, `scripts/host_lifecycle.py` | The translator from the Python syntax tree to `proofs/HostSource.lean`, the hand-written meanings of the leaves and the locked texts. |
| `proofs/Python.lean`, `proofs/Python/`, `scripts/python_dump.py` | A Lean semantics of the Python subset; the syntax of the 81 translated functions as CPython parses it (written by the script and compared with the sources by the check, which also checks the profile of the stores and the two receipt states); a theorem against the translation for 80 of them and a composed one for `Controller.release`; composed theorems for the call trees of provisioning, construction and all eleven commands (those of `rotate`, `offer` and `release` in `proofs/Python/CommandTrees.lean`); bounds on the counters in every reached world; `python_every_history` over whole histories of eight commands; and the joined history of all eleven commands (`proofs/Python/Joined/`). `scripts/source_bindings.py` writes the table of calls from the parameter lists of the sources (`SourceBindings.lean`, `program_eq`), `SourceRun.lean` states the joined results for that table, `SourceContext.lean` treats the `with` protocol of `Core`, `Supported.lean` states that, for a registry other than `None` and `1 ≤ label + sessions`, no run of a command after any history ends at a place that the semantics marks as outside the model (`bad`); what hand-written leaves do is not covered; and `scripts/check_bindings.py` compares the signatures with those of the loaded modules. [SOUNDNESS §3.30](SOUNDNESS.md#330-the-python-controller-against-its-translation-the-call-tree-of-controllerstart), [§3.31](SOUNDNESS.md#331-the-python-controller-over-whole-histories). |
| `proofs/PyBC.lean`, `proofs/PyBC/`, `scripts/bytecode_dump.py` | A machine for the bytecode of CPython 3.13.14; the code objects of the 81 functions, of the 28 nested in them and of the wrapper of `_guard`, and the constants that they read, written by the script and compared with the interpreter by the check; a certificate checker, proved sound, by which each code object does what the parsed text does. |
| `proofs/BCRun.lean`, `proofs/BCRun/` | The primitives of that machine, the runs of commands and histories, theorems about each captured function (`Raw/`), and the results over whole histories (`Final/`). [SOUNDNESS §3.32](SOUNDNESS.md#332-the-captured-bytecode-over-whole-histories). |
| `docs/BYTECODE_ACCOUNT.md`, `scripts/bytecode_account.py` | How every function, nested code object, wrapper, primitive and SQL statement is accounted for, what is trusted about it, and how often the runs beside CPython have used it. The script writes the document and refuses a function or primitive without a row. |
| `pilot/check_bytecode.py`, `pilot/bytecode_faults.py`, `pilot/ByteRun.lean`, `scripts/check_mutations.py` | The same commands on the controller in CPython and on its code objects in Lean, with and without failures and lost processes; control mutations that the runs or the proofs must notice. |
| `pilot/HostRun.lean`, `pilot/check_host.py` | The translated controller executed with the profile-6 byte functions, beside the Python controller on the same scripts. |
| `proofs/Attempt.lean` | The first attempts of a session against a plan of the game: the place and the name kept apart, the branch on a full set of frames computed from what the adversary reads, Bob's masks on both sides for the first attempts. |
| `proofs/Stray.lean` | One window of the adversary's own frames before the first decision on the target attempt: the name of the first window from what the adversary reads, the game's own sending at the window's place or no step, Bob's masks on both sides, the stop of the game when the receiver accepts. |
| `proofs/Trace.lean` | The windows of the reference receiver as a scan of the parsed frames, for any number of windows: kept frames, consumed and remaining inputs, the names and foreign sets computable from what the adversary sent, the windows before the decision on the target. |
| `proofs/Foreign.lean` | The adversary's own windows before the first decision on the target against one plan of the game: the foreign sets from what the adversary sent, a budget fixed before the view, the game's own sendings, the stop at an accepted set, Bob's masks on both sides. |
| `proofs/FirstSeen.lean` | The shorter plan for the same windows: the first own sending at each of the seven other root places, the same first passing sending, ledger and pool as the full plan, the same count from the start with closed continuations, the receiver's first accepted set and Bob's masks. |
| `proofs/ForeignBound.lean` | A bound on one event of the reference receiver: an acceptance under another name before the first target decision, through the game (`48 / 2^64`) and directly from the independent masks of the other root places (`7 / 2^64`), with examples of the event's boundary. |
| `proofs/TargetBound.lean` | Material other than Alice's accepted at the first target decision (`1 / 2^64`) and the union with the event of `ForeignBound` (`8 / 2^64`) for any check limit; the reference hash is exact XOR-universal over uniform 1,064-byte keys; examples of the events' boundaries. |
| `proofs/RootPair.lean` | Two root attempts with one hash key in one stream of two segments, the second chosen from the receiver's answers at 8: the acceptances at a root decided by its first complete set, the simulation of the answer until a change is accepted, one term for name 9, the bound `8 / 2^64` for `IC-PILOT-3`, the link to flights, and examples of the event's boundaries. |
| `proofs/PairLimit.lean` | The two-root experiment with any fixed check limit: the comparison of two ordered limits for one strategy even when the continuations differ, the bound `8 / 2^64` for `IC-PILOT-3`, a wrapper whose second segment may pass frames of either sending, and examples of different continuations, counting modes and a limit reached at the start. |
| `proofs/RootFeedback.lean` | The two-root experiment with the report of every root decision as feedback: the report reconstructed without a limit, the reduction to one strategy of `RootPair`, limits compared before the reconstruction, the bound `8 / 2^64` for `IC-PILOT-3`, the old experiment as a special case, and examples of refusal codes that steer the continuation or depend on a child decision at a finite limit. |
| `proofs/StrictReport.lean` | In strict counting, the root report computed from the input, the limit, the starting counter and the root acceptances, the codes from eight bits, and a counterexample for loose counting. |
| `proofs/Boundaries.lean` | Limits compared across any finite number of points of adaptation, for the order of all acceptances; the plan and the event of three root sendings with two points of adaptation, and examples. |
| `proofs/TripleBound.lean` | The bound `8 / 2^64` for three root sendings: the reports simulated from public tags, one term per root, the masks of the other sent roots replaced by their tags, any fixed limit, and three flights whose later segments may pass earlier frames. |
| `proofs/Octet.lean` | The bound `8 / 2^64` for up to eight root sendings in any fixed order with seven points of adaptation: tags released by stage, reports simulated from the released tags, one term per root, the masks of the other roots replaced by their tags, every fixed limit and every prefix, the three-sending experiment as a case, and flights that may pass earlier frames at any later stage. |
| `proofs/Landing.lean` | The receiver and the local computation of the step `land`: the adversary at the level of envelopes, the edits chosen from what it reads, the stream of windows the bench runs. |
| `proofs/Receiver.lean` | The executable reference receiver and the proofs of what it computes, from envelope bytes to Bob's decision. |
| `pilot/SPEC.md` | Byte-level device specification of `IC-PILOT-3` and of the profiles `IC-PILOT-4` (two routes) and `IC-PILOT-5` (128-bit tags), plus `IC-PILOT-6` (both). |
| `pilot/TRANSITIONS.md` | Every step of the game and every device action, classified as theorem, engineering rule with a test, or open. |
| `pilot/README.md` | How to run the bench; scenarios and measurements, including the yield of a key reserve by batch size and the wire volume without status frames. |
| `pilot/oem_pilot.py`, `pilot/link.py` | Reference endpoint and the two-process bench over three transports. |
| `pilot/independent/ic3.js` | Second implementation, written from `SPEC.md` and the vector files. |
| `pilot/Vectors.lean`, `pilot/vectors*.json` | Generator of reference bytes from the Lean definitions, and the stored vectors. |
| `pilot/test_pilot.py`, `pilot/test_link.py`, `pilot/test_interop.py` | Endpoint and vector tests, two-process scenarios, interoperability with the second implementation. |
| `pilot/Receiver.lean`, `pilot/test_receiver.py` | The bench entry that runs the reference receiver on envelope bytes, and a test that gives the same envelopes to it and to the Python receiver, and the full sets of the cases without a limit to the JavaScript implementation. |
| `scripts/check.sh` | The full check; `scripts/ExportArgs.lean` is its helper. |
| `lakefile.toml`, `lean-toolchain` | Build configuration; warnings are errors. |

## Reproducing the checks

Install Lean through [elan](https://github.com/leanprover/elan); `lean-toolchain` pins
`leanprover/lean4:v4.36.0`. Python 3.9 or later is needed for `check.sh`
(run with 3.13), 3.8 or later for the bench alone; Node.js only for
`pilot/test_interop.py`, which skips its cases without it and is not part of `check.sh`, and
for the JavaScript part of `pilot/test_receiver.py`, which is skipped without it. The last step of
`check.sh` needs CPython 3.13.14 exactly, because the captured code objects belong to that version.

```sh
lake build            # all modules, warnings as errors, then the axiom audit
bash scripts/check.sh # the full check
```

`scripts/check.sh` runs, in order: the build with warnings as errors; the axiom audit
(`proofs/Audit.lean`), which fails if any project declaration depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound`, so that `sorry` (as `sorryAx`) and `native_decide`
(as `Lean.ofReduceBool`) are rejected as well; an
independent re-check of every public theorem and its dependencies by the nanoda kernel, using
`leanexport` and `nanoda_bin` from the toolchain's `bin` directory (the script fails if one of the
main results of [sections 3.28](SOUNDNESS.md#328-four-epochs-of-the-fixed-client) and
[3.29](SOUNDNESS.md#329-any-admissible-number-of-epochs-of-the-fixed-client) is missing from
the exported names); the comparison of the bytes
generated by Lean with the stored vectors and with the Python code; the two-process scenarios;
the reference receiver against the Python receiver on the same envelopes (decisions,
confirmation frames, counter, names of masks and of partial sets; not the values of masks), followed by whole-batch API tests; and last the captured bytecode: its regeneration, the runs beside
CPython 3.13.14, the account and the control mutations.
To run the reference
receiver alone: `lake env lean --run pilot/Receiver.lean CASES.json` (the input format is in
the header of `pilot/Receiver.lean`).

On hosts without Bash, run `python -B scripts/check.py` for the same build, axiom audit,
independent checker, reference vectors and test suites.

The check counts only with exit code 0. Exit code 2 means that `nanoda_bin` or CPython 3.13.14 was not
found: a step was skipped and the check is incomplete. A complete run from an empty copy takes between
one and two hours on a desktop computer; one part of the independent
re-check needs 8 GB of free memory. The audit and
independent theorem counts are printed by the check. The bench includes 144 endpoint and
vector tests, 62 two-process tests, 26 reference-receiver tests, 15 whole-batch tests,
7 lifetime tests, 10 document and chain tests, 13 streaming tests, 11
management tests, 11 epoch tests, 19 publication tests and 4 tests of the call boundary. The build checks [generated decisions
and projected executions](pilot/CONFORMANCE.md) against Lean. For new isolated evaluations use [marker 4 with the local
controller](pilot/CONTROLLER.md). Marker 3 remains a legacy experiment.
Run the extended differential schedules separately as described there.

## Status

This is a research result. No external audit of the proofs, the model or the code has been
performed. The bench is an evaluation harness, not a product: it stores working keys as
ordinary database data, runs all routes on one computer, and its rules for durable one-time use,
counting and randomness are engineering rules with tests, not theorems.

## License

Source-available, for evaluation only; see [LICENSE](LICENSE). Any other use requires a written
agreement with UponCode.

## Contact

[uponcode.com](https://uponcode.com)

## Citation

```bibtex
@misc{uponcode2026multipath,
  author       = {UponCode},
  title        = {Multipath Secrecy: Machine-Checked Bounds for Key Agreement over Several Routes},
  year         = {2026},
  howpublished = {\url{https://github.com/UponCode/multipath-secrecy}},
  note         = {Lean 4 development, specification and reference bench}
}
```
