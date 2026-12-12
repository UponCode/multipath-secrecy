# Deployment assumptions: a template for a pair of gateways

This template is filled in together with the equipment manufacturer for one specific pair of
gateways. It turns the assumptions of the model into verifiable facts about an installation. The
theorems of the project speak about the model; only a filled-in profile speaks about a site. Until
the profile is filled in and signed by both sides, no promise of secrecy independent of the
adversary's computational power is given to a buyer.

## 1. What must be established

| No. | Assumption of the model | What to record about the site | How it is confirmed |
| --- | --- | --- | --- |
| 1 | In each attempt the adversary reads at most two routes of three | For each route: the operator, the physical medium, the nodes it passes through, who has administrative access to them. Common points: premises, cable runs, providers, management systems, traffic mirrors, packet logs | The customer's network diagram; written confirmation from the operators; inspection. Separately: who could later combine the records of all three routes of one attempt from the logs |
| 2 | The set of routes read in an attempt does not change after the attempt is sent | Whether one party can gain access to another route within the lifetime of frames in the network (queues, buffers, retransmission) | The maximum delivery time of a frame over each route; the retention period of frames in intermediate nodes |
| 3 | The shared secret is loaded in advance and known only to the two gateways | The method of preloading 2,160 bytes per device: who creates it, how it is carried, where the copy is destroyed | A procedure with two responsible persons; a preloading log |
| 4 | The randomness of the attempts is uniform, independent and secret | The source: type, certificate or test results, output rate. The need of the profile: 3,184 bytes per round, that is, per up to 1,018 bytes of file | The measured rate of the source against the need at the target load; behavior on failure of the source: stopping, not substitution by a pseudorandom stream |
| 5 | A mask and a data key are used at most once | The storage: the order of writing and of transmitting a frame on power failure; a counter that cannot be copied and restored together with the storage, and its link to each spend of a mask or key; what happens on cloning the device and on switching to a standby gateway; who is the single active owner of the session | Tests on the target storage: power cut at each point of the step; restoring an image taken between two spends; starting a clone; switching to the standby. The expected result is a refusal and a new session. The file anchor of the bench does not confirm this: it only shows the required logic |
| 6 | The indices `r` and `q` of the bounds are limited | The session limits `max_checks` and `max_answers` under strict counting (`--strict-count`): the device counts every complete set of round frames and every answer frame presented to it. The lifetime of a session, the order of replacing a session | A computation of the risk limit for the stated lifetime; a test of exhausting the limit; a check that the counter grows both on a set under a spent mask and on an answer that nobody waits for |
| 7 | The distinguisher has no access to the reports of the device | Who sees the gateway logs with file lengths and checksums; where they are sent | A list of recipients of the logs; the logging settings |
| 8 | The shape of the stream is open | What the customer considers acceptable to disclose: the number of blocks (the volume to within 1,018 bytes), the time and frequency of transmissions | The customer's written consent, or a requirement for traffic padding |
| 9 | On a route that the adversary does not read it may delay, drop, shift or replace a frame as a whole, but not change it partially | Whether a party or a means exists on the route that can change individual bits or fields of a frame without reading the rest: a radio channel with symbol substitution, an intermediate device that rewrites fields. Such a route counts as read and enters the count of row 1 | A description of the medium and of the intermediate nodes of each route; for radio channels, an assessment of substitution at the physical layer |

Row 9 is not a new assumption: in the game of the model an edit of a frame is a shift or a
replacement of the whole frame (`Veil.VPlan`; see SOUNDNESS.md). Partial overwrites of an
unread share are outside the model: the receiver's answer can then reveal information about
the original share. In the small example of `AuthRound.partial_overwrite_reveals_bit` (a
one-bit tag) a refusal shows that the overwritten bit differed, while an acceptance is
possible in both cases; those figures do not carry over to 64-bit tags. The condition does
not hold automatically for any kind of network. For every route, wired or radio, the site
documents how it rules out such edits and the transfer of unread shares between attempts.

## 2. The randomness budget

| Quantity | Value for `IC-PILOT-3` |
| --- | --- |
| Preloading per device | 2,160 bytes per session |
| Fresh randomness of the sender per round | 3,184 bytes |
| Payload of a round in `link.py` | up to 1,018 bytes of file |
| Random bytes per byte of file | at least 3.128 |
| Per 1 Mbit/s of payload | at least 3.128 Mbit/s of secret randomness, not counting repeated rounds |
| Per 100 Mbit/s of payload | at least 312.8 Mbit/s of secret randomness |
| Volume of one session with limits of `10^6` | at most 1,018,000,000 bytes of file, that is 0.9481 GiB: one confirmed round per block, no losses |
| Lifetime of a session at 100 Mbit/s | at most 81.44 s; per day at this load 1,061 sessions are needed, each with its own preloading |
| Bytes on the wire per byte of file | at least 4.226 over the three routes together, with the envelopes of the bench |

These numbers are printed by the command
`python -B pilot/link.py budget --payload-mbit 100 --max-checks 1000000 --max-answers 1000000`.
They show that the randomness source and the order of replacing sessions determine the
suitability of the profile for a customer no less than the risk numbers do: at a stream of
hundreds of megabits the source must supply three times as much, and a session lives minutes.
There are no measurements on the customer's equipment.

A call to the system generator does not by itself establish the required entropy. The site
profile records the measured rate of the source and what the gateway does when the source cannot
keep up: it waits.

## 3. Session limits and the risk limit

The estimates of the model are written through two indices of the adversary's strategy: `r`, the
attempts delivered to the receiver and the rounds composed by the adversary; `q`, the answers
brought to the sender before the receiver processes the attempt. The session limits bound these
indices only under strict counting: then `r ≤ max_checks` and `q ≤ max_answers`. Without strict
counting the device counts only the checks and comparisons it makes, and the numbers below refer
to the indices of the model, not to the configured limits; the report of the `provision` command
says so itself.

For one session of `IC-PILOT-3` and an adversary that in each attempt reads at most two routes of
three, the model gives three bounds:

| Event | Bound | At `r = q = 10^6` | Proved by |
| --- | --- | --- | --- |
| A wrong publication, a bad outcome, or a matching early answer | `(5r + q)/2^64 + r/2^8446` | at most `3.26·10^-13` | `Veil.toeplitz_veil` |
| Distinguishing two streams with the same number of blocks in a game that stops at a matching early answer and at an accepted round of the adversary | `(9r + q)/2^64` | at most `5.43·10^-13` | `Carry.toeplitz_fraction` |
| The same, when the game after these events continues with any bounded continuation | `(19r + 3q)/2^64` | at most `1.20·10^-12` | `Carry.pilot3_carry` |

The second and third bounds are a difference of the probabilities of one observable outcome in two
worlds, not the probability of "reading the file". The third holds for any bounded continuation
after the stop, that is, a function of the stopping step and of the state of the game before it;
that the behavior of the devices after the stop is written by such a function is not proved. The
steps before the stop are steps of the model. The observation of the model does not contain the
number of published records: it corresponds to a session without statuses (`--no-status`).

For `IC-PILOT-2`, in which the round tag is open before delivery, the model gives only the first
bound, and for a different adversary: one that does not see the attempt before its delivery. The
second and third bounds do not carry over to this profile.

The command `python -B pilot/link.py provision DIRECTORY --max-checks R --max-answers Q
--strict-count --no-status` prints the profile, the adversary model, all three bounds rounded up,
and whether the limits bind the indices. Over the service life of a product the risk limits of the
sessions add up. The site profile records `R`, `Q`, the number of sessions over the life, and the
total.

## 4. Behavior when a condition is lost

| Event | What the gateway does | What the operator does |
| --- | --- | --- |
| Two routes have merged at one observation point, or one route remains | Sends no new attempts | Restores the separation; does not replace the session if no frames went over the merged routes |
| Attempts have passed over the merged routes | The session is considered exposed from the first such attempt | A new session with fresh preloading; data transmitted after that moment are considered exposed |
| The randomness source cannot keep up or has failed | Waits | Replaces the source |
| The storage has returned to an earlier state, a second copy has appeared, or a switch to a standby has occurred | Refuses the step. On the bench the anchor file does this, and only while the anchor itself was not restored together with the storage; a product needs a hardware counter | A new session; the standby gateway gets its own session, not a copy |
| The anchor is unavailable or damaged | Does not open the storage | A new session |
| The limit `max_checks` or `max_answers` is reached | Refuses the step, exit code 3 | A new session |
| The receiver's answer has not arrived | Waits for the answer or begins an attempt under the next mask; a key without an answer is not used | Nothing |

## 5. What the profile does not cover

The time of transmissions and the traffic volume are visible to an observer. In a session with
statuses the number of published records is visible as well, and from it the record boundaries;
in a session without statuses the receiver does not report this number and the sender does not
learn of delivery. A receipt of publication is not authentic. What the devices do after a
matching early answer or an accepted round of the adversary is not described by the model. The
secrecy estimate of Section 3 holds for behavior that is written by a bounded continuation, a
function of the stopping step and of the state of the game before it; that the behavior of the
devices after the stop is written by such a function is not proved. These points are named in
SOUNDNESS.md and in `pilot/TRANSITIONS.md`.

Three extensions of the adversary are proved separately and together: it remembers what it read in
flight; it brings the sender an answer later, by what it has seen; it chooses the routes read in
an attempt by what it has already read when the attempt is sent. In the joint game there is one
number, the same as for the late answer; the numbers of the individual extensions are not added.
For a single step the joint estimate applies to two objects: the last session, and one rollover
step in which the device composes the blocks, given an estimate of the next stage. Its conditions: the number of
routes the adversary reads in an attempt is named before the first reading and is at most `m` of
`m + 1`; the strategy does not bring the assigned answer after any string under the same number,
right or wrong (`Joint.XTame`); what is counted after the stop is bounded and reads neither the
rest of the strategy nor the attempts in flight (`Routes.Flat`). The remaining conditions are
those of the same statements for the earlier games: the comparison of two worlds is for two
streams of the same shape; the rollover step is under the conditions of the earlier rollover
theorem on the strategy, the streams and the next stage (they are written out in full in
`Mark.wait_joint_made`).

For chains of any number of sessions of that game, each rollover with tickets the device composes
or with tickets that stand in the stream, the comparison of two worlds is proved along the whole
chain, in both directions (`JointChain.joint_sessions_both`), and so is the bad outcome
(`JointChain.joint_chain_bad`), under the conditions of each session. The supplied keys over a
chain are compared with the average over valid tuples of values (`JointChain.joint_spare_chain`).
Not proved: an explicit game with fresh strings for chains, and a profile-form theorem for chains.

## 6. Device events that are not among the steps of the model

The model admits these events only at a convenient moment, or does not describe them at all. For
each there is a rule of the specification (`pilot/SPEC.md`) and a test of the bench; on the target
hardware the manufacturer tests it. The theorems about the model do not replace these tests.

| Event | What the model admits | Specification rule | Bench test | What to test on the product |
| --- | --- | --- | --- | --- |
| The frames of an attempt arrive one at a time, the set is incomplete | An attempt is delivered in one step. Lemmas are proved about the assembly rule "the first frame in place" (`Frames.lean`) | Section 8, rule 4: the receiver makes a round step only on three frames of the right length with one name | `test_incomplete_round_expires_without_touching_the_store` | The retention time of an incomplete set; the memory for sets; two frames in one place |
| Power failure in the middle of a step | A restart falls into the gap between steps | Section 8, rules 1 and 5: the mask and the key are erased durably before the step has any external effect | `test_process_exit_before_and_after_commit`, `test_block_step_is_atomic_with_the_key`, `test_sender_restart_before_the_answer_loses_only_that_key`, `test_restart_while_the_attempt_is_in_flight` | A power failure at each write of the step on the target storage; the counter against restoring a state |
| A failure in the middle of a session rollover | The rollover is the payoff of a leaf, not a sequence of steps | Section 13.1: the new storage is written before the old one is fixed; repeating the command gives the same documents | `test_interrupted_rollover_is_finished_with_the_same_documents`, `test_staging_files_of_a_step_that_did_not_commit_are_deleted`, `test_a_sweep_that_is_interrupted_is_done_again` | The same on the target storage |
| The report of the key supply command is cut off after the step was committed | A supply is a step with a spare block; there is no delivery of the report to the consumer in the model | Section 13: the first byte of the report is written separately; after a failure on it no byte has left; after a later failure the delivery is unknown, no key of the step is used, and a diagnostic line names the identifiers to both sides; code 14 does not depend on the diagnostics | `test_a_report_cut_short_after_it_began_is_a_delivery_nobody_can_place`, `test_a_reader_that_takes_a_part_of_a_real_report_leaves_code_14`, `test_a_diagnostic_channel_that_fails_keeps_code_14`, `test_a_store_that_fails_in_an_unexpected_way_still_ends_with_code_14`, `test_a_file_for_the_other_side_that_cannot_be_closed_is_removed`, `test_code_0_says_the_report_was_written_not_that_it_was_read` | A cut of the channel to the encryptor at each byte of the report; a process killed between the step and the output; loss of the file for the other side; receipt of the keys by one side only |
| The key supply report is not received in full, the diagnostics are lost, the identifiers of the step are unknown | There is no delivery of the report to the consumer in the model | Section 13, "Which keys are used": a key is used only from a report parsed as one complete JSON document, after code 0 or 7, or after code 14 with the state `delivered_on_standard_output_only` read; the receiving side takes only the identifiers passed from such a step; the count of supplied keys shows spending, not delivery. A lost issue is repeated; a lost receipt is repeated with the same identifiers and grants. Every receipt ends the same way: the other side is told each request identifier whose key its own encryptor does not hold from a complete report; a named identifier is not requested again | A scripted reconciliation scenario of the bench; `test_an_interrupted_key_step_shows_in_the_count_of_released_keys` | The first acceptance scenario of the key interface: the steps of the example of Section 13 on two encryptors of the customer, with the report cut off and the diagnostics not saved; a receipt killed at start. For an encryptor that does not see return codes: reconciliation of the session keys by identifiers |
| The encryptor holds a complete report, the outcome of the call is unknown | There is no delivery of the report to the consumer in the model | Section 13, "Which keys are used" and "A second example": a key is admitted only if the outcome of the call is bound to the report; otherwise it is not used and is named to the other side; an inseparable group is excluded as a whole; reconciliation of lists is only over the admitted keys | A scripted admission scenario of the bench | How the integration binds the report to the return code: the operator passes the decision to the encryptor, or the encryptor sees the code itself |
| Two commands access one storage at the same time | The steps of the device go one at a time | Section 13, "One command at a time": a device step is one transaction, an earlier opening of the storage refuses at its next step; the order of whole commands is ensured by the integrator; the counts of the report and codes 2 and 14 of the supply command are reliable only when served in turn | `test_counts_of_a_report_are_its_own_when_the_store_is_served_in_turn`, `test_reopen_fences_old_handle_and_provision_never_overwrites` | One control process per storage, or a lock by the integrator; two simultaneous key requests, and a key request alongside a transmission, on the product |
| The sender works in a new session while the receiver is still in the old one | Such a move is possible only with a guessed receipt, and the leaf with it is counted as a bad outcome | Section 13.1: the sender's new storage is opened only on the receiver's receipt | `test_receipt_made_from_another_mask_does_not_open`, `test_receipt_compares_the_whole_new_secret`, `test_a_store_that_waits_for_a_receipt_of_an_earlier_kit_is_not_opened` | The new storage cannot be opened bypassing the receipt |
