import ForeignBound
import Transfer

set_option autoImplicit false

/-!
# Acceptance of other material under the target's name, and the joint bound (stage A3.2d)

This module bounds a second event of the reference receiver and the union of the two events.
`wrong` holds when the first completed decision under the target's name accepts material other
than Alice's. `breach` holds when `wrong` or `ForeignBound.foreignHit` holds. Both events are
defined on the output of the receiver's stream and on Alice's value; no game state enters them.

The setting: the first root attempt of a session, eight shared masks and the round hash key drawn
independently and uniformly, an empty initial buffer, a label of 8 bytes, at most 256 routes, a
place and a name bound by the dictionary, and a strategy `S` fixed before any secret is drawn that
chooses its whole list of moves from the view of this attempt. The check limit, the counting mode
and the starting counter are any, fixed before the draw. There is no adaptation to the receiver's
answers. Any routes may be read: neither bound needs an unread route.

## The round hash key of `IC-PILOT-3`

* `byteKeys n` — all byte strings of length `n`, each once (`byte_length`, `byte_support`,
  `byte_nodup`).
* `key_projection` — the key loader `keyBits` takes the leading bits of the key in the bit order of
  `Toeplitz.blist`; over `byteKeys n` its image is uniform over bit lists of the used length, each
  list taken `2^rest` times, where `rest` is the number of unused bits.
* `pilot3_two` — for the 1,064-byte key of `IC-PILOT-3`, 8,511 of the 8,512 bits are used, and
  every 8,511-bit list is taken by exactly two byte keys.
* `byte_xu`, `pilot3_xu` — the reference hash `pilot3Hash` is exact XOR-universal over a uniform
  1,064-byte key. This is a statement about a uniform draw of byte strings; whether a device's
  source of key bytes is uniform, independent and secret is not proved.

## The event `wrong`

`differs raw dec` holds when `dec` is an acceptance whose material differs from
`Pilot.derive raw` in any field: the chunk, the confirmation string or either child mask. The
confirmation frame (the bytes carried with the acceptance) is not compared (`ack_frame_ignored`).
`wrong wire raw rs` looks at the first completed decision under `wire` only (`wrong_iff_first`): a
rejection there ends the event as false (`reject_stops`), no such decision makes it false, and
earlier decisions under other names, accepted or not, are skipped.

## The reduction to one authenticated round

* `proposal` — with the value shares `P` and the tag-splitting masks `sm` fixed, the candidate
  value and tag that reach the receiver are a function of the honest tag only; the map has no
  input for the hash key or the mask.
* `abstractRound`, `changed_bound` — `AuthRound.forgery_bound` for a one-route attack that sees
  the honest tag and replaces the value and the tag with `proposal`. The routes of the device are
  simulated inside `proposal`, from the fixed `P` and `sm`; `forgery_bound` holds for every value
  and every attack, so an attack built from Alice's value is allowed. The one route of this attack
  is a step of the proof, not of the device.
* `land_changed` — on a flight, a differing answer of `land` is an accepted change of the value.
* `roots_step`, `roots_run` — a decision under a name other than the target's keeps the target's
  mask and keeps every name below 8 without a mask. An admitted parent has a number at least 8,
  so its children have numbers at least 16 and never replace a root mask at 8 … 15; this holds
  after an accepted foreign set too.
* `wrong_implies` — on the receiver's stream, `wrong` implies the accepted change of
  `changed_bound`, with no hypothesis on earlier acceptances or on the check limit.

## Counting

`countEvent ev` counts the outcomes with the event `ev` over the same draw as
`ForeignBound.hitMass`: hash keys, eight masks, value shares, tag-splitting masks. `one_slot`
takes the target's mask out of the eight. `missCount` counts the accepted changes.

* `target_bound` — for an exact XOR-universal hash over the key list:
  `2^t · countEvent wrong ≤ total`, a fraction at most `1 / 2^t` for a tag of `t` bits.
* `limit_seven` — the bound `7 / 2^t` of `ForeignBound.seven_bound` for any fixed check limit,
  counting mode and starting counter. `capped` — when the limited receiver accepts in a prefix,
  the receiver without the limit and the same counting mode accepts in it too (`exhausted`,
  `no_more`, `free_step`); `prefix_run` writes the event as a run over the foreign sets the moves
  determine. The inclusion goes one way.
* `union_le`, `joint_bound` — the indicator of the union is at most the sum of the indicators at
  every outcome, so `2^t · countEvent breach ≤ 8 · total`. The events may overlap; no
  independence is assumed (`both_events`).
* `pilot3_target`, `pilot3_joint` — for `IC-PILOT-3` (three routes, blocks of 1024 bytes, 64-bit
  tags, `pilot3Hash`, uniform 1,064-byte keys): fractions at most `1 / 2^64` and `8 / 2^64`;
  `pilot3_positive` — the denominator is positive.

The earlier bound `48 / 2^64` for `foreignHit` (`ForeignBound.toeplitz_transfer`) is another
bound for the same event and is not added to these.

## Examples

`honest_ok` (the honest attempt: no breach), `foreign_only` (a set of 10 accepted, the target
incomplete: `foreignHit` only), `target_wrong_only` (with the constant zero hash a shifted value
under the target's name passes: the hash key has to be drawn from a universal family),
`both_events`, `reject_stops` (the target rejected, then 10 accepted: neither event),
`modes_differ` (limit 1: with strict counting a set without a mask uses the check and the later
set of 10 is refused; without it the set of 10 is accepted), `child_only` (only the first child
mask differs: detected), `ack_frame_ignored`, `msb_first`, `drop_one_small`.

## What is not here

* Later windows, several attempts with one hash key, answers the strategy adapts to,
  confirmations delivered separately, restarts, stored state, and secrecy. Reading all routes is
  allowed for these two events only; secrecy under full reading does not follow.
* A bound conditioned on delivery, acceptance or any other event the adversary chooses.
* The device: the receiver run here is the Lean reference; the Python and JavaScript receivers
  are compared with it by tests only, and the bench does not print the full material, so `wrong`
  is not compared on the bench. That a device draws its masks and hash key independently and
  uniformly and keeps them from the adversary is an assumption.
-/

namespace Retry.TargetBound

open WC (Tape tapes words mass tag)
open Counting
open Multipath (combine observe)
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen Retry.ForeignBound
open AuthRound (ExactXU)

variable {d w m : Nat} {K : Type}

/-! ## The round hash key -/

/-- All byte strings of length `n`, from the bit strings of length `8 n`. -/
def byteKeys (n : Nat) : List Bytes := (words (8*n)).map (toBytes n)

/-- There are `2^(8 n)` byte keys of length `n`. -/
theorem byte_length (n : Nat) : (byteKeys n).length = 2^(8*n) := by
  rw [byteKeys, List.length_map, WC.words_length]

/-- `byteKeys n` holds exactly the byte strings of length `n`. -/
theorem byte_support (n : Nat) (bs : Bytes) : bs ∈ byteKeys n ↔ bs.length = n := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact toBytes_length n x
  · intro h
    exact List.mem_map.mpr ⟨ofBytes (8*n) bs, words_mem _, toBytes_ofBytes_of bs h rfl⟩

/-- No byte key appears twice in `byteKeys n`. -/
theorem byte_nodup (n : Nat) : (byteKeys n).Nodup := by
  unfold byteKeys List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (words_nodup _)
  intro x y hne h
  apply hne
  have e := congrArg (ofBytes (8*n)) h
  rwa [ofBytes_toBytes n x rfl, ofBytes_toBytes n y rfl] at e

/-- The loader `keyBits used` over uniform byte keys of length `n`, with `8 n = used + rest`:
every bit list of length `used` is taken `2^rest` times. -/
theorem key_projection (n used rest : Nat) (fit : 8*n = used + rest) (F : List Bool → Nat) :
    mass (byteKeys n) (fun bs => F (keyBits used bs)) =
      2^rest * mass (Toeplitz.lists used) F := by
  rw [byteKeys, mass_map]
  have bit : ∀ x : BitVec (8*n),
      keyBits used (toBytes n x) = (Toeplitz.blist x).take used := by
    intro x
    unfold keyBits
    rw [toBytes_length, ofBytes_toBytes n x rfl]
  simp only [bit]
  rw [Transfer.words_blist (8*n) (fun xs => F (xs.take used)), fit,
    Chain.lists_take used rest (fun xs _ => F xs)]
  simp only [mass_const, Toeplitz.lists_length, mass_scale_left]

/-- The Toeplitz hash keyed by the loader is exact XOR-universal over uniform byte keys, with
share `2^rest · 2^l`. -/
theorem byte_xu (n l t rest : Nat) (fit : 8*n = (l+t)+rest) :
    ExactXU (byteKeys n) (fun bs => Toeplitz.hash (n := l+1) t (keyBits (l+t) bs))
      (2^rest * 2^l) := by
  constructor
  · rw [byte_length, fit, Nat.pow_add, Nat.pow_add]; ac_rfl
  · intro a b ne delta
    unfold WC.diffCount
    rw [key_projection n _ rest fit (fun xs =>
      if Toeplitz.hash t xs b ^^^ Toeplitz.hash t xs a = delta then 1 else 0)]
    exact congrArg (2^rest * ·) ((Toeplitz.exact_xu t l).2 a b ne delta)

/-- **The reference hash of `IC-PILOT-3` is exact XOR-universal** over a uniform 1,064-byte key:
for two different round values and any difference of tags, the same number of keys,
`2 · 2^8447`, gives that difference. -/
theorem pilot3_xu : ExactXU (byteKeys 1064) pilot3Hash (2^1 * 2^8447) :=
  byte_xu 1064 8447 64 1 rfl

/-- Every 8,511-bit list is loaded from exactly two 1,064-byte keys: one key bit is unused. -/
theorem pilot3_two (xs : List Bool) (hl : xs.length = 8511) :
    mass (byteKeys 1064) (fun bs => if keyBits 8511 bs = xs then 1 else 0) = 2 := by
  have e := Toeplitz.lists_once xs
  rw [hl] at e
  rw [key_projection 1064 8511 1 rfl (fun l => if l = xs then 1 else 0), e]

/-- The list of byte keys is not empty. -/
theorem byte_positive (n : Nat) : 0 < (byteKeys n).length := by
  rw [byte_length]
  exact Nat.two_pow_pos _

/-! ## The event -/

/-- The comparison of a decision with Alice's material: an acceptance whose material differs
from `Pilot.derive raw` in any field (chunk, confirmation string, either child mask). The
confirmation frame carried with the acceptance is not compared. -/
def differs (raw : RawB d w) : Decision d w → Bool
  | .accepted mat _ => decide (mat ≠ Pilot.derive raw)
  | _ => false

/-- The first completed decision under `wire` accepts material other than Alice's. Decisions
under other names before it are skipped; without such a decision the event is false. -/
def wrong (wire : Nat) (raw : RawB d w) : List (Receiver.Result d w) → Bool
  | [] => false
  | r :: rs => match r.outcome with
    | .complete n dec => if n = wire then differs raw dec else wrong wire raw rs
    | .incomplete => wrong wire raw rs

/-- The union of the two events: an acceptance under another name before the first target
decision, or other material accepted at that decision. -/
def breach (wire : Nat) (raw : RawB d w) (rs : List (Receiver.Result d w)) : Bool :=
  foreignHit wire rs || wrong wire raw rs

/-- An acceptance is in `differs` exactly when its material differs from Alice's. -/
theorem differs_accepted (raw : RawB d w) (mat : Pilot.Material (8*d) (8*w) (8*w) (8*w))
    (ack : Bytes) : differs raw (.accepted mat ack) = true ↔ mat ≠ Pilot.derive raw := by
  simp [differs]

/-- Alice's material with any confirmation frame is not in `differs`. -/
theorem ack_frame_ignored (raw : RawB d w) (ack : Bytes) :
    differs raw (.accepted (Pilot.derive raw) ack) = false := by
  simp [differs]

/-- A difference in the first child mask alone is detected. -/
theorem child_mask_detected (raw : RawB d w) (mat : Pilot.Material (8*d) (8*w) (8*w) (8*w))
    (ack : Bytes) (h : mat.first ≠ (Pilot.derive raw).first) :
    differs raw (.accepted mat ack) = true :=
  (differs_accepted raw mat ack).mpr (fun e => h (congrArg Pilot.Material.first e))

/-- A difference in the second child mask alone is detected. -/
theorem second_mask_detected (raw : RawB d w) (mat : Pilot.Material (8*d) (8*w) (8*w) (8*w))
    (ack : Bytes) (h : mat.second ≠ (Pilot.derive raw).second) :
    differs raw (.accepted mat ack) = true :=
  (differs_accepted raw mat ack).mpr (fun e => h (congrArg Pilot.Material.second e))

/-- Windows without a completed decision under `wire` do not change `wrong`. -/
theorem wrong_append (wire : Nat) (raw : RawB d w) (pre post : List (Receiver.Result d w))
    (h : ∀ q ∈ pre, ∀ dec, q.outcome ≠ .complete wire dec) :
    wrong wire raw (pre ++ post) = wrong wire raw post := by
  induction pre with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append, wrong, ih (fun q hq => h q (.tail _ hq))]
    cases ho : r.outcome with
    | incomplete => rfl
    | complete n dec =>
      have ne : n ≠ wire := by intro hn; subst n; exact h r (.head _) dec ho
      simp [ne]

/-- `wrong` is the first completed decision under `wire`, an acceptance with material other
than Alice's. -/
theorem wrong_iff_first (wire : Nat) (raw : RawB d w) (rs : List (Receiver.Result d w)) :
    wrong wire raw rs = true ↔
      ∃ pre r post mat ack, rs = pre ++ r :: post ∧
        (∀ q ∈ pre, ∀ a, q.outcome ≠ .complete wire a) ∧
        r.outcome = .complete wire (.accepted mat ack) ∧ mat ≠ Pilot.derive raw := by
  constructor
  · intro h
    cases e : appears wire rs with
    | false =>
      have no := wrong_append wire raw rs [] (appears_false wire rs e)
      rw [List.append_nil] at no
      rw [no] at h
      cases h
    | true =>
      obtain ⟨pre,r,post,dec,hs,first,ho⟩ := Attempt.first_hit wire rs e
      rw [hs, wrong_append wire _ pre _ first, wrong, ho] at h
      simp only [ite_true] at h
      cases dec with
      | accepted mat ack => exact ⟨pre,r,post,mat,ack,hs,first,ho,of_decide_eq_true h⟩
      | _ => cases h
  · rintro ⟨pre,r,post,mat,ack,rfl,first,ho,ne⟩
    rw [wrong_append wire _ pre _ first, wrong, ho]
    simp [differs, ne]

/-! ## The reduction to one authenticated round -/

variable (hash : K → RawB d w → BitVec (8*w)) (k : K)
  (label : Bytes) (wire j : Nat) (S : View d w m → List (Move d w))
  (cfg : Config) (checks : Nat) (taps : Tape Bool (m+1))
  (P : Tape (BitVec (Wd d w)) (m+1)) (sm : Tape (BitVec (8*w)) m)

/-- With the value shares and the tag-splitting masks fixed, the value and the tag that reach the
receiver under the target's name, as a function of the honest tag. The map has no input for the
hash key or the mask. -/
def proposal (t : BitVec (8*w)) : RawB d w × BitVec (8*w) :=
  let ts := Multipath.split t sm
  let E := chooseEdits m label wire (S (observe taps P, observe taps ts))
  (combine (AuthRound.deliver E.1 P), combine (AuthRound.deliver E.2 ts))

/-- A one-route attack of `AuthRound` that sees the honest tag and replaces the value and the
tag with `G` of it. A step of the proof; the device keeps its `m + 1` routes. -/
def abstractRound {L t : Nat} (G : BitVec t → BitVec L × BitVec t) : AuthRound.Attack L 0 t :=
  ⟨.cons false .nil, fun _ a => (.cons (.overwrite (G a).1) .nil, (G a).2)⟩

/-- With hash `H` and mask `a`, the pair `G` makes from the honest tag passes the check and
carries a value other than `raw`. -/
def changed {L t : Nat} (H : BitVec L → BitVec t) (G : BitVec t → BitVec L × BitVec t)
    (raw : BitVec L) (a : BitVec t) : Bool :=
  let y := G (tag H a raw)
  decide (tag H a y.1 = y.2 ∧ y.1 ≠ raw)

/-- `AuthRound.forgery_bound` for `abstractRound G`: over an exact XOR-universal key list and a
uniform mask, the fraction of accepted changes is at most `1 / 2^t`, for every value `raw`. -/
theorem changed_bound {L t share : Nat} {keys : List K} {H : K → BitVec L → BitVec t}
    (xu : ExactXU keys H share) (G : BitVec t → BitVec L × BitVec t) (raw : BitVec L) :
    2^t * mass keys (fun k => mass (words t) (fun a =>
      if changed (H k) G raw a then 1 else 0)) ≤ keys.length * 2^t := by
  have h := AuthRound.forgery_bound xu (abstractRound G) raw .nil
  have zero : ∀ x : BitVec L, x ^^^ 0 = x := fun _ => BitVec.xor_zero
  simpa only [AuthRound.forgeries, AuthRound.accepted, AuthRound.bobKey, AuthRound.received,
    abstractRound, Multipath.split, Multipath.snoc, AuthRound.deliver, AuthRound.Edit.apply,
    combine, zero, changed, decide_eq_true_eq] using h

/-- On a flight, an answer of `land` under the target's name that differs from Alice's material
is an accepted change of the value by `proposal`. -/
theorem land_changed (a : BitVec (8*w)) :
    let f := flightOf hash k a taps P sm
    let E := chooseEdits m label wire (S (viewOf f))
    differs (combine P) (landAnswer hash k (some a) f E.1 E.2 wire) = true →
    changed (hash k) (proposal label wire S taps P sm) (combine P) a = true := by
  intro f E
  let y := proposal label wire S taps P sm (tag (hash k) a (combine P))
  have eq : Veil.vAcc hash k (some a) f E.1 E.2 = decide (tag (hash k) a y.1 = y.2) := rfl
  have raw : combine (AuthRound.deliver E.1 f.packets) = y.1 := rfl
  simp only [landAnswer, Veil.vReply, Veil.vTheir, eq, raw]
  by_cases ok : tag (hash k) a y.1 = y.2
  · simp only [ok, decide_true, ite_true, differs, decide_eq_true_eq]
    intro ne
    exact decide_eq_true (show tag (hash k) a y.1 = y.2 ∧ y.1 ≠ combine P from
      ⟨ok, fun e => ne (congrArg Pilot.derive e)⟩)
  · simp [ok, differs]

/-- Bob's masks hold the target's mask `a` at `wire`, and no mask under a name below 8. -/
def Roots (wire : Nat) (a : BitVec (8*w)) (st : State w) : Prop :=
  maskOf st.masks wire = some a ∧ ∀ i, i < 8 → maskOf st.masks i = none

/-- A decision under a name other than `wire < 16` keeps `Roots`: an admitted parent has a
number at least 8, so its children have numbers at least 16. -/
theorem roots_step (H : RawB d w → BitVec (8*w)) (st : State w) (a : BitVec (8*w))
    (inv : Roots wire a st) (hi : wire < 16) (i : Nat) (ne : i ≠ wire)
    (t : Tape (Body d w) (m+1)) :
    Roots wire a (decideRound (m := m) H cfg st i t).2 := by
  have keep := (maskOf_spend_ne st.masks wire i (Ne.symm ne)).trans inv.1
  have low : ∀ n, n < 8 → maskOf (spend st.masks i) n = none := by
    intro n lt
    cases he : maskOf (spend st.masks i) n with
    | none => rfl
    | some b =>
      have no := (maskOf_spend_some _ _ _ _ he).2
      rw [inv.2 n lt] at no
      cases no
  unfold decideRound
  split
  · exact inv
  split
  · exact inv
  dsimp only
  cases hm : maskOf st.masks i with
  | none => exact inv
  | some p =>
    have big : 8 ≤ i := by
      by_cases lt : i < 8
      · rw [inv.2 i lt] at hm; cases hm
      · omega
    dsimp only
    split
    · exact inv
    split
    · exact ⟨keep,low⟩
    · constructor
      · simp only [maskOf, ite_eq_right (show 2*i ≠ wire by omega),
          ite_eq_right (show 2*i+1 ≠ wire by omega)]
        exact keep
      · intro n lt
        simp only [maskOf, ite_eq_right (show 2*i ≠ n by omega),
          ite_eq_right (show 2*i+1 ≠ n by omega)]
        exact low n lt

/-- Any run of decisions under names other than `wire < 16` keeps `Roots`, accepted ones
included. -/
theorem roots_run (H : RawB d w → BitVec (8*w)) (st : State w) (a : BitVec (8*w))
    (inv : Roots wire a st) (hi : wire < 16) (xs : List (Nat × Tape (Body d w) (m+1)))
    (other : ∀ x ∈ xs, x.1 ≠ wire) :
    Roots wire a (Foreign.stateRun (m := m) H cfg st xs) := by
  induction xs generalizing st with
  | nil => exact inv
  | cons x xs ih =>
    exact ih _ (roots_step wire cfg H st a inv hi x.1 (other x (.head _)) x.2)
      (fun y hy => other y (.tail _ hy))

/-- The receiver's stream on a flight, from the eight masks `pads` and the starting counter. -/
def outputs (pads : List (BitVec (8*w))) (f : Flight d w m) :=
  stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
    (inputsOf label wire f (S (viewOf f)))

/-- **`wrong` on the receiver's stream implies an accepted change** of the value by `proposal`
under the target's mask. No hypothesis on earlier acceptances under other names or on the check
limit. -/
theorem wrong_implies (hl : label.length = 8) (routes : m+1 ≤ 256)
    (bind : Binds (Devices.winit 8).names j wire)
    (pads : List (BitVec (8*w))) (count : pads.length = 8)
    (a : BitVec (8*w)) (hp : pads[j]? = some a) :
    wrong wire (combine P) (outputs hash k label wire S cfg checks pads
        (flightOf hash k a taps P sm)) = true →
      changed (hash k) (proposal label wire S taps P sm) (combine P) a = true := by
  intro hit
  let f := flightOf hash k a taps P sm
  let bst : State w := ⟨numbered 8 pads, checks⟩
  let rs := outputs hash k label wire S cfg checks pads f
  have bj := binds_init _ _ bind
  have inv : Roots wire a bst := by
    constructor
    · have e := (agree_init pads count).1 j (.root j) (Devices.roots_at 8 j bj.1)
      rw [look_commonPool pads _ _ hp] at e
      rw [bj.2]
      exact e
    · intro i lt
      cases he : maskOf bst.masks i with
      | none => rfl
      | some b =>
        have := (maskOf_numbered pads 8 i b he).1
        omega
  change wrong wire (combine P) rs = true at hit
  cases appear : appears wire rs with
  | false =>
    have miss := wrong_append wire (combine P) rs [] (appears_false wire rs appear)
    rw [List.append_nil] at miss
    rw [miss] at hit
    cases hit
  | true =>
    obtain ⟨pre,r,post,dec,hs,first,ho⟩ := Attempt.first_hit wire rs appear
    obtain ⟨L,_,_,_,_,eq,other,_,_,decision⟩ := before_target hash k cfg label hl routes bst
      wire (by omega) (by omega) S f pre post r dec hs first ho
    have all := windows_decide_before (hash k) cfg label _ [] _ _ pre post r hs
    have sa := Foreign.stateAfter_run (hash k) cfg pre bst L all eq
    have keep := (roots_run wire cfg (hash k) bst a inv (by omega) L other).1
    have dd := congrArg Prod.fst decision
    rw [decide_land_cases, sa, keep, ite_eq_right (show ¬ 2^31 ≤ wire by omega)] at dd
    rw [hs, wrong_append wire _ pre _ first, wrong, ho] at hit
    simp only [ite_true] at hit
    dsimp only at dd
    rw [← dd] at hit
    split at hit
    · cases hit
    · exact land_changed hash k label wire S taps P sm a hit

/-! ## Counting -/

/-- Over `n` independent uniform masks, a function of the mask at `j < n` alone. -/
theorem one_slot (t n j : Nat) (hj : j < n) (G : BitVec t → Nat) :
    padMass t n (fun ps => G (ps[j]?.getD 0)) =
      (2^t)^(n-1) * mass (words t) G := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [padMass, Nat.add_sub_cancel]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, pad_const, mass_scale_left]
    | succ j =>
      simp only [List.getElem?_cons_succ, ih j (by omega), mass_const, WC.words_length]
      have eq : 2^t * (2^t)^(n-1) = (2^t)^n := by
        rw [← Nat.pow_succ', show (n-1).succ = n by omega]
      rw [← Nat.mul_assoc, eq]

/-- An event of the receiver's output, given the target's name and Alice's value. -/
abbrev Event (d w : Nat) := Nat → RawB d w → List (Receiver.Result d w) → Bool

/-- The number of outcomes with the event `ev`, over the same draw as `ForeignBound.hitMass`:
hash keys, eight masks, value shares and tag-splitting masks. -/
def countEvent (ev : Event d w) (keys : List K) : Nat :=
  mass keys fun k => padMass (8*w) 8 fun pads =>
    mass (tapes (words (Wd d w)) (m+1)) fun P =>
    mass (tapes (words (8*w)) m) fun sm =>
      if ev wire (combine P) (outputs hash k label wire S cfg checks pads
          (flightOf hash k (pads[j]?.getD 0) taps P sm)) then 1 else 0

/-- The number of outcomes with an accepted change by `proposal`, over the same draw. -/
def missCount (keys : List K) : Nat :=
  mass keys fun k => padMass (8*w) 8 fun pads =>
    mass (tapes (words (Wd d w)) (m+1)) fun P =>
    mass (tapes (words (8*w)) m) fun sm =>
      if changed (hash k) (proposal label wire S taps P sm) (combine P) (pads[j]?.getD 0)
        then 1 else 0

/-- The count of `wrong` is at most the count of accepted changes. -/
theorem wrong_le (hl : label.length = 8) (routes : m+1 ≤ 256)
    (bind : Binds (Devices.winit 8).names j wire) (keys : List K) :
    countEvent hash label wire j S cfg checks taps wrong keys ≤
      missCount hash label wire j S taps keys := by
  apply mass_mono
  intro k
  apply pad_mono
  intro pads count
  apply mass_mono
  intro P
  apply mass_mono
  intro sm
  split
  next h =>
    have hp : pads[j]? = some (pads[j]?.getD 0) := by
      rw [List.getElem?_eq_getElem
        (show j < pads.length by rw [count]; exact (binds_init _ _ bind).1)]
      rfl
    rw [ite_eq_left (wrong_implies hash k label wire j S cfg checks taps P sm hl routes bind
      pads count _ hp h)]
    exact Nat.le_refl _
  next => exact Nat.zero_le _

/-- The accepted changes are at most a `1 / 2^t` fraction of all outcomes. -/
theorem miss_bound {keys : List K} {share : Nat} (xu : ExactXU keys hash share) (hj : j < 8) :
    2^(8*w) * missCount hash label wire j S taps keys ≤ total d w m keys.length := by
  rw [← count_all (d := d) (w := w) (m := m) keys]
  unfold missCount
  simp only [pad_swap]
  let X := tapes (words (Wd d w)) (m+1)
  let Y := tapes (words (8*w)) m
  rw [mass_swap keys X, mass_swap keys X, ← mass_scale_left]
  apply mass_mono
  intro P
  rw [mass_swap keys Y, mass_swap keys Y, ← mass_scale_left]
  apply mass_mono
  intro sm
  let G := proposal label wire S taps P sm
  rw [mass_congr keys (fun x => one_slot (8*w) 8 j hj
      (fun a => if changed (hash x) G (combine P) a then 1 else 0)), mass_scale_left]
  simp only [pad_const, mass_const, Nat.mul_one]
  have b := Nat.mul_le_mul_left ((2^(8*w))^7) (changed_bound xu G (combine P))
  rw [Nat.mul_left_comm] at b
  refine Nat.le_trans b (Nat.le_of_eq ?_)
  rw [Nat.pow_succ (2^(8*w)) 7]
  ac_rfl

/-- **Other material under the target's name**: for an exact XOR-universal hash over the key
list, `2^t · countEvent wrong ≤ total`, a fraction at most `1 / 2^t`. Any check limit and
counting mode; earlier acceptances under other names are allowed and the event is not
conditioned on them. -/
theorem target_bound {keys : List K} {share : Nat} (xu : ExactXU keys hash share)
    (hl : label.length = 8) (routes : m+1 ≤ 256)
    (bind : Binds (Devices.winit 8).names j wire) :
    2^(8*w) * countEvent hash label wire j S cfg checks taps wrong keys ≤
      total d w m keys.length :=
  Nat.le_trans
    (Nat.mul_le_mul_left _ (wrong_le hash label wire j S cfg checks taps hl routes bind keys))
    (miss_bound hash label wire j S taps xu (binds_init _ _ bind).1)

/-- `padMass` of a sum is the sum of `padMass`. -/
theorem pad_add (t n : Nat) (F G : List (BitVec t) → Nat) :
    padMass t n (fun ps => F ps + G ps) = padMass t n F + padMass t n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    rw [padMass, padMass, padMass, ← mass_add]
    exact mass_congr _ (fun a => ih (fun ps => F (a :: ps)) (fun ps => G (a :: ps)))

/-- The count of the union is at most the sum of the two counts on the same draw; the events
may overlap. -/
theorem union_le (keys : List K) :
    countEvent hash label wire j S cfg checks taps breach keys ≤
      hitMass hash label wire j S cfg checks taps keys +
      countEvent hash label wire j S cfg checks taps wrong keys := by
  unfold countEvent hitMass
  rw [← mass_add]
  apply mass_mono
  intro k
  rw [← pad_add]
  apply pad_mono
  intro ps _
  rw [← mass_add]
  apply mass_mono
  intro P
  rw [← mass_add]
  apply mass_mono
  intro sm
  have add (x y : Bool) :
      (if x || y then 1 else 0) ≤ (if x then 1 else 0) + (if y then 1 else 0) := by
    cases x <;> cases y <;> decide
  unfold breach
  exact add _ _

/-! ## The check limit -/

/-- The configuration without a limit and with the same counting mode. -/
def free (cfg : Config) : Config := ⟨none, cfg.strict⟩

/-- At the limit a decision accepts nothing and the limit stays reached. -/
theorem exhausted (H : RawB d w → BitVec (8*w)) (st : State w)
    (h : atLimit cfg st.checks = true) (i : Nat) (t : Tape (Body d w) (m+1)) :
    let r := decideRound (m := m) H cfg st i t
    accepts r.1 = false ∧ atLimit cfg r.2.checks = true := by
  cases cfg with
  | mk cap strict =>
    cases strict <;> simp only [decideRound, h, Bool.false_eq_true, true_and, false_and,
      ite_true, ite_false, Bool.not_false]
    all_goals split
    all_goals try exact ⟨rfl,h⟩
    split <;> exact ⟨rfl,h⟩

/-- After the limit is reached, no decision of a run accepts. -/
theorem no_more (H : RawB d w → BitVec (8*w)) (st : State w)
    (h : atLimit cfg st.checks = true) (L : List (Nat × Tape (Body d w) (m+1))) :
    firstAccepted (runDecide (m := m) H cfg st L) = none := by
  induction L generalizing st with
  | nil => rfl
  | cons x xs ih =>
    have e := exhausted (m := m) cfg H st h x.1 x.2
    rw [runDecide, firstAccepted, e.1]
    exact ih _ e.2

/-- Before the limit, a decision equals that of the receiver without the limit. -/
theorem free_step (H : RawB d w → BitVec (8*w)) (st : State w)
    (h : atLimit cfg st.checks = false) (i : Nat) (t : Tape (Body d w) (m+1)) :
    decideRound (m := m) H cfg st i t = decideRound (m := m) H (free cfg) st i t := by
  have z : atLimit (free cfg) st.checks = false := rfl
  simp only [decideRound, h, z, Bool.false_eq_true, and_false, ite_false]
  rfl

/-- An acceptance in a run of the limited receiver implies an acceptance in the same run without
the limit. The converse is not claimed. -/
theorem capped (H : RawB d w → BitVec (8*w)) (st : State w)
    (L : List (Nat × Tape (Body d w) (m+1))) :
    (firstAccepted (runDecide (m := m) H cfg st L)).isSome = true →
    (firstAccepted (runDecide (m := m) H (free cfg) st L)).isSome = true := by
  induction L generalizing st with
  | nil => exact id
  | cons x xs ih =>
    cases hc : atLimit cfg st.checks with
    | true => rw [no_more cfg H st hc]; intro h; cases h
    | false =>
      rw [runDecide, runDecide, free_step cfg H st hc, firstAccepted, firstAccepted]
      split
      · exact id
      · exact ih _

/-- The event `foreignHit` on a flight, for any configuration, as an acceptance in the run over
the foreign sets that the moves determine. -/
theorem prefix_run (hl : label.length = 8) (routes : m+1 ≤ 256)
    (lo : 8 ≤ wire) (hi : wire < 2^32)
    (pads : List (BitVec (8*w))) (f : Flight d w m) :
    hitOn hash k label wire S cfg checks pads f =
      (firstAccepted (runDecide (m := m) (hash k) cfg ⟨numbered 8 pads, checks⟩
        (Foreign.foreignOf m label wire (S (viewOf f))))).isSome := by
  let st : State w := ⟨numbered 8 pads, checks⟩
  let rs := outputs hash k label wire S cfg checks pads f
  change (firstAccepted (decisions (before wire rs))).isSome = _
  cases e : appears wire rs with
  | true =>
    obtain ⟨pre,r,post,dec,hs,first,ho⟩ := Attempt.first_hit wire rs e
    have eq := (Foreign.foreign_before hash k cfg label hl routes st wire lo hi S f
      pre post r dec hs first ho).1
    have cut : before wire (r :: post) = [] := by simp [before, ho]
    rw [hs, before_append wire pre _ first, cut, List.append_nil, eq]
  | false =>
    have miss := decision_from_view (hash k) cfg label st wire hl lo hi routes S f
    have eq := (Foreign.foreign_miss hash k cfg label hl routes st wire lo hi S f
      (miss.symm.trans e)).1
    have all : before wire rs = rs := by
      simpa [before] using before_append wire rs [] (appears_false wire rs e)
    rw [all]
    exact congrArg (fun ys => (firstAccepted ys).isSome) eq

/-- **The bound `7 / 2^t` on `foreignHit` for any fixed check limit**, counting mode and starting
counter. -/
theorem limit_seven (hl : label.length = 8) (routes : m+1 ≤ 256)
    (bind : Binds (Devices.winit 8).names j wire) (keys : List K) :
    2^(8*w) * hitMass hash label wire j S cfg checks taps keys ≤
      7 * total d w m keys.length := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_)
    (seven_bound hash label wire j S (free cfg) checks taps rfl hl routes bind keys)
  apply mass_mono
  intro k
  apply pad_mono
  intro ps _
  apply mass_mono
  intro P
  apply mass_mono
  intro sm
  have bj := binds_init j wire bind
  rw [prefix_run hash k label wire S cfg checks hl routes (by omega) (by omega),
      prefix_run hash k label wire S (free cfg) checks hl routes (by omega) (by omega)]
  split
  next h => rw [ite_eq_left (capped cfg _ _ _ h)]; exact Nat.le_refl _
  next => exact Nat.zero_le _

/-! ## The joint bound -/

/-- **The joint bound**: for an exact XOR-universal hash over the key list,
`2^t · countEvent breach ≤ 8 · total`, a fraction at most `8 / 2^t`, for any fixed check limit,
counting mode and starting counter. No independence of the two events is assumed. -/
theorem joint_bound {keys : List K} {share : Nat} (xu : ExactXU keys hash share)
    (hl : label.length = 8) (routes : m+1 ≤ 256)
    (bind : Binds (Devices.winit 8).names j wire) :
    2^(8*w) * countEvent hash label wire j S cfg checks taps breach keys ≤
      8 * total d w m keys.length := by
  have e := Nat.mul_le_mul_left (2^(8*w)) (union_le hash label wire j S cfg checks taps keys)
  rw [Nat.mul_add] at e
  have a := limit_seven hash label wire j S cfg checks taps hl routes bind keys
  have b := target_bound hash label wire j S cfg checks taps xu hl routes bind
  exact Nat.le_trans e (Nat.le_trans (Nat.add_le_add a b)
    (Nat.le_of_eq (Nat.succ_mul 7 _).symm))

/-- **`IC-PILOT-3`, other material under the target's name**: with `pilot3Hash` over uniform
1,064-byte keys, three routes, 1024-byte blocks and 64-bit tags, a fraction at most `1 / 2^64`. -/
theorem pilot3_target (T : View 1024 8 2 → List (Move 1024 8)) (read : Tape Bool 3)
    (hl : label.length = 8) (bind : Binds (Devices.winit 8).names j wire) :
    2^64 * countEvent pilot3Hash label wire j T cfg checks read wrong (byteKeys 1064) ≤
      total 1024 8 2 (byteKeys 1064).length :=
  target_bound pilot3Hash label wire j T cfg checks read pilot3_xu hl (by decide) bind

/-- **`IC-PILOT-3`, the joint bound**: an acceptance under another name before the first target
decision, or other material at that decision, for a fraction at most `8 / 2^64 = 2^-61` of the
outcomes. -/
theorem pilot3_joint (T : View 1024 8 2 → List (Move 1024 8)) (read : Tape Bool 3)
    (hl : label.length = 8) (bind : Binds (Devices.winit 8).names j wire) :
    2^64 * countEvent pilot3Hash label wire j T cfg checks read breach (byteKeys 1064) ≤
      8 * total 1024 8 2 (byteKeys 1064).length :=
  joint_bound pilot3Hash label wire j T cfg checks read pilot3_xu hl (by decide) bind

/-- The denominator of the `IC-PILOT-3` bounds is positive. -/
theorem pilot3_positive : 0 < total 1024 8 2 (byteKeys 1064).length :=
  total_positive _ (byte_positive 1064)

/-! ## Examples -/

section Examples

open Retry.Stray (mid)

/-! Small examples with the synthetic zero hash test the event definitions only. -/

/-- The honest attempt: neither event. -/
theorem honest_ok : breach 8 0 (sample (honestMoves 2 0)) = false := by decide

/-- A set of 10 accepted, the target incomplete: `foreignHit` without `wrong`. -/
theorem foreign_only : foreignHit 8 (sample (mid 10 ++ h0)) = true ∧
    wrong 8 0 (sample (mid 10 ++ h0)) = false := by decide

/-- The device's stream for Alice's value 1 under the name 8, with the moves `xs`. -/
def nonzero (xs : List (Move 1 1)) :=
  let f : Flight 1 1 1 := flightOf (fun _ : Unit => zeroHash) () 0 toy.taps
    (.cons 1 (.cons 0 .nil)) (.cons 0 .nil)
  stream 1 zeroHash ⟨none,true⟩ lab ⟨numbered 8 pads8,0⟩ (inputsOf lab 8 f xs)

/-- With the constant zero hash, zero shares under the name 8 pass and differ from Alice's
value 1: the hash key has to come from a universal family. -/
theorem target_wrong_only :
    foreignHit 8 (nonzero (mid 8)) = false ∧ wrong 8 1 (nonzero (mid 8)) = true := by decide

/-- Both events in one stream: the union bound needs no disjointness. -/
theorem both_events :
    let rs := nonzero (mid 10 ++ mid 8)
    foreignHit 8 rs = true ∧ wrong 8 1 rs = true ∧ breach 8 1 rs = true := by decide

/-- The target rejected, then a set of 10 accepted: neither event. -/
theorem reject_stops :
    breach 8 0 (sample (mid 8 ++ mid 10) [1,1,0,0,0,0,0,0]) = false := by decide

/-- Limit 1: a set of 32, which has no mask, then a set of 10. -/
def limited (strict : Bool) :=
  stream 1 zeroHash ⟨some 1,strict⟩ lab ⟨numbered 8 pads8,0⟩
    (inputsOf lab 8 Foreign.ff (mid 32 ++ mid 10))

/-- With strict counting the set without a mask uses the one check and the set of 10 is refused;
without strict counting the set of 10 is accepted. -/
theorem modes_differ : foreignHit 8 (limited true) = false ∧
    foreignHit 8 (limited false) = true := by decide

/-- A synthetic material that differs from Alice's in the first child mask only is detected. -/
theorem child_only :
    let mat := Pilot.derive (0 : RawB 1 1)
    differs (0 : RawB 1 1) (.accepted ⟨mat.chunk, mat.ack, mat.first ^^^ 1, mat.second⟩ []) =
      true := by decide

/-- The loader reads the most significant bit of the first byte first. -/
theorem msb_first : keyBits 8 [0x80] = [true, false, false, false, false, false, false, false] := by
  decide

set_option maxRecDepth 4096 in
/-- On one byte with seven bits used, the 7-bit list `1011001` is loaded from exactly two keys:
the unused low bit takes both values. -/
theorem drop_one_small :
    mass (byteKeys 1) (fun bs => if keyBits 7 bs = [true, false, true, true, false, false, true]
      then 1 else 0) = 2 := by decide

end Examples
end Retry.TargetBound
