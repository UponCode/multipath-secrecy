import FirstSeen
import Ticket

set_option autoImplicit false

/-!
# A bound on acceptance under another name before the target decision (stage A3.2c)

This module bounds the probability of one event of the reference receiver: the receiver
accepts a set under a name other than the target's before its first decision on the target. The
event is defined on the output of the receiver's stream; no game state enters it. Two bounds
are proved for the same event, one through the game and a sharper direct one. They are two upper
bounds for one event and are not added.

The setting: the first root attempt of a session, eight shared masks drawn independently and
uniformly, an empty initial buffer, no check limit, a label of 8 bytes, at most 256 routes, a
place and a name bound by the dictionary, and a strategy `S` fixed before any secret is drawn
that chooses its whole list of moves from the view of this attempt.

## The event

`before wire rs` is the stream up to the first completed decision under `wire`, rejected or
accepted; without such a decision, the whole stream. `foreignHit wire rs` holds when some decision
of that prefix is accepted (`foreignHit_iff_exists`); its name is not `wire`. A rejection under
`wire` ends the prefix: an acceptance under another name after it is outside the event
(`reject_then_late`). An acceptance under `wire` is outside the event (`target_only`).

* `hit_iff` — on the flight the game's `start` creates, the event holds exactly when `walk` of the
  shorter plan of `FirstSeen` stops at a passing own sending, with or without delivery.

## Counting

`hitMass` counts the outcomes with the event over a list of round hash keys, eight independent
uniform masks, the value shares and the tag-splitting masks of the attempt; `total` counts all of
them (`count_all`, `total_positive`). The mask of the attempt is the shared mask at the target's
place; the binding of the dictionary makes the default of `getD` unused.

## The bound through the game

* `hit_le_game` — the count of the event is at most the count of the game `Veil.veilSum` with the
  verdict `badH` for the shorter plan of `FirstSeen`. The inclusion goes one way.
* `toeplitz_transfer` — with the Toeplitz round hash and uniform keys (`Publish.pubKeys`), and a
  plan that reads at most `m` routes of `m + 1`, `Ticket.toeplitz_bad` with `e = 1`, `r = 8` and
  `q = 0` gives `2^t · hitMass ≤ 48 · total` for a tag of `t` bits: a fraction at most `48 / 2^t`.

## The direct bound

* `one_guess` — over independent uniform masks, the mask at a place `p` other than `j` equals a
  given function of the mask at `j` for exactly one mask in `2^t`.
* `walk_guess` — an acceptance in `walk` needs Bob's mask at some place to equal the first
  sending's guess for that place: a repeat after a rejection gets no second chance.
* `fixed_flight` — for a fixed hash key, value shares and tag-splitting masks, the fraction of
  mask choices with the event is at most `7 / 2^t`: one guess at each of the seven other places,
  summed; no independence of the acceptances is needed. The routes read are any: the masks of the
  other places do not enter the view of this attempt.
* `seven_bound` — averaged over any list of keys: `2^t · hitMass ≤ 7 · total`. No
  universality of the hash and no unread route are needed for this event.
* `pilot3_foreign` — for `IC-PILOT-3` (three routes, blocks of 1024 bytes, 64-bit tags, the
  reference hash `pilot3Hash`, any fixed key): `2^64 · hitMass ≤ 7 · total`, a fraction at most
  `7 / 2^64`.

## Related

* `prefix_short` — the masks agree after every rejected prefix with the shorter list of own
  sendings, a form of `FirstSeen.prefix_agree`.

## Examples

`positive_missed` (a set of 10 accepted, the target incomplete), `positive_before` (two sets of 9
rejected, then 10 accepted, before the target), `incomplete_only`, `reject_then_late` (the target
rejected, then 10 accepted: outside the event), `target_only` (only the target accepted: outside
the event), `fixed_zero_passes` (with a fixed zero mask a set of zero shares passes: the masks
have to be drawn, not fixed).

## What is not here

* Acceptance under the target's name with material other than Alice's, later windows, several
  attempts, the check limit, confirmations, restarts, and secrecy.
* The device: the receiver run here is the Lean reference; the Python and JavaScript receivers
  are compared with it by tests only. That a device draws its masks independently and uniformly
  and keeps them from the adversary is an assumption. Nothing here says that reading all routes is
  safe for anything other than this event.
* The bound is unconditional over the experiment; a bound conditioned on an event the adversary
  chooses, such as non-delivery, is not proved.
-/

namespace Retry.ForeignBound

open WC (Tape tapes words mass)
open Counting
open Confirm.Loss (cellsSum cellsSize)
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.Veil Retry.Conceal Retry.Stage Retry.Carry

variable {d w m : Nat} {K : Type}

/-- The windows up to the first completed decision under `wire`, rejected or accepted; without one,
all windows. -/
def before (wire : Nat) : List (Receiver.Result d w) → List (Receiver.Result d w)
  | [] => []
  | r :: rs => match r.outcome with
    | .complete n _ => if n = wire then [] else r :: before wire rs
    | .incomplete => r :: before wire rs

theorem before_append (wire : Nat) (pre post : List (Receiver.Result d w))
    (h : ∀ q ∈ pre, ∀ a, q.outcome ≠ .complete wire a) :
    before wire (pre ++ post) = pre ++ before wire post := by
  induction pre with
  | nil => rfl
  | cons r rs ih =>
    have e := ih (fun q hq => h q (.tail _ hq))
    rw [List.cons_append, before, List.cons_append, e]
    cases ho : r.outcome with
    | incomplete => rfl
    | complete n a =>
      have ne : n ≠ wire := by intro hn; subst n; exact h r (.head _) a ho
      simp [ne]

/-- Exactly the event observed on the reference receiver. Stop before the first decision
under the attempt's name, including a rejected target. No game state occurs here. -/
def foreignHit (wire : Nat) (rs : List (Receiver.Result d w)) : Bool :=
  (firstAccepted (decisions (before wire rs))).isSome

/-- **The event, as an existence.** The event holds exactly when some decision of the prefix
before the first decision under `wire` is accepted. -/
theorem foreignHit_iff_exists (wire : Nat) (rs : List (Receiver.Result d w)) :
    foreignHit wire rs = true ↔ ∃ x ∈ decisions (before wire rs), accepts x.2.1 = true := by
  unfold foreignHit
  constructor
  · intro h
    cases e : firstAccepted (decisions (before wire rs)) with
    | none => rw [e] at h; cases h
    | some n =>
      by_cases ex : ∃ x ∈ decisions (before wire rs), accepts x.2.1 = true
      · exact ex
      · exfalso
        have all : ∀ x ∈ decisions (before wire rs), accepts x.2.1 = false := by
          intro x hx
          cases hb : accepts x.2.1
          · rfl
          · exact absurd ⟨x, hx, hb⟩ ex
        rw [(firstAccepted_none _).mpr all] at e
        cases e
  · intro ⟨x, hx, acc⟩
    cases e : firstAccepted (decisions (before wire rs)) with
    | some _ => rfl
    | none =>
      have := (firstAccepted_none _).mp e x hx
      rw [acc] at this
      cases this

variable (hash : K → RawB d w → BitVec (8*w)) (k : K)
  (label : Bytes) (wire j : Nat) (S : View d w m → List (Move d w))
  (cfg : Config) (checks : Nat)

/-- The event on the reference receiver's stream for the eight masks `pads` and the flight `f`. -/
def hitOn (pads : List (BitVec (8*w))) (f : Flight d w m) : Bool :=
  foreignHit wire (stream m (hash k) cfg label ⟨numbered 8 pads, checks⟩
    (inputsOf label wire f (S (viewOf f))))

/-- On the flight of the game's `start`, the event holds exactly when `walk` of the shorter plan
stops at a passing own sending. -/
theorem hit_iff (nolimit : cfg.limit = none) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (bind : Binds (Devices.winit 8).names j wire)
    (pads : List (BitVec (8*w))) (count : pads.length = 8)
    (a : BitVec (8*w)) (hp : pads[j]? = some a) (taps : Tape Bool (m+1))
    (P : Tape (BitVec (Wd d w)) (m+1)) (sm : Tape (BitVec (8*w)) m) :
    let f := flightOf hash k a taps P sm
    hitOn hash k label wire S cfg checks pads f =
      (walk (hash k) (Resume.init 8) (startPool j (commonPool pads))
        (short label wire j S (viewOf f))).1.isSome := by
  let f := flightOf hash k a taps P sm
  let bst : State w := ⟨numbered 8 pads, checks⟩
  let rs := stream m (hash k) cfg label bst (inputsOf label wire f (S (viewOf f)))
  have bj := binds_init j wire bind
  have equiv : appears wire rs = ready m label wire (S (viewOf f)) (m+1) 0 :=
    decision_from_view (hash k) cfg label bst wire hl (by omega) (by omega) routes S f
  change (firstAccepted (decisions (before wire rs))).isSome = _
  cases he : appears wire rs with
  | false =>
    have all : before wire rs = rs := by
      simpa [before] using before_append wire rs [] (appears_false wire rs he)
    have nm := (short_missed hash k label wire j S cfg nolimit hl routes bind bst (Resume.init 8)
      _ (agree_start _ _ _ (agree_init pads count) j) f (equiv.symm.trans he)).1
    rw [all]
    exact (congrArg Option.isSome nm).trans (by simp [named, f])
  | true =>
    obtain ⟨pre, r, post, dec, hs, first, ho⟩ := Attempt.first_hit wire rs he
    have cut : before wire (r :: post) = [] := by simp [before, ho]
    have nm := (short_delivered hash k cfg nolimit label hl routes pads count j wire bind a hp
      checks
      taps P sm S pre post r dec hs first ho).1
    rw [hs, before_append wire pre _ first, cut, List.append_nil, nm]
    simp [named]

/-- Independent choices of n uniform w-bit pads. Each leaf has weight one. -/
def padMass (bits : Nat) : Nat → (List (BitVec bits) → Nat) → Nat
  | 0, F => F []
  | n+1, F => mass (words bits) (fun a => padMass bits n (fun rest => F (a :: rest)))

theorem pad_const (bits n c : Nat) : padMass bits n (fun _ => c) = (2^bits)^n * c := by
  induction n with
  | zero => simp [padMass]
  | succ n ih =>
    rw [padMass]
    simp only [ih, mass_const, WC.words_length, Nat.pow_succ]
    ac_rfl

theorem pad_le (bits n : Nat) (F : List (BitVec bits) → Nat) (G : List (MCell bits) → Nat)
    (le : ∀ pads, pads.length = n → F pads ≤ G (commonPool pads)) :
    padMass bits n F ≤ cellsSum (mconc bits) (start n) G := by
  induction n generalizing F G with
  | zero => exact le [] rfl
  | succ n ih =>
    rw [padMass, start, List.replicate_succ, cellsSum, mconc, mass_map]
    apply mass_mono
    intro a
    apply ih
    exact fun pads h => le (a :: pads) (by simp [h])

variable (taps : Tape Bool (m+1))

/-- Count an acceptance under any other name before the first decision on wire.
The round key, the eight pads, the value shares and the fresh tag shares are sampled
independently. The valid dictionary binding ensures getD never supplies a default. -/
def hitMass (keys : List K) : Nat :=
  mass keys fun k => padMass (8*w) 8 fun pads =>
    mass (tapes (words (Wd d w)) (m+1)) fun P =>
    mass (tapes (words (8*w)) m) fun sm =>
      if hitOn hash k label wire S cfg checks pads
          (flightOf hash k (pads[j]?.getD 0) taps P sm) then 1 else 0

/-- The number of all outcomes: keys, eight masks, value shares and tag-splitting masks. -/
def total (d w m keyCount : Nat) : Nat :=
  keyCount * ((2^(8*w))^8 * ((2^(Wd d w))^(m+1) * (2^(8*w))^m))

/-- `total` counts every outcome once. -/
theorem count_all (keys : List K) :
    (mass keys fun _ => padMass (8*w) 8 fun _ =>
      mass (tapes (words (Wd d w)) (m+1)) fun _ =>
      mass (tapes (words (8*w)) m) fun _ => 1) = total d w m keys.length := by
  simp only [mass_const, WC.tapes_length, WC.words_length, Nat.mul_one, pad_const, total]

/-- The count of the event is at most the count of the game with the verdict `badH` for the
shorter plan. -/
theorem hit_le_game (nolimit : cfg.limit = none) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (bind : Binds (Devices.winit 8).names j wire)
    (keys : List K) (h : BitVec (8*d) → BitVec (8*w))
    (echo : View d w m → Bool → Option (BitVec (8*w)) → Option (BitVec (8*w))) :
    hitMass hash label wire j S cfg checks taps keys ≤
      veilSum keys hash h [] badH 8 (shortPlan label wire j S echo taps) := by
  unfold hitMass veilSum
  apply mass_mono
  intro k
  apply pad_le
  intro pads count
  have hj : j < pads.length := by rw [count]; exact (binds_init _ _ bind).1
  have hp : pads[j]? = some pads[j] := List.getElem?_eq_getElem hj
  unfold veilGame
  rw [session_eval hash k h [] (Await.onHist badH) [] [] Fidelity.Watch.start Data.State.start []
    (fun _ => none) label wire j S echo taps bind pads count pads[j] hp]
  apply mass_mono
  intro P
  apply mass_mono
  intro sm
  simp only [hp, Option.getD_some]
  rw [hit_iff hash k label wire j S cfg checks nolimit hl routes bind pads count pads[j] hp taps P
    sm]
  unfold finish
  split
  · simp [Await.onHist, badH]
  · exact Nat.zero_le _

open Retry.Publish (pubKeys pubDataKeys)

/-- Transport the existing Toeplitz game bound through the short plan.
s + 1 and b + 1 are byte lengths. The adversary chooses S independently of the sampled
secrets. The data key disappears because the receiver event does not depend on it. -/
theorem toeplitz_transfer {s b : Nat} (T : View (s+1) (b+1) m → List (Move (s+1) (b+1)))
    (nolimit : cfg.limit = none) (hl : label.length = 8) (routes : m + 1 ≤ 256)
    (bind : Binds (Devices.winit 8).names j wire) (ht : Multipath.tapped taps ≤ m) :
    2^(8*(b+1)) * hitMass (Toeplitz.hash (8*(b+1))) label wire j T cfg checks taps
      (pubKeys s (8*(b+1)) (8*b+7) (8*(b+1))) ≤
      48 * total (s+1) (b+1) m (pubKeys s (8*(b+1)) (8*b+7) (8*(b+1))).length := by
  let echo : View (s+1) (b+1) m → Bool → Option (BitVec (8*(b+1))) →
      Option (BitVec (8*(b+1))) := fun _ _ x => x
  let ks := pubKeys s (8*(b+1)) (8*b+7) (8*(b+1))
  let ds := pubDataKeys s (8*(b+1))
  have pos : 0 < ds.length := by
    unfold ds pubDataKeys
    rw [Toeplitz.lists_length]
    exact Nat.two_pow_pos _
  have lift := mass_mono ds (fun kd =>
    hit_le_game (Toeplitz.hash (8*(b+1))) label wire j T cfg checks taps nolimit hl routes
      bind ks (Toeplitz.hash (8*(b+1)) kd) echo)
  rw [mass_const] at lift
  have game := Ticket.toeplitz_bad (w := 8*b+7) (s := s) [] 8 (shortPlan label wire j T echo taps)
    (short_incomplete label wire j T echo taps ht)
  have res := Nat.le_trans (Nat.mul_le_mul_left (2^(8*(b+1))) lift) game
  have size : stageTotal s (8*b+7) m 8 1 = ds.length * total (s+1) (b+1) m ks.length := by
    unfold stageTotal
    rw [start_size, Nat.pow_one]
    rfl
  rw [size, Nat.mul_left_comm (2^(8*(b+1))) ds.length, Nat.mul_left_comm (6*8+0) ds.length] at res
  exact Nat.le_of_mul_le_mul_left res pos

/-! A sharper direct estimate for the foreign-name event only. -/

theorem pad_swap {X : Type} (bits n : Nat) (xs : List X)
    (F : List (BitVec bits) → X → Nat) :
    padMass bits n (fun pads => mass xs (F pads)) =
      mass xs (fun x => padMass bits n (fun pads => F pads x)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [padMass]
    simp only [padMass, ih (fun ps x => F (_ :: ps) x)]
    exact mass_swap _ _ _

theorem pad_scale (bits n c : Nat) (F : List (BitVec bits) → Nat) :
    padMass bits n (fun pads => c * F pads) = c * padMass bits n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [padMass, padMass, ← mass_scale_left]
    exact mass_congr _ (fun a => ih (fun ps => F (a :: ps)))

theorem pad_mono (bits n : Nat) (F G : List (BitVec bits) → Nat)
    (le : ∀ pads, pads.length = n → F pads ≤ G pads) : padMass bits n F ≤ padMass bits n G := by
  induction n generalizing F G with
  | zero => exact le [] rfl
  | succ n ih =>
    rw [padMass, padMass]
    apply mass_mono
    intro a
    apply ih
    exact fun ps h => le (a :: ps) (by simp [h])

/-- A guess for p may depend arbitrarily on the pad at j, even if that pad is disclosed. -/
theorem one_guess (bits n p j : Nat) (lt : p < n) (ne : p ≠ j)
    (G : BitVec bits → BitVec bits) :
    2^bits * padMass bits n (fun ps => if ps[p]? = some (G (ps[j]?.getD 0)) then 1 else 0) =
      (2^bits)^n := by
  induction n generalizing p j G with
  | zero => omega
  | succ n ih =>
    rw [padMass, Nat.pow_succ]
    cases p with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
        rw [← pad_swap bits n (words bits)
          (fun ps a => if a = G (ps[j]?.getD 0) then 1 else 0)]
        simp only [one_word, pad_const, Nat.one_mul, Nat.mul_comm]
    | succ p =>
      rw [← mass_scale_left]
      have eq : ∀ a : BitVec bits, 2^bits * padMass bits n
          (fun ps => if (a :: ps)[p+1]? = some (G ((a :: ps)[j]?.getD 0)) then 1 else 0) =
          (2^bits)^n := by
        intro a
        cases j with
        | zero => exact ih p (p+1) (by omega) (by omega) (fun _ => G a)
        | succ j => exact ih p j (by omega) (by omega) G
      rw [mass_congr _ eq, mass_const, WC.words_length, Nat.mul_comm]

open Retry.Stray (soloHits)

/-- The mask that the first own sending at the place `p` needs: the hash of its key plus its tag. -/
def guess (H : RawB d w → BitVec (8*w)) (p : Nat) : List (Send d w) → BitVec (8*w)
  | [] => 0
  | x :: xs => if x.1 = p then H x.2.1 ^^^ x.2.2 else guess H p xs

/-- A passing own sending determines Bob's mask. -/
theorem passing_pad (H : RawB d w → BitVec (8*w)) (x : Send d w) (a : Option (BitVec (8*w)))
    (hit : soloHits H x.2.1 x.2.2 a = true) : a = some (H x.2.1 ^^^ x.2.2) := by
  cases a with
  | none => cases hit
  | some b =>
    have eq : WC.tag H b x.2.1 = x.2.2 := of_decide_eq_true hit
    rw [← eq, WC.tag, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- An acceptance in `walk` needs Bob's mask at some place to equal the first sending's guess for
that place. -/
theorem walk_guess (H : RawB d w → BitVec (8*w)) (s : Resume.Sys) (P : Pool w)
    (xs : List (Send d w)) (hit : (walk H s P xs).1.isSome = true) :
    ∃ x ∈ xs, (Resume.look (none, none) x.1 P).2 = some (guess H x.1 xs) := by
  induction xs generalizing s P with
  | nil => cases hit
  | cons x xs ih =>
    rw [walk] at hit
    split at hit
    next yes =>
      exact ⟨x, .head _, by simpa [guess] using passing_pad H x _ yes⟩
    next =>
      obtain ⟨y, hy, pass⟩ := ih _ _ hit
      unfold cut at pass
      rw [Resume.look_upd (none, none) _ rfl] at pass
      by_cases he : y.1 = x.1
      · rw [ite_eq_left he] at pass
        cases pass
      · rw [ite_eq_right he] at pass
        exact ⟨y, .tail _ hy, by simpa [guess, Ne.symm he] using pass⟩

theorem mass_witness (ps : List Nat) (F : Nat → Nat) (p : Nat) (hp : p ∈ ps)
    (eq : F p = 1) : 1 ≤ mass ps F := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp hp with rfl | mem
    · rw [eq]; omega
    · exact Nat.le_trans (ih mem) (Nat.le_add_left ..)

/-- Fix the packet shares and tag randomness. Only the target pad enters flightOf.
The hash and its key are fixed too. -/
theorem fixed_flight (nolimit : cfg.limit = none) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (bind : Binds (Devices.winit 8).names j wire)
    (P : Tape (BitVec (Wd d w)) (m+1)) (sm : Tape (BitVec (8*w)) m) :
    2^(8*w) * padMass (8*w) 8 (fun pads =>
      if hitOn hash k label wire S cfg checks pads
        (flightOf hash k (pads[j]?.getD 0) taps P sm) then 1 else 0) ≤ 7 * (2^(8*w))^8 := by
  let moves := fun a => S (viewOf (flightOf hash k a taps P sm))
  let xs := fun a => Foreign.soloList m label (Devices.winit 8).names wire (moves a)
  let G := fun p a => guess (hash k) p (xs a)
  let test := fun (ps : List (BitVec (8*w))) (p : Nat) =>
    if ps[p]? = some (G p (ps[j]?.getD 0)) then 1 else 0
  have hj := (binds_init _ _ bind).1
  have valid : ∀ p ∈ available j, p < 8 ∧ p ≠ j := by
    intro p mem
    refine ⟨List.mem_range.mp (List.mem_of_mem_erase mem), ?_⟩
    intro e
    subst p
    have notin : ∀ i : Fin 8, i.val ∉ available i.val := by decide
    exact notin ⟨j,hj⟩ mem
  refine Nat.le_trans (Nat.mul_le_mul_left _
    (pad_mono _ _ _ (fun ps => mass (available j) (test ps)) ?_)) ?_
  · intro ps count
    split
    next he =>
      have hp : ps[j]? = some (ps[j]?.getD 0) := by
        have hj' : j < ps.length := count.symm ▸ hj
        rw [List.getElem?_eq_getElem hj']
        rfl
      rw [hit_iff hash k label wire j S cfg checks nolimit hl routes bind ps count _ hp taps P sm,
          walk_short hash k label wire j S _ bind] at he
      obtain ⟨x, mem, pass⟩ := walk_guess _ _ _ _ he
      have hx := eligible (m := m) label wire j bind (moves (ps[j]?.getD 0)) x mem
      obtain ⟨lt, ne⟩ := valid _ hx
      have lp : x.1 < ps.length := by omega
      have ep := List.getElem?_eq_getElem lp
      rw [startPool, Resume.look_upd (none, none) _ rfl, ite_eq_right ne,
        look_commonPool ps x.1 _ ep] at pass
      apply mass_witness _ _ x.1 hx
      exact ite_eq_left (ep.trans pass)
    next => exact Nat.zero_le _
  · rw [pad_swap, ← mass_scale_left]
    have bound : ∀ p ∈ available j, 2^(8*w) *
        padMass (8*w) 8 (fun ps => test ps p) ≤ (2^(8*w))^8 :=
      fun p mem => Nat.le_of_eq (one_guess _ _ p j (valid _ mem).1 (valid _ mem).2 (G p))
    have le := Ticket.mass_mono_mem (available j) bound
    rw [mass_const, available, List.length_erase_of_mem (List.mem_range.mpr hj),
      List.length_range] at le
    exact le

/-- Average over any non-adaptive list of keys and both tapes of the attempt.
No incompleteness or universality assumption is needed for this particular event. -/
theorem seven_bound (nolimit : cfg.limit = none) (hl : label.length = 8)
    (routes : m + 1 ≤ 256) (bind : Binds (Devices.winit 8).names j wire) (keys : List K) :
    2^(8*w) * hitMass hash label wire j S cfg checks taps keys ≤ 7 * total d w m keys.length := by
  rw [← count_all (d := d) (w := w) (m := m) keys]
  unfold hitMass
  rw [← mass_scale_left, ← mass_scale_left keys _ 7]
  apply mass_mono
  intro k
  simp only [pad_swap, ← mass_scale_left]
  apply mass_mono
  intro P
  apply mass_mono
  intro sm
  rw [pad_const, Nat.mul_one]
  exact fixed_flight hash k label wire j S cfg checks taps nolimit hl routes bind P sm

/-- Three routes, one fixed round key, the actual reference hash, one target root.
The bound concerns earlier decisions on other names only. -/
theorem pilot3_foreign (key : Bytes) (T : View 1024 8 2 → List (Move 1024 8))
    (read : Tape Bool 3) (nolimit : cfg.limit = none) (hl : label.length = 8)
    (bind : Binds (Devices.winit 8).names j wire) :
    2^64 * hitMass pilot3Hash label wire j T cfg checks read [key] ≤
      7 * total 1024 8 2 1 :=
  seven_bound pilot3Hash label wire j T cfg checks read nolimit hl (by decide) bind [key]

/-- With at least one key the number of all outcomes is positive. -/
theorem total_positive (n : Nat) (hn : 0 < n) : 0 < total d w m n :=
  Nat.mul_pos hn (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.pow_pos (Nat.two_pow_pos _))))

/-- Explicit compressed-prefix version of FirstSeen.prefix_agree. -/
theorem prefix_short (H : RawB d w → BitVec (8*w)) (moves : List (Move d w))
    (nolimit : cfg.limit = none) (bind : Binds (Devices.winit 8).names j wire)
    (bst : State w) (s : Resume.Sys) (P : Pool w) (A : Agree (Devices.winit 8).names P bst.masks)
    (n : Nat) (rej : ∀ x ∈ runDecide (m := m) H cfg bst
      ((Foreign.foreignOf m label wire moves).take n), accepts x.2.1 = false) :
    let L := (Foreign.foreignOf m label wire moves).take n
    Agree (Devices.winit 8).names
      (walk H s P (thin (available j) (L.filterMap (Foreign.soloFor (Devices.winit 8).names)))).2.2
      (Foreign.stateRun (m := m) H cfg bst L).masks := by
  dsimp only
  rw [walk_thin]
  · exact prefix_agree H cfg nolimit _ bst s P A n rej
  · intro x hx hn
    obtain ⟨y, hy, hs⟩ := List.mem_filterMap.mp hx
    exact False.elim (hn (eligible (m := m) label wire j bind moves x
      (List.mem_filterMap.mpr ⟨y, List.mem_of_mem_take hy, hs⟩)))

section Examples
open Retry.Stray (mid)

/-- The receiver's stream for the small examples: the attempt 8 at the place 0, no limit. -/
def sample (xs : List (Move 1 1)) (ps : List (BitVec 8) := pads8) :=
  stream 1 zeroHash ⟨none, true⟩ lab ⟨numbered 8 ps, 0⟩ (inputsOf lab 8 Foreign.ff xs)

theorem positive_missed : foreignHit 8 (sample (mid 10 ++ h0)) = true := by decide

theorem positive_before : foreignHit 8 (sample (mid 9 ++ mid 9 ++ mid 10 ++ honestMoves 2 0)) =
    true := by decide

theorem incomplete_only : foreignHit 8 (sample h0) = false := by decide

theorem reject_then_late :
    let rs := sample (mid 8 ++ mid 10) [1,1,0,0,0,0,0,0]
    foreignHit 8 rs = false ∧ firstAccepted (decisions rs) = some 10 := by decide

theorem target_only :
    foreignHit 8 (sample (mid 8)) = false ∧
    firstAccepted (decisions (sample (mid 8))) = some 8 := by decide

/-- A deterministic foreign pad can invalidate the independent-sampling interpretation.
Here a fixed all-zero pair of shares always passes on the chosen zero pad. -/
theorem fixed_zero_passes :
    foreignHit 8 (sample (mid 9) [0,0,0,0,0,0,0,0]) = true ∧
    foreignHit 8 (sample (mid 9) [0,1,0,0,0,0,0,0]) = false := by decide

end Examples
end Retry.ForeignBound
