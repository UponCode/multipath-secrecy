import Boundaries

set_option autoImplicit false

/-! # Three root sendings with two points of adaptation: the bound (stage A3.3d)

The count of `ThreeRoots.fault` over one secret hash key and eight root masks drawn
independently and uniformly (`triples`), against a plan of `Boundaries`.

* Simulation without a limit. `modelOne`, `stageTwo`, `modelTwo`, `stageThree`: the reports and
  the input as computed from the public tags alone, assuming that a sent root accepted exactly
  when its first complete set is Alice's value with the honest tag, and that no unsent root
  accepted. The first report uses only the tag of 8, the second only the tags of 8 and 9.
* Charges on the simulated input. `c8`: a changed value passing at 8. `c9`: a complete set at 9
  on the first segment passing, whatever its value, or else a changed value passing; `c10` the
  same with the first two segments as the early part (`danger`). `distinct_cases`: an early set
  and a later first set at one root exclude each other, since a rejected early set spends the
  mask. `extras`: the first complete set at each of 11 to 15 guessing its own mask.
* `clean`: with no charge and no guess, the actual reports and input are the simulated ones and
  there is no fault; nothing is assumed of the simulation on a run that already has a fault.
  `book`: at every draw the fault indicator is at most the charges plus the guesses.
* Probability. `left_tag`: for each key, the masks of the other two sent roots are replaced by
  their public tags (a shift and `RootPair.tag_average`), so each charge is bounded for every
  fixed value of the other two tags; no uniformity of the key after an observation is assumed,
  and a future tag never enters an earlier choice. `one_target`: one term per sent root, a blind
  guess or a forgery. `cost_three`: at most `3 / 2^t` for 8, 9 and 10; `five`: at most `5 / 2^t`
  for 11 to 15. `draws_all`, `split_count`: the number of draws is `RootPair.total`.
* `triple_free`, `triple_limit`, `pilot3_three`: `2^t · triples ≤ 8 · total` without a limit
  and, through `ThreeRoots.triple_mono`, at every fixed limit, counting mode and starting
  counter; `8 / 2^64` for `IC-PILOT-3`. The bound is a sum and is not shown to be tight.
* Three flights. `flightsThree`: the second segment passes frames of the sendings under 8 or 9,
  the third of those under 8, 9 or 10, so earlier unread honest frames can arrive late;
  `three_inputs` shows that the segments are the moves applied to the three flights of
  `Attempt.flightOf`, and `pilot3_flights_three` gives the bound; `late_three` is an example.

Not claimed: four or more sendings; a value chosen after a report; adaptation within a segment;
feedback from states or child decisions; child names; secrecy; availability; delivery of
confirmations to Alice; restarts and stored state; a whole session.
-/

namespace Retry.ThreeRoots

open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Retry.PairLimit Retry.RootFeedback
open Retry.Boundaries Counting
open WC (mass words tag)

variable {d w m : Nat} {K : Type}
variable (H : Hash d w) (P : Plan d w m) (ps : List (Pad w))
  (u v t : Pad w)

/-- The first complete set under the name `i` in `xs`. -/
def found (xs : Inputs) (i : Nat) := scan d w m P.label i xs

/-- Alice's result under `i` if the first complete set there is her value `x` with the tag `u`,
and nothing otherwise. -/
def authentic (i : Nat) (x : Raw d w) (u : Pad w) (xs : Inputs) : Answers d w :=
  if found P xs i = some (x,u) then [legitimate i x] else []

/-- The first report computed from the tag of 8. -/
def modelOne :=
  showRoots (fun _ => true)
    (fun i => if i = 8 then authentic P 8 P.x u (P.first u) else [])
    (sets d w m P.label (P.first u))

/-- The first two segments with the computed first report. -/
def stageTwo := P.first u ++ P.second u (modelOne P u) v

/-- The second report computed from the tags of 8 and 9. -/
def modelTwo :=
  let xs := stageTwo P u v
  showRoots (fun _ => true)
    (fun i => if i = 8 then authentic P 8 P.x u xs else
      if i = 9 then authentic P 9 P.y v xs else [])
    (sets d w m P.label xs)

/-- The whole input with both computed reports. -/
def stageThree := stageTwo P u v ++ P.third u (modelOne P u) v (modelTwo P u v) t

/-- With the mask `a`: an early complete set that passes, whatever its value, or, without one,
a later first set with a changed value that passes. -/
def danger (a : Pad w) (x : Raw d w) (early full : Option (Bundle d w)) : Bool :=
  match early with
  | some z => decide (tag H a z.1 = z.2)
  | none => risk H a x full

/-- The charge of 8 on the simulated input. -/
def c8 (a : Pad w) (v t : Pad w) :=
  risk H a P.x (found P (stageThree P (tag H a P.x) v t) 8)

/-- The charge of 9: early on the first segment, or later on the simulated input. -/
def c9 (u : Pad w) (b : Pad w) (t : Pad w) :=
  danger H b P.y (found P (P.first u) 9) (found P (stageThree P u (tag H b P.y) t) 9)

/-- The charge of 10: early on the first two segments, or later on the simulated input. -/
def c10 (u v : Pad w) (c : Pad w) :=
  danger H c P.z (found P (stageTwo P u v) 10) (found P (stageThree P u v (tag H c P.z)) 10)

/-- A completed first set stays when input is appended. -/
theorem stays (i : Nat) {xs ys : Inputs} (pr : xs <+: ys) {z : Bundle d w}
    (hx : found P xs i = some z) : found P ys i = some z := by
  obtain ⟨zs,rfl⟩ := pr
  exact scan_prefix i P.label _ _ _ hx

/-- Without a limit, the acceptances at a root are what its mask makes of its first set. -/
theorem root_eq (len : ps.length = 8) (i j : Nat) (hi : i = 8+j) (hj : j < 8)
    (a : Pad w) (get : ps[j]? = some a) (xs : Inputs) :
    checkpoint H P none ps xs i = checkOne H i (some a) (found P xs i) := by
  subst i
  exact root_rx H P.strict P.label P.checks m ps xs j a len get hj

/-- Without a limit, no acceptance at a root on an input means none on a prefix. -/
theorem before_empty (len : ps.length = 8) {xs ys : Inputs} (pr : xs <+: ys) (i : Nat)
    (lo : 8 ≤ i) (hi : i < 16) (e : checkpoint H P none ps ys i = []) :
    checkpoint H P none ps xs i = [] := by
  obtain ⟨zs,rfl⟩ := pr
  let j := i-8
  have lt : j < ps.length := by unfold j; omega
  rw [show i = 8+j by unfold j; omega] at e ⊢
  exact nil_back (reply_prefix H P.strict P.label P.checks m ps len j (by omega)
    ps[j] (List.getElem?_eq_getElem lt) xs zs) e

/-- Without a charge at a sent root, its acceptances on a prefix are `authentic`. -/
theorem exact_prior (len : ps.length = 8) (i j : Nat) (hi : i = 8+j) (hj : j < 8)
    (a : Pad w) (get : ps[j]? = some a) (x : Raw d w)
    {xs ys : Inputs} (pr : xs <+: ys) (ok : risk H a x (found P ys i) = false) :
    checkpoint H P none ps xs i = authentic P i x (tag H a x) xs := by
  rw [root_eq H P ps len i j hi hj a get]
  apply clean_answer
  cases hx : found P xs i with
  | none => rfl
  | some z => rw [stays P i pr hx] at ok; exact ok

/-- Without `danger`, nothing is accepted on the early part and no changed value passes later:
a rejected early set spends the mask. -/
theorem distinct_cases (len : ps.length = 8) (i j : Nat) (hi : i = 8+j) (hj : j < 8)
    (a : Pad w) (get : ps[j]? = some a) (x : Raw d w)
    {xs ys : Inputs} (pr : xs <+: ys)
    (ok : danger H a x (found P xs i) (found P ys i) = false) :
    checkpoint H P none ps xs i = [] ∧ risk H a x (found P ys i) = false := by
  rw [root_eq H P ps len i j hi hj a get]
  unfold danger at ok
  cases hx : found P xs i with
  | none => rw [hx] at ok; exact ⟨rfl,ok⟩
  | some z =>
    rw [hx] at ok
    have h : tag H a z.1 ≠ z.2 := of_decide_eq_false ok
    rw [stays P i pr hx]
    simp [risk,checkOne,h]

/-- Without a limit, the report is `showRoots` of the sets and of the root acceptances. -/
theorem rebuild (len : ps.length = 8) (xs : Inputs) (a : Nat → Answers d w)
    (ha : ∀ i, 8 ≤ i → i < 16 → a i = checkpoint H P none ps xs i) :
    report (readAt H P none ps xs) = showRoots (fun _ => true) a (sets d w m P.label xs) := by
  unfold readAt readRows sets startState
  rw [stream_trace]
  symm
  apply reconstruct
  · intro i hi
    cases he : maskOf (numbered 8 ps) i with
    | none => rfl
    | some b => have e := maskOf_numbered ps 8 i b he; omega
  · intro i hi
    have b := (of_decide_eq_true hi : 8 ≤ i ∧ i < 16)
    let j := i-8
    have hj : j < 8 := by unfold j; omega
    have lt : j < ps.length := by omega
    have e := (agree_init ps len).1 j (.root j) (Devices.roots_at 8 j hj)
    rw [look_commonPool ps j ps[j] (List.getElem?_eq_getElem lt)] at e
    change maskOf (numbered 8 ps) (8+j) = some ps[j] at e
    rw [show 8+j = i by unfold j; omega] at e
    dsimp only
    rw [e]; rfl
  · intro i hi
    have b := (of_decide_eq_true hi : 8 ≤ i ∧ i < 16)
    have e := ha i b.1 b.2
    unfold checkpoint readAt readRows startState at e
    rw [stream_trace] at e
    exact e

/-- With the honest tags, no charge at 8, 9 and 10 and no acceptance at 11 to 15 on the
simulated input, both reports and the input are the simulated ones, and there is no fault. -/
theorem clean (len : ps.length = 8) (a b c : Pad w)
    (pa : ps[0]? = some a) (pb : ps[1]? = some b) (pc : ps[2]? = some c)
    (ta : u = tag H a P.x) (tb : v = tag H b P.y) (tc : t = tag H c P.z)
    (ha : c8 H P a v t = false) (hb : c9 H P u b t = false) (hc : c10 H P u v c = false)
    (rest : ∀ i, 11 ≤ i → i < 16 → checkpoint H P none ps (stageThree P u v t) i = []) :
    fault H P none ps u v t = false := by
  have p : P.first u <+: stageTwo P u v := List.prefix_append _ _
  have q : stageTwo P u v <+: stageThree P u v t := List.prefix_append _ _
  unfold c8 at ha
  unfold c9 at hb
  unfold c10 at hc
  rw [← ta] at ha
  rw [← tb] at hb
  rw [← tc] at hc
  obtain ⟨early9,rb⟩ := distinct_cases H P ps len 9 1 rfl (by decide) b pb P.y (p.trans q) hb
  obtain ⟨early10,rc⟩ := distinct_cases H P ps len 10 2 rfl (by decide) c pc P.z q hc
  have a1 := exact_prior H P ps len 8 0 rfl (by decide) a pa P.x (p.trans q) ha
  have a2 := exact_prior H P ps len 8 0 rfl (by decide) a pa P.x q ha
  have b2 := exact_prior H P ps len 9 1 rfl (by decide) b pb P.y q rb
  rw [← ta] at a1 a2
  rw [← tb] at b2
  have r1 : firstReport H P none ps u = modelOne P u := by
    apply rebuild H P ps len
    intro i lo hi
    split
    next e => subst i; exact a1.symm
    next ne =>
      symm
      by_cases e : i = 9
      · subst i; exact early9
      by_cases f : i = 10
      · subst i; exact before_empty H P ps len p _ lo hi early10
      exact before_empty H P ps len (p.trans q) i lo hi (rest i (by omega) hi)
  have eq2 : two H P none ps u v = stageTwo P u v := by
    unfold two
    rw [r1]; rfl
  have r2 : report (readAt H P none ps (stageTwo P u v)) = modelTwo P u v := by
    apply rebuild H P ps len
    intro i lo hi
    split
    next e => subst i; exact a2.symm
    next ne =>
      split
      next e => subst i; exact b2.symm
      next ne9 =>
        symm
        by_cases f : i = 10
        · subst i; exact early10
        exact before_empty H P ps len q i lo hi (rest i (by omega) hi)
  have eq3 : three H P none ps u v t = stageThree P u v t := by
    unfold three
    rw [r1,eq2,r2]; rfl
  simp [fault,eq3,eq2,early9,early10]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [root_eq H P ps len 8 0 rfl (by decide) a pa]
    exact safe_mismatch H 8 a _ _ ha
  · rw [root_eq H P ps len 9 1 rfl (by decide) b pb]
    exact safe_mismatch H 9 b _ _ rb
  · rw [root_eq H P ps len 10 2 rfl (by decide) c pc]
    exact safe_mismatch H 10 c _ _ rc
  · intro i hi; exact rest _ (by omega) (by omega)

/-- The mask that the first complete set at `11 + p` on the simulated input needs to pass. -/
def guess (p : Nat) :=
  match found P (stageThree P u v t) (11+p) with
  | none => (0 : Pad w)
  | some z => H z.1 ^^^ z.2

/-- The number of the five masks of 11 to 15 that equal their `guess`. -/
def extras (tail : List (Pad w)) :=
  mass (List.range 5) (fun p => if tail[p]? = some (guess H P u v t p) then 1 else 0)

/-- With no right guess, nothing is accepted at 11 to 15 on the simulated input. -/
theorem extra_zero (a b c : Pad w) (tail : List (Pad w)) (len : tail.length = 5)
    (h : extras H P u v t tail = 0) :
    ∀ i, 11 ≤ i → i < 16 →
      checkpoint H P none (a::b::c::tail) (stageThree P u v t) i = [] := by
  intro i lo hi
  let p := i-11
  have hp : p < 5 := by unfold p; omega
  have lt : p < tail.length := by omega
  have idx : (a::b::c::tail)[p+3]? = some tail[p] := by
    rw [List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_cons_succ,
      List.getElem?_eq_getElem lt]
  rw [show i = 11+p by unfold p; omega]
  rw [root_eq H P _ (by simp [len]) (11+p) (p+3) (by omega) (by omega) _ idx]
  cases he : found P (stageThree P u v t) (11+p) with
  | none => rfl
  | some z =>
    have ne : tag H tail[p] z.1 ≠ z.2 := by
      intro e
      have ep : tail[p] = H z.1 ^^^ z.2 := by
        rw [← e,tag,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
      have enough : 1 ≤ extras H P u v t tail := by
        apply mass_witness _ _ p (List.mem_range.mpr hp)
        simp [guess,he,ep,List.getElem?_eq_getElem lt]
      omega
    simp [checkOne,ne]

/-- The three charges with the honest tags. -/
def charges (a b c : Pad w) :=
  flag (c8 H P a (tag H b P.y) (tag H c P.z)) +
  flag (c9 H P (tag H a P.x) b (tag H c P.z)) +
  flag (c10 H P (tag H a P.x) (tag H b P.y) c)

/-- At every draw without a limit, the fault indicator is at most the charges plus the guesses. -/
theorem book (a b c : Pad w) (tail : List (Pad w)) (len : tail.length = 5) :
    flag (fault H P none (a::b::c::tail) (tag H a P.x) (tag H b P.y) (tag H c P.z)) ≤
      charges H P a b c + extras H P (tag H a P.x) (tag H b P.y) (tag H c P.z) tail := by
  let u := tag H a P.x
  let v := tag H b P.y
  let t := tag H c P.z
  let ps := a::b::c::tail
  have ub : flag (fault H P none ps u v t) ≤ 1 := by unfold flag; split <;> omega
  change flag (fault H P none ps u v t) ≤
    flag (c8 H P a v t) + flag (c9 H P u b t) + flag (c10 H P u v c) + extras H P u v t tail
  by_cases h : extras H P u v t tail = 0
  · cases e1 : c8 H P a v t with
    | true => change _ ≤ 1 + _ + _ + _; omega
    | false =>
      cases e2 : c9 H P u b t with
      | true => change _ ≤ 0 + 1 + _ + _; omega
      | false =>
        cases e3 : c10 H P u v c with
        | true => change _ ≤ 0 + 0 + 1 + _; omega
        | false =>
          have good := clean H P ps u v t (by simp [ps,len]) a b c rfl rfl rfl rfl rfl rfl
            e1 e2 e3 (extra_zero H P u v t a b c tail len h)
          rw [good]
          exact Nat.zero_le _
  · omega

/-- The guesses at 11 to 15 cost at most five terms. -/
theorem five :
    2^(8*w) * padMass (8*w) 5 (extras H P u v t) ≤ 5 * (2^(8*w))^5 := by
  unfold extras
  rw [pad_swap, ← mass_scale_left]
  have h : ∀ p ∈ List.range 5, 2^(8*w) *
      padMass (8*w) 5 (fun ps => if ps[p]? = some (guess H P u v t p) then 1 else 0)
        ≤ (2^(8*w))^5 :=
    fun p mem => Nat.le_of_eq (one_guess _ _ p 5 (List.mem_range.mp mem)
      (Nat.ne_of_lt (List.mem_range.mp mem)) (fun _ => guess H P u v t p))
  have le := Ticket.mass_mono_mem (List.range 5) h
  rw [mass_const, List.length_range] at le
  exact le

/-- The sum over keys and the three masks of 8, 9 and 10. -/
def avg3 (ks : List K) (F : K → Pad w → Pad w → Pad w → Nat) :=
  mass ks fun k => mass (words (8*w)) fun a => mass (words (8*w)) fun b =>
    mass (words (8*w)) fun c => F k a b c

/-- The number of draws of a key and three masks. -/
def draws (w n : Nat) := 2^(8*w) * twoTotal w n

/-- For each key, the first and third masks are replaced by their tags: a bound for every fixed
pair of those tags gives the bound over the draw. -/
theorem left_tag (ks : List K) (h : K → Hash d w) (x z : Raw d w)
    (F : K → Pad w → Pad w → Pad w → Nat)
    (le : ∀ u t, 2^(8*w) * mass ks (fun k => mass (words (8*w)) (fun b => F k u b t))
      ≤ ks.length * 2^(8*w)) :
    2^(8*w) * avg3 ks (fun k a b c => F k (tag (h k) a x) b (tag (h k) c z)) ≤
      draws w ks.length := by
  let G := fun k u => mass (words (8*w)) fun b =>
    mass (words (8*w)) fun c => F k u b (tag (h k) c z)
  have shift : ∀ k, mass (words (8*w)) (fun a => G k (tag (h k) a x)) =
      mass (words (8*w)) (G k) := fun k => xor_mass (h k x) (G k)
  change 2^(8*w) * mass ks (fun k => mass (words (8*w)) (fun a => G k (tag (h k) a x))) ≤ _
  rw [mass_congr ks shift,mass_swap ks _ G,← mass_scale_left]
  have e := mass_mono (words (8*w)) (fun u => tag_average ks h z (fun k b t => F k u b t) (le u))
  rw [mass_const,WC.words_length] at e
  exact e

variable {keys : List K} {share : Nat} {hash : K → Hash d w}
  (xu : AuthRound.ExactXU keys hash share)

include xu in
/-- One term for a sent root: a blind guess when its set came early, a forgery otherwise. -/
theorem one_target (x : Raw d w) (early : Option (Bundle d w))
    (full : Pad w → Option (Bundle d w)) :
    2^(8*w) * mass keys (fun k => mass (words (8*w)) (fun a =>
      flag (danger (hash k) a x early (full (tag (hash k) a x))))) ≤
        keys.length * 2^(8*w) := by
  cases early with
  | none => exact risk_bound xu x full
  | some z =>
    have one : ∀ k, mass (words (8*w))
        (fun b => flag (decide (tag (hash k) b z.1 = z.2))) = 1 := by
      intro k
      have reduce : ∀ b, flag (decide (tag (hash k) b z.1 = z.2)) =
          (if hash k z.1 ^^^ b = z.2 then 1 else 0) := by
        intro b
        change flag (decide (hash k z.1 ^^^ b = z.2)) = _
        by_cases e : hash k z.1 ^^^ b = z.2 <;> simp [flag,e]
      rw [mass_congr _ reduce, xor_mass (hash k z.1) (fun x => if x = z.2 then 1 else 0),
        one_word]
    simp only [danger,one,mass_const,Nat.mul_one,Nat.mul_comm]
    exact Nat.le_refl _

include xu in
/-- The charges of 8, 9 and 10 cost at most three terms. -/
theorem cost_three :
    2^(8*w) * avg3 keys (fun k => charges (hash k) P) ≤ 3 * draws w keys.length := by
  have ha := left_tag keys hash P.y P.z (fun k v a t => flag (c8 (hash k) P a v t))
    (fun v t => risk_bound xu P.x (fun u => found P (stageThree P u v t) 8))
  have hb := left_tag keys hash P.x P.z (fun k u b t => flag (c9 (hash k) P u b t))
    (fun u t => one_target xu P.y (found P (P.first u) 9)
      (fun v => found P (stageThree P u v t) 9))
  have hc := left_tag keys hash P.x P.y (fun k u c v => flag (c10 (hash k) P u v c))
    (fun u v => one_target xu P.z (found P (stageTwo P u v) 10)
      (fun t => found P (stageThree P u v t) 10))
  unfold avg3 at ha hc
  rw [mass_congr keys (fun k => mass_swap _ _ (fun b a => mass (words (8*w))
    (fun c => flag (c8 (hash k) P a (tag (hash k) b P.y) (tag (hash k) c P.z)))))] at ha
  rw [mass_congr keys (fun k => mass_congr (words (8*w)) (fun a =>
    mass_swap _ _ (fun c b => flag (c10 (hash k) P (tag (hash k) a P.x)
      (tag (hash k) b P.y) c))))] at hc
  simp only [charges,avg3,mass_add,Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc)
    (by omega)

/-- `avg3` is monotone. -/
theorem avg3_mono (ks : List K) (F G : K → Pad w → Pad w → Pad w → Nat)
    (h : ∀ k a b c, F k a b c ≤ G k a b c) : avg3 ks F ≤ avg3 ks G :=
  mass_mono _ fun k => mass_mono _ fun a => mass_mono _ fun b => mass_mono _ fun c => h k a b c

/-- The draws of `triples` are `RootPair.total`. -/
theorem draws_all (ks : List K) :
    avg3 (w := w) ks (fun _ _ _ _ => padMass (8*w) 5 (fun _ => 1)) =
      RootPair.total w ks.length := by
  simp only [avg3,pad_const,Nat.mul_one,mass_const,WC.words_length,RootPair.total]
  rw [RootPair.eight,show (2^(8*w))^6 = 2^(8*w) * (2^(8*w))^5 from Nat.pow_succ']

/-- `RootPair.total` splits into the five further masks and `draws`. -/
theorem split_count (n : Nat) : RootPair.total w n = (2^(8*w))^5 * draws w n := by
  rw [RootPair.split_total,show (2^(8*w))^6 = (2^(8*w))^5 * 2^(8*w) from Nat.pow_succ _ _,
    Nat.mul_assoc,draws]

/-- A constant factor comes out of `avg3`. -/
theorem scale3 (ks : List K) (F : K → Pad w → Pad w → Pad w → Nat) (c : Nat) :
    avg3 ks (fun k a b z => c * F k a b z) = c * avg3 ks F := by
  simp only [avg3,mass_scale_left]

/-- `avg3` is additive. -/
theorem add3 (ks : List K) (F G : K → Pad w → Pad w → Pad w → Nat) :
    avg3 ks (fun k a b c => F k a b c + G k a b c) = avg3 ks F + avg3 ks G := by
  simp only [avg3,mass_add]

include xu in
/-- Without a limit, for an exact XOR-universal family, the fault has probability at most
`8 / 2^t`. -/
theorem triple_free :
    2^(8*w) * triples P none keys hash ≤ 8 * RootPair.total w keys.length := by
  let F := fun k => charges (hash k) P
  let G := fun k a b c => padMass (8*w) 5
    (extras (hash k) P (tag (hash k) a P.x) (tag (hash k) b P.y) (tag (hash k) c P.z))
  have decomp : triples P none keys hash ≤
      avg3 keys (fun k a b c => (2^(8*w))^5 * F k a b c + G k a b c) := by
    unfold triples avg2
    apply avg3_mono
    intro k a b c
    rw [← pad_const,← pad_add]
    exact pad_mono _ _ _ _ (book _ _ a b c)
  have others : 2^(8*w) * avg3 keys G ≤ 5 * RootPair.total w keys.length := by
    rw [← scale3,← draws_all (ks := keys),← scale3]
    apply avg3_mono
    intro k a b c
    rw [pad_const,Nat.mul_one]
    exact five _ _ _ _ _
  have targets : 2^(8*w) * ((2^(8*w))^5 * avg3 keys F) ≤ 3 * RootPair.total w keys.length := by
    rw [split_count,Nat.mul_left_comm,Nat.mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (cost_three P xu)
  rw [add3,scale3] at decomp
  have r := Nat.mul_le_mul_left (2^(8*w)) decomp
  rw [Nat.mul_add] at r
  exact Nat.le_trans r
    (Nat.le_trans (Nat.add_le_add targets others) (Nat.le_of_eq (Nat.add_mul 3 5 _).symm))

include xu in
/-- At any fixed limit, the fault has probability at most `8 / 2^t`. -/
theorem triple_limit (cap : Option Nat) :
    2^(8*w) * triples P cap keys hash ≤ 8 * RootPair.total w keys.length :=
  Nat.le_trans (Nat.mul_le_mul_left _ (triple_mono P (PairLimit.top cap) keys hash))
    (triple_free P xu)

/-- `IC-PILOT-3`, three sendings, two points of adaptation, any fixed limit, counting mode and
starting counter: at most `8 / 2^64`. -/
theorem pilot3_three (B : Plan 1024 8 2) (cap : Option Nat) :
    2^64 * triples B cap (byteKeys 1064) pilot3Hash ≤
      8 * RootPair.total 8 (byteKeys 1064).length :=
  triple_limit B pilot3_xu cap

/-! ## Three flights -/

/-- A move on the sending under 8, under 9 or under 10. -/
abbrev ChoiceOfThree (d w : Nat) := Sum (Move d w) (Sum (Move d w) (Move d w))

/-- The inputs of a list of moves, each applied to its sending. -/
def interleaveThree (label : Bytes) (f g h : Flight d w m) (xs : List (ChoiceOfThree d w)) :
    Inputs :=
  xs.filterMap (Sum.elim (realize label 8 f) (Sum.elim (realize label 9 g) (realize label 10 h)))

variable (strict : Bool) (label : Bytes) (checks : Nat)

/-- The plan of three flights: the first segment is moves on the sending under 8, the second on
8 or 9, the third on 8, 9 or 10, so an unread honest frame of an earlier sending can be passed
late without its bytes being known. The strategy gets the views of the sendings made so far and
the reports. -/
def flightsThree (D E F : DataFlight d w m) (A : View d w m → List (Move d w))
    (B : View d w m → Report d w → View d w m → List (ChoiceOf d w))
    (C : View d w m → Report d w → View d w m → Report d w → View d w m →
      List (ChoiceOfThree d w)) : Plan d w m :=
  ⟨label,strict,checks,Multipath.combine D.packets,Multipath.combine E.packets,
   Multipath.combine F.packets,
   fun u => inputsOf label 8 (asFlight D u) (A (viewOf (asFlight D u))),
   fun u r v => interleave label (asFlight D u) (asFlight E v)
     (B (viewOf (asFlight D u)) r (viewOf (asFlight E v))),
   fun u r v q t => interleaveThree label (asFlight D u) (asFlight E v) (asFlight F t)
     (C (viewOf (asFlight D u)) r (viewOf (asFlight E v)) q (viewOf (asFlight F t)))⟩

/-- With the honest tags, the three segments of `flightsThree` are the inputs of the moves
applied to the three flights `flightOf` makes, each move to the sending it names. -/
theorem three_inputs (D E F : DataFlight d w m) (A : View d w m → List (Move d w))
    (B : View d w m → Report d w → View d w m → List (ChoiceOf d w))
    (C : View d w m → Report d w → View d w m → Report d w → View d w m →
      List (ChoiceOfThree d w))
    (a b c : Pad w) (r q : Report d w) :
    let Q := flightsThree strict label checks D E F A B C
    let f := flightOf (fun _ : Unit => H) () a D.taps D.packets D.masks
    let g := flightOf (fun _ : Unit => H) () b E.taps E.packets E.masks
    let h := flightOf (fun _ : Unit => H) () c F.taps F.packets F.masks
    Q.first (tag H a Q.x) = inputsOf label 8 f (A (viewOf f)) ∧
    Q.second (tag H a Q.x) r (tag H b Q.y) =
      interleave label f g (B (viewOf f) r (viewOf g)) ∧
    Q.third (tag H a Q.x) r (tag H b Q.y) q (tag H c Q.z) =
      interleaveThree label f g h (C (viewOf f) r (viewOf g) q (viewOf h)) := by
  intro Q f g h
  have l8 : realize label 8 (asFlight D (tag H a Q.x)) = realize label 8 f := by
    funext mv; cases mv <;> rfl
  have l9 : realize label 9 (asFlight E (tag H b Q.y)) = realize label 9 g := by
    funext mv; cases mv <;> rfl
  have l10 : realize label 10 (asFlight F (tag H c Q.z)) = realize label 10 h := by
    funext mv; cases mv <;> rfl
  refine ⟨?_,?_,?_⟩
  · change List.filterMap (realize label 8 (asFlight D (tag H a Q.x))) (A (viewOf f)) = _
    rw [l8]; rfl
  · change interleave label (asFlight D (tag H a Q.x)) (asFlight E (tag H b Q.y))
      (B (viewOf f) r (viewOf g)) = _
    unfold interleave
    rw [l8,l9]
  · change interleaveThree label (asFlight D (tag H a Q.x)) (asFlight E (tag H b Q.y))
      (asFlight F (tag H c Q.z)) (C (viewOf f) r (viewOf g) q (viewOf h)) = _
    unfold interleaveThree
    rw [l8,l9,l10]

/-- `IC-PILOT-3` with three flights, mixed moves and any fixed limit: at most `8 / 2^64`, for
every triple of fixed value shares and tag-splitting masks. -/
theorem pilot3_flights_three (D E F : DataFlight 1024 8 2)
    (A : View 1024 8 2 → List (Move 1024 8))
    (B : View 1024 8 2 → Report 1024 8 → View 1024 8 2 → List (ChoiceOf 1024 8))
    (C : View 1024 8 2 → Report 1024 8 → View 1024 8 2 → Report 1024 8 → View 1024 8 2 →
      List (ChoiceOfThree 1024 8)) (cap : Option Nat) :
    2^64 * triples (flightsThree strict label checks D E F A B C) cap (byteKeys 1064)
      pilot3Hash ≤ 8 * RootPair.total 8 (byteKeys 1064).length :=
  pilot3_three _ cap

section Examples

/-- Three unread sendings: route 0 of 8 first; routes 0 and 1 of 9; then the unread route 1 of
8, late, and both routes of 10. -/
def lateThree : Plan 1 1 1 :=
  flightsThree true lab 0 blind blind blind (fun _ => honestMoves 1 0)
    (fun _ _ _ => [.inr (.pass 0 (.shift 0) (.shift 0)), .inr (.pass 1 (.shift 0) (.shift 0))])
    (fun _ _ _ _ _ => [.inl (.pass 1 (.shift 0) (.shift 0)),
      .inr (.inr (.pass 0 (.shift 0) (.shift 0))), .inr (.inr (.pass 1 (.shift 0) (.shift 0)))])

/-- With limit 3: an empty first report, 9 in the second, 8 completed late, then 10; no fault. -/
theorem late_three :
    compact (firstReport zeroHash lateThree (some 3) zeros 0) = [] ∧
    compact (report (readAt zeroHash lateThree (some 3) zeros
      (two zeroHash lateThree (some 3) zeros 0 0))) = [(9,4)] ∧
    codes lateThree (some 3) = [(9,4),(8,4),(10,4)] ∧
    fault zeroHash lateThree (some 3) zeros 0 0 0 = false := by decide

end Examples
end Retry.ThreeRoots
