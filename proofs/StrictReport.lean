import RootFeedback

set_option autoImplicit false

/-!
# The strict receiver's root report from the input and the root acceptances

In strict counting every complete set under a name below `2^31` costs one check while the limit
is not reached, whatever its outcome; a set under a name from `2^31` costs nothing. So the point
where the limit is reached is a function of the complete sets, the starting counter and the
limit (`paid`, `denied`, `tally`). Before that point the receiver decides as without a limit
(`split_report`, `same_accepts`); from it on, every root decision is `limit` and no mask is spent
(`blocked`, `blocked_report`).

For a start from an empty buffer with exactly the eight masks under 8 to 15, and for any input,
any hash, any mask values, any starting counter and any limit, no limit included:
* `from_bytes`: the ordered root report is `predictStrict` of the complete sets of the input and
  of the eight lists of acceptances under 8 to 15, and the counter after the last decision is
  `tally` of the sets. No state, mask value, hash or decision under another name is an argument.
* `same_report`: two hashes and two lists of masks with the same input and the same acceptances
  at the roots give the same report.
* `refusal_codes`: the names and codes of the report (`status`, which drops the material) are
  `publicCodes` of the sets and of eight bits, "something was accepted under this root".

The bits and the accepted material carry information of their own: nothing here says that they
are public, secret or visible on the network, and the full report needs the accepted material
with its confirmation frames. In loose counting the codes are not such a function:
`loose_differs` gives one input, the same masks, limit 3 and two toy hashes with the same
acceptances at the roots and different codes; `strict_equal` is that example in strict counting.
Further examples: a starting counter above the limit (`starts_over`), a repeat before the limit
(`repeat_before_stop`), a name from `2^31` (`reserved_name`). The statement is about the strict
reference receiver; it changes no default of the bench.
-/

namespace Retry.StrictReport

open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Retry.PairLimit Retry.RootFeedback

variable {d w m : Nat}
variable (cap : Option Nat) (H : Hash d w)

/-- The counter after a set under the name `n` before the limit, in strict counting: one more
for a name below `2^31`, unchanged from `2^31`. -/
def charge (c n : Nat) := if 2^31 ≤ n then c else count c

/-- Tuples processed before the cut. Invalid names do not consume a check. -/
def paid : Nat → Tests d w m → Tests d w m
  | _, [] => []
  | c, (n,t)::xs =>
    if atLimit ⟨cap,true⟩ c then [] else (n,t)::paid (charge c n) xs

/-- The report of sets decided at the limit: `limit` under every root name. -/
def stoppedReport : Tests d w m → Report d w
  | [] => []
  | (n,_)::xs =>
    if root n then (n,Decision.limit)::stoppedReport xs else stoppedReport xs

/-- The root decisions from the cut on, all `limit`. -/
def denied : Nat → Tests d w m → Report d w
  | _, [] => []
  | c, (n,t)::xs =>
    if atLimit ⟨cap,true⟩ c then stoppedReport ((n,t)::xs) else denied (charge c n) xs

/-- The counter after the sets, computed from their names alone. -/
def tally : Nat → Tests d w m → Nat
  | c, [] => c
  | c, (n,_)::xs =>
    if atLimit ⟨cap,true⟩ c then c else tally (charge c n) xs

/-- Without a limit, strict counting moves the counter by `charge`, whatever the decision. -/
theorem free_counter (s : State w) (n : Nat) (t : Tuple d w m) :
    (decideRound (m := m) H ⟨none,true⟩ s n t).2.checks = charge s.checks n := by
  by_cases hi : 2^31 ≤ n
  · simp [charge,decideRound,hi]
  cases hm : maskOf s.masks n with
  | none =>
    rw [decide_noMask H ⟨none,true⟩ s n t (by omega) (by simp [atLimit]) hm]
    simp [charge,hi]
  | some a =>
    rw [decide_check H ⟨none,true⟩ s n t (by omega) rfl a hm]
    cases Pilot.receiveVeiled H a (firsts t) (seconds t) <;> simp [charge,hi]

/-- At the limit, strict counting answers `noChildren` from `2^31` and `limit` below, and keeps
the state. -/
theorem blocked (s : State w) (n : Nat) (t : Tuple d w m)
    (hc : atLimit ⟨cap,true⟩ s.checks = true) :
    decideRound (m := m) H ⟨cap,true⟩ s n t =
      (if 2^31 ≤ n then Decision.noChildren else Decision.limit, s) := by
  by_cases hi : 2^31 ≤ n <;> simp [decideRound,hi,hc]

/-- At the limit the report is `stoppedReport`. -/
theorem blocked_report (s : State w) (xs : Tests d w m)
    (hc : atLimit ⟨cap,true⟩ s.checks = true) :
    report (runDecide (m := m) H ⟨cap,true⟩ s xs) = stoppedReport xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,t⟩ := x
    rw [runDecide,report,stoppedReport]
    dsimp only
    rw [blocked cap H s n t hc]
    dsimp only
    rw [ih]
    by_cases hr : root n = true
    · have e := (of_decide_eq_true hr : 8 ≤ n ∧ n < 16)
      rw [ite_eq_right (show ¬2^31 ≤ n by omega)]
    · simp [hr]

/-- In strict counting the report at a limit is the report without a limit on the sets before
the cut, followed by `limit` at every root from the cut on. -/
theorem split_report (s : State w) (xs : Tests d w m) :
    report (runDecide (m := m) H ⟨cap,true⟩ s xs) =
      report (runDecide (m := m) H ⟨none,true⟩ s (paid cap s.checks xs)) ++
        denied cap s.checks xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,t⟩ := x
    cases h : atLimit ⟨cap,true⟩ s.checks with
    | true =>
      rw [blocked_report cap H s _ h,paid,denied,ite_eq_left h,ite_eq_left h]
      rfl
    | false =>
      have e := ih (decideRound (m := m) H ⟨none,true⟩ s n t).2
      rw [free_counter] at e
      simp only [paid,denied,h,Bool.false_eq_true,ite_false]
      rw [runDecide,runDecide,report,report]
      dsimp only
      rw [free_step (m := m) ⟨cap,true⟩ H s h n t]
      change (if root n then _ else _) = _
      simp only [free]
      rw [e]
      split <;> rfl

/-- In strict counting the acceptances at a limit are those without a limit on the sets before
the cut. -/
theorem same_accepts (s : State w) (xs : Tests d w m) (i : Nat) :
    PairLimit.seen H ⟨cap,true⟩ s xs i =
      PairLimit.seen H ⟨none,true⟩ s (paid cap s.checks xs) i := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,t⟩ := x
    cases h : atLimit ⟨cap,true⟩ s.checks with
    | true =>
      rw [stopped H _ s _ _ h,paid,ite_eq_left h]
      rfl
    | false =>
      have e := ih (decideRound (m := m) H ⟨none,true⟩ s n t).2
      unfold PairLimit.seen at e ⊢
      rw [free_counter] at e
      simp only [paid,h,Bool.false_eq_true,ite_false]
      rw [runDecide,runDecide,answers,answers]
      dsimp only
      rw [free_step (m := m) ⟨cap,true⟩ H s h n t]
      simp only [free]
      rw [e]

/-- The counter of the last row, or `c` when there is none. -/
def lastChecks : Nat → Rows d w → Nat
  | c, [] => c
  | _, (_,_,s)::rs => lastChecks s.checks rs

/-- In strict counting the last counter is `tally` of the sets. -/
theorem counter (s : State w) (xs : Tests d w m) :
    lastChecks s.checks (runDecide (m := m) H ⟨cap,true⟩ s xs) = tally cap s.checks xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,t⟩ := x
    rw [runDecide,lastChecks,tally]
    dsimp only
    cases h : atLimit ⟨cap,true⟩ s.checks with
    | true =>
      rw [blocked cap H s n t h]
      dsimp only
      rw [ih]
      cases xs with
      | nil => rfl
      | cons y ys => obtain ⟨j,b⟩ := y; rw [tally,ite_eq_left h]; rfl
    | false =>
      rw [free_step (m := m) ⟨cap,true⟩ H s h n t,ih]
      simp only [free,free_counter]; rfl

/-- Eight ordered lists of acceptances, with no refusal codes. -/
def accepted (rs : Rows d w) : List (Answers d w) :=
  (List.range 8).map fun j => answers (8+j) rs

/-- The list for the root `i` among the eight. -/
def atRoot (as : List (Answers d w)) (i : Nat) := (as[i-8]?).getD []

/-- `atRoot` of `accepted` gives the acceptances under a root. -/
theorem access (rs : Rows d w) (i : Nat) (hi : root i = true) :
    atRoot (accepted rs) i = answers i rs := by
  have b := (of_decide_eq_true hi : 8 ≤ i ∧ i < 16)
  have lt : i-8 < (List.range 8).length := by simp; omega
  rw [atRoot,accepted,List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_range]
  simp [show 8+(i-8) = i by omega]

/-- The report computed from the sets, the starting counter and the eight lists of root
acceptances. -/
def predictStrict (c : Nat) (xs : Tests d w m) (as : List (Answers d w)) : Report d w :=
  showRoots (fun _ => true) (atRoot as) (paid cap c xs) ++ denied cap c xs

/-- On complete sets: the strict report is `predictStrict` of the sets and of the root
acceptances. -/
theorem from_sets (ps : List (Pad w)) (len : ps.length = 8) (c : Nat) (xs : Tests d w m) :
    let rs := runDecide (m := m) H ⟨cap,true⟩ ⟨numbered 8 ps,c⟩ xs
    report rs = predictStrict cap c xs (accepted rs) := by
  intro rs
  unfold predictStrict
  rw [show report rs = _ from split_report cap H ⟨numbered 8 ps,c⟩ xs]
  apply congrArg (· ++ denied cap c xs)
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
    rw [access _ _ hi]
    exact same_accepts cap H ⟨numbered 8 ps,c⟩ xs i

/-- The strict receiver's rows on the input `xs` from an empty buffer, the eight masks `ps` and
the counter `c`. -/
def run (m : Nat) (label : Bytes) (c : Nat) (ps : List (Pad w)) (xs : Inputs) :=
  decisions (stream m H ⟨cap,true⟩ label ⟨numbered 8 ps,c⟩ xs)

/-- On input bytes: the strict report is `predictStrict` of the complete sets and of the root
acceptances, and the last counter is `tally` of the sets. -/
theorem from_bytes (m : Nat) (label : Bytes) (c : Nat) (ps : List (Pad w))
    (len : ps.length = 8) (xs : Inputs) :
    let rs := run cap H m label c ps xs
    report rs = predictStrict cap c (sets d w m label xs) (accepted rs) ∧
    lastChecks c rs = tally cap c (sets d w m label xs) := by
  simp only [run,stream_trace,sets]
  exact ⟨from_sets cap H ps len c _,counter cap H ⟨numbered 8 ps,c⟩ _⟩

/-- Even different hashes and masks give the same strict report when the
input and all root acceptances agree. No assumption of a good transcript. -/
theorem same_report (G : Hash d w) (m : Nat) (label : Bytes) (c : Nat)
    (ps qs : List (Pad w)) (lp : ps.length = 8) (lq : qs.length = 8) (xs : Inputs)
    (agree : accepted (run cap H m label c ps xs) = accepted (run cap G m label c qs xs)) :
    report (run cap H m label c ps xs) = report (run cap G m label c qs xs) := by
  rw [(from_bytes cap H m label c ps lp xs).1,(from_bytes cap G m label c qs lq xs).1,agree]

/-- The code of a decision, without the material. -/
inductive Status where
  | noChildren | limit | noMask | badTag | success
  deriving DecidableEq

/-- The code of a decision. -/
def status : Decision d w → Status
  | .noChildren => .noChildren
  | .limit => .limit
  | .noMask => .noMask
  | .badTag => .badTag
  | .accepted _ _ => .success

/-- The names and codes of a report. -/
def codes (rs : Report d w) := rs.map fun r => (r.1,status r.2)

/-- The codes computed from the sets, the masks present (`live`) and one bit per name (`hit`):
the first set under a root is a success or a wrong tag, a repeat finds no mask. -/
def emitCodes (live hit : Nat → Bool) : Tests d w m → List (Nat × Status)
  | [] => []
  | (n,_)::xs =>
    let tail := emitCodes (fun i => if n = i then false else live i)
      (fun i => if n = i then false else hit i) xs
    let out := if live n then (if hit n then Status.success else Status.badTag) else Status.noMask
    if root n then (n,out)::tail else tail

/-- The codes of `showRoots` need only whether each list of acceptances is empty. -/
theorem redact (xs : Tests d w m) (live : Nat → Bool) (a : Nat → Answers d w) :
    codes (showRoots live a xs) = emitCodes live (fun i => !(a i).isEmpty) xs := by
  induction xs generalizing live a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,t⟩ := x
    have e := ih (fun i => if n = i then false else live i) (fun i => if n = i then [] else a i)
    have fn : (fun i => !((if n = i then [] else a i).isEmpty)) =
        fun i => if n = i then false else !(a i).isEmpty := by
      funext i
      split <;> rfl
    rw [fn] at e
    have first : status (reply (live n) (a n)) =
        if live n then (if !(a n).isEmpty then Status.success else Status.badTag)
        else Status.noMask := by cases live n <;> cases a n <;> rfl
    rw [showRoots,emitCodes]
    split
    · unfold codes at e ⊢
      rw [List.map_cons,e]
      dsimp only
      rw [first]
    · exact e

/-- Eight bits: whether something was accepted under each root 8 to 15. -/
def hits (rs : Rows d w) := (accepted rs).map (fun a => !a.isEmpty)

/-- The codes computed from the sets, the starting counter and eight bits. -/
def publicCodes (c : Nat) (xs : Tests d w m) (bits : List Bool) :=
  emitCodes (fun _ => true) (fun i => (bits[i-8]?).getD false) (paid cap c xs) ++
    codes (denied cap c xs)

/-- The names and codes of the strict report are `publicCodes` of the complete sets of the input
and of the eight bits `hits`. -/
theorem refusal_codes (m : Nat) (label : Bytes) (c : Nat) (ps : List (Pad w))
    (len : ps.length = 8) (xs : Inputs) :
    let rs := run cap H m label c ps xs
    codes (report rs) = publicCodes cap c (sets d w m label xs) (hits rs) := by
  intro rs
  have e : report rs = predictStrict cap c (sets d w m label xs) (accepted rs) :=
    (from_bytes cap H m label c ps len xs).1
  have fn : (fun i => !(atRoot (accepted rs) i).isEmpty) =
      fun i => ((hits rs)[i-8]?).getD false := by
    funext i
    unfold atRoot hits
    rw [List.getElem?_map]
    cases (accepted rs)[i-8]? <;> rfl
  rw [e]
  unfold predictStrict publicCodes
  rw [show ∀ a b : Report d w, codes (a ++ b) = codes a ++ codes b from
    fun _ _ => List.map_append,redact,fn]

section Examples

/-- Loose counting, limit 3, `RootFeedback.hidden`: the two toy hashes give the same
acceptances at the roots and different codes. -/
theorem loose_differs :
    let r := rows zeroHash hidden (some 3) pads8 (hidden.first 0)
    let q := rows variant hidden (some 3) pads8 (hidden.first 0)
    accepted r = accepted q ∧ codes (report r) ≠ codes (report q) := by decide

/-- The same input in strict counting: the same codes, and the counter reaches 3 for both. -/
theorem strict_equal :
    let r := run (some 3) zeroHash 1 lab 0 pads8 (hidden.first 0)
    let q := run (some 3) variant 1 lab 0 pads8 (hidden.first 0)
    accepted r = accepted q ∧ codes (report r) = codes (report q) ∧
    lastChecks 0 r = 3 ∧ lastChecks 0 q = 3 := by decide

/-- A starting counter above the limit: every root is refused for the limit, the counter stays. -/
theorem starts_over :
    let r := run (some 1) zeroHash 1 lab 2 zeros (bytes 8 ++ bytes 8)
    codes (report r) = [(8,.limit),(8,.limit)] ∧ lastChecks 2 r = 2 := by decide

/-- A rejected set and its repeat use the limit 2, so 8 is refused for the limit. -/
theorem repeat_before_stop :
    let r := run (some 2) zeroHash 1 lab 0 pads8 (bytes 9 ++ bytes 9 ++ bytes 8)
    codes (report r) = [(9,.badTag),(9,.noMask),(8,.limit)] ∧ lastChecks 0 r = 2 := by decide

/-- A set under `2^31` costs no check: 8 is accepted with limit 1, then 9 is refused. -/
theorem reserved_name :
    let r := run (some 1) zeroHash 1 lab 0 zeros (bytes (2^31) ++ bytes 8 ++ bytes 9)
    codes (report r) = [(8,.success),(9,.limit)] ∧ lastChecks 0 r = 1 := by decide

end Examples
end Retry.StrictReport
