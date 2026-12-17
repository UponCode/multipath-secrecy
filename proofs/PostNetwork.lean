import RoutePair

set_option autoImplicit false

namespace Retry.Renewal.Post
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

variable {r : Nat}

open Ledger (Book Entry record reply Chunk)

open Returns (Cache names Frontier)
variable {label : Bytes} {start : Cache d w}

/-!
# Scheduling delayed first responses and unsolicited live checks
Each public step can present one candidate per name, including old names.
Offers can be selected after seeing the current receiver report. The first
offer after a send wins even if wrong. Silent slots are unrestricted.
An unsolicited batch contains no hidden input. A private dummy tag in the
counting tree is not an input to the schedule on unsolicited steps.
-/

structure Slot (w : Nat) where
  id : Nat
  sent : Bool
  ack : Option Bytes
  mail : Ballot w

def first (i : Nat) : List (Slot w) → Option (Pad w)
  | [] => none
  | a::as => (a.mail i).or (first i as)

theorem first_stays (i : Nat) (ys zs : List (Slot w)) (v : Pad w)
    (hit : first i ys = some v) : first i (ys ++ zs) = some v := by
  induction ys with
  | nil => cases hit
  | cons a ys ih =>
    cases e : a.mail i with
    | some x => simpa [first,e] using hit
    | none =>
      simp [first,e] at hit ⊢
      exact ih hit

def vote : List (Slot w) → Ballot w
  | [], _ => none
  | a::as, 0 => if a.sent then first a.id (a::as) else none
  | _::as, j+1 => vote as j

theorem consumed_once (ys zs : List (Slot w)) (j : Nat) (v : Pad w)
    (hit : vote ys j = some v) : vote (ys ++ zs) j = some v := by
  induction ys generalizing j with
  | nil => cases hit
  | cons a ys ih =>
    cases j with
    | zero =>
      simp only [vote] at hit
      split at hit
      next yes =>
        rw [List.cons_append,vote,ite_eq_left yes]
        exact first_stays _ (a::ys) zs _ hit
      next => contradiction
    | succ j => exact ih j hit

def funded (i : Nat) : List (Slot w) → Bool
  | [] => false
  | a::as =>
    (a.sent && decide (a.id = i) && a.ack.isSome &&
      decide (first i (a::as) = Ledger.Demo.forward w a.ack)) || funded i as

def gate (i : Nat) (own : Bool) (prev : List (Slot w)) :=
  if !own || decide (i < 16) || funded (i/2) prev then i else 0

def publicTag (own : Bool) (u : Pad w) : Pad w := if own then u else 0

structure Move (d w m : Nat) (label : Bytes) (b : Cache d w) (i : Nat) where
  own : Bool
  batch : Pad w → Segment d w label b i m
  fixed : own = false → ∃ z, fixedLast (batch 0) = .overwrite z
  answer : Pad w → Option Bytes → Ballot w

variable {i : Nat}

def chosen (a : Move d w m label start i) (u : Pad w) :=
  a.batch (publicTag a.own u)

def stamp (a : Move d w m label start i) (u : Pad w) (ack : Option Bytes) : Slot w :=
  ⟨i,a.own,ack,a.answer (publicTag a.own u) ack⟩

def act (a : Move d w m label start i) (u : Pad w) :=
  content (chosen a u)

theorem solo_fixed (a : Move d w m label start i) (u v : Pad w)
    (x y : Raw d w) (solo : a.own = false) :
    feed (chosen a u) x = feed (chosen a v) y ∧ intact (act a u) u = false := by
  obtain ⟨z,e⟩ := a.fixed solo
  simp only [chosen,publicTag,solo,Bool.false_eq_true,ite_false,act]
  exact fixed_content _ _ _ _ z e

inductive Net (d w m : Nat) (label : Bytes) : Cache d w → Nat → Type where
  | done {b : Cache d w} : Net d w m label b 0
  | step {b : Cache d w} {n : Nat} (i : Nat) (a : Move d w m label b i)
      (next : ∀ z : Pad w, Option Bytes → Net d w m label (remaining (a.batch z)) n) :
      Net d w m label b (n+1)

def compile : {b : Cache d w} → {n : Nat} → Net d w m label b n →
    List (Slot w) → Tree d w m n
  | _, _, .done, _ => .done none
  | _, _, .step j a next, prev =>
    .step (gate j a.own prev) (act a) fun u ack =>
      compile (next (publicTag a.own u) ack) (prev ++ [stamp a u ack])

def logOf : {b : Cache d w} → {n : Nat} → Net d w m label b n → Book d w → List (Slot w)
  | _, _, .done, _ => []
  | _, _, .step _ _ _, [] => []
  | _, _, .step _ a next, (u,e)::ys =>
    stamp a u (reply e) :: logOf (next (publicTag a.own u) (reply e)) ys

def ballot (P : Net d w m label start r) : Rule d w := fun book => vote (logOf P book)

theorem log_shift (P : Net d w m label start r) (book : Book d w)
    (f : Nat → Chunk d w) : logOf P (Ledger.twist f book) = logOf P book := by
  induction P generalizing book f with
  | done => rfl
  | step j a next ih =>
    cases book with
    | nil => rfl
    | cons p ys =>
      obtain ⟨u,e⟩ := p
      simp only [logOf,Ledger.twist,Ledger.reply_flip,ih]

theorem allowed (cfg : Config) (s : State w) (i : Nat) (own : Bool)
    (prev : List (Slot w)) (yes : valid (wire cfg) s.checks (names s.masks)
      (gate i own prev) = true) :
    gate i own prev = i ∧ 8 ≤ i ∧ i < 2^31 ∧ i ∈ names s.masks ∧
      (own = true → 16 ≤ i → funded (i/2) prev = true) := by
  by_cases e : gate i own prev = i
  · rw [e] at yes
    have y := of_decide_eq_true yes
    refine ⟨e,y.1,y.2.1.resolve_right (by simp [wire]),
      List.count_pos_iff.mp (by rw [y.2.2.1]; decide),?_⟩
    intro sent large
    simp [gate,sent,Nat.not_lt.mpr large] at e
    cases f : funded (i/2) prev
    · simp [f] at e
      omega
    · rfl
  · have z : gate i own prev = 0 := by unfold gate at *; split <;> simp_all
    simp [z,valid] at yes

/-- An actual sender keeps its own expected value, even if Bob saw no
valid tag. Only the public batch of delivered candidates comes from the
remote history. -/
def privateRow (a : Move d w m label start i) (u : Pad w) (ack : Option Bytes)
    (x : Raw d w) : Slot w :=
  { stamp a u ack with ack := some (legitimate i x).2 }

def Aligned (a b future : List (Slot w)) :=
  ∀ (pref suff : List (Slot w)), future = pref ++ suff →
    ∀ j, funded j (a ++ pref) = funded j (b ++ pref)

theorem align_gate (a b future : List (Slot w)) (h : Aligned a b future)
    (j : Nat) (own : Bool) : gate j own a = gate j own b := by
  have e := h [] future rfl (j/2)
  simp only [List.append_nil] at e
  rw [gate,gate,e]

theorem replace_tail (p q s : List (Slot w))
    (same : ∀ j, first j p = first j q)
    (ok : ∀ j, funded j p = funded j q) (j : Nat) :
    funded j (s ++ p) = funded j (s ++ q) := by
  have pre : ∀ xs : List (Slot w), first j (xs ++ p) = first j (xs ++ q) := by
    intro xs
    induction xs with
    | nil => exact same _
    | cons a xs ih => simp only [List.cons_append,first,ih]
  induction s with
  | nil => exact ok _
  | cons a s ih =>
    have eq := pre (a::s)
    rw [List.cons_append,List.cons_append] at eq ⊢
    simp only [funded,eq,ih]

theorem align_next (A B : List (Slot w)) (a : Move d w m label start i)
    (u : Pad w) (x : Raw d w) (ack : Option Bytes) (ys : List (Slot w))
    (h : Aligned A B (stamp a u ack :: ys))
    (pass : ack = some (legitimate i x).2 ∨
      (ack = none ∧ vote (stamp a u ack :: ys) 0 ≠ some (Returns.token x))) :
    Aligned (A ++ [privateRow a u ack x]) (B ++ [stamp a u ack]) ys := by
  intro pref suff e j
  simp only [List.append_assoc,List.singleton_append]
  refine Eq.trans
    (replace_tail (privateRow a u ack x :: pref) (stamp a u ack :: pref) A (fun _ => rfl) ?_ j)
    (h (stamp a u ack :: pref) suff (by rw [e]; rfl) j)
  intro k
  rcases pass with good | ⟨miss,no⟩
  · subst ack; rfl
  · subst ack
    by_cases own : a.own = true
    · by_cases eq : i = k
      · subst k
        have lost : first i (privateRow a u none x :: pref) ≠ some (Returns.token x) := by
          intro hit
          apply no
          rw [vote,show (stamp a u none).sent = true from own,ite_eq_left rfl,e]
          exact first_stays _ (privateRow a u none x :: pref) suff _ hit
        simp only [funded,show (privateRow a u none x).ack = some (legitimate i x).2 from rfl,
          Ledger.Demo.forwarded,show (stamp a u none).ack = none from rfl]
        simp [lost]
      · simp [funded,stamp,privateRow,eq]
    · simp [funded,stamp,privateRow,own]

/-- This private workspace contains both issued and pending child masks.
Pending material is unusable until the public gate opens. A receiver-only
check does not alter this workspace, so it may contain stale masks. -/
def stage (a : Pool w) (j : Nat) (x : Raw d w) (own : Bool) :=
  if own then Returns.revise a j x true else a

theorem retained (b a : Pool w) (sub : Returns.Covered b a)
    (front : Frontier (names b)) (j : Nat) (mem : j ∈ names b)
    (x : Raw d w) (yes own : Bool) (ok : yes = true → own = true) :
    Returns.Covered (Returns.revise b j x yes) (stage a j x own) := by
  intro k live
  rw [Returns.revise_names] at live
  have keep : k ∈ (names b).filter (· != j) →
      k ∈ names (stage a j x own) ∧
      maskOf (Returns.revise b j x yes) k = maskOf (stage a j x own) k := by
    intro e
    simp only [List.mem_filter,bne_iff_ne] at e
    obtain ⟨ka,eq⟩ := sub k e.1
    have fr := Returns.fresh _ front _ mem
    have l : 2*j ≠ k := by rintro rfl; exact fr.1 e.1
    have r' : 2*j+1 ≠ k := by rintro rfl; exact fr.2 e.1
    constructor
    · cases own <;> simp [stage,Returns.revise_names,Returns.change,ka,e.2]
    · cases own <;> cases yes <;>
        simp [stage,Returns.revise,maskOf,l,r',maskOf_spend_ne _ k j e.2,eq]
  cases yes with
  | false => exact keep live
  | true =>
    have e := ok rfl
    simp only [Returns.change,ite_true,List.mem_cons] at live
    rcases live with rfl | rfl | old
    · simp [stage,e,Returns.revise,maskOf,Returns.names]
    · simp [stage,e,Returns.revise,maskOf,Returns.names]
    · exact keep old

/-- Each permitted check uses the actual byte window. The sender tag
uses the local staged raw material. On an unsolicited check both the tag
and the auxiliary raw draw are dummy variables, ignored by the traffic. -/
def run (H : Hash d w) (cfg : Config) :
    {b : Cache d w} → {n : Nat} → Net d w m label b n → List (Slot w) →
    Cache d w → Pool w → State w → Tape (Raw d w) n → Book d w × Pool w
  | _, _, .done, _, _, _, s, .nil => ([],s.masks)
  | _, _, .step j a next, prev, buf, store, s, .cons x xs =>
    if valid (wire cfg) s.checks (names s.masks) (gate j a.own prev) then
      let u := tag H ((maskOf store j).getD 0) x
      let z := window m H cfg label buf s (feed (chosen a u) x)
      match z.outcome with
      | .incomplete => ([],s.masks)
      | .complete _ dec =>
        let e := record dec
        let out := run H cfg (next (publicTag a.own u) (reply e))
          (prev ++ [privateRow a u (reply e) x]) z.buffer (stage store j x a.own) z.state xs
        ((u,e)::out.1,out.2)
    else ([],s.masks)

theorem run_eq (H : Hash d w) (cfg : Config) (hl : label.length = 8)
    (P : Net d w m label start r) (localLog prev : List (Slot w)) (store : Pool w)
    (s : State w) (xs : Tape (Raw d w) r)
    (sub : Returns.Covered s.masks store) (front : Frontier (names s.masks))
    (ready : Aligned localLog prev
      (logOf P (Ledger.transcript H (wire cfg) (compile P prev) s xs).1))
    (luck : lucky H (wire cfg) (compile P prev) s xs (ballot P) = false)
    (ok : fails H (wire cfg) false (compile P prev) s xs = false) :
    run H cfg P localLog start store s xs =
      Ledger.transcript H (wire cfg) (compile P prev) s xs := by
  induction P generalizing localLog prev store s with
  | done => cases xs; rfl
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      have gateEq := align_gate _ _ _ ready j a.own
      cases go : valid (wire cfg) s.checks (names s.masks) (gate j a.own prev) with
      | false =>
        unfold names at go
        simp only [run,gateEq,compile,Ledger.transcript,names,go,Bool.false_eq_true,ite_false]
      | true =>
        obtain ⟨enable,lo,hi,live,_⟩ := allowed cfg s j a.own prev go
        have eq := (sub j live).2
        let u := tag H ((maskOf store j).getD 0) x
        let pass := intact (act a u) u
        let want := ideal j s.checks (spend s.masks j) pass x
        let out := execute H (wire cfg) s j ((act a u).body x)
        let e := record want.1
        have own : pass = true → a.own = true := by
          cases hh : a.own
          · exact fun p => Bool.noConfusion
              (p.symm.trans (solo_fixed a u u x x hh).2)
          · exact fun _ => rfl
        unfold names at go
        rw [compile,fails,ite_eq_left go,enable,eq] at ok
        dsimp only at ok
        split at ok
        next same =>
          have step : out = want := (snapshot_exact _ _).mp same
          have win : window m H cfg label b s (feed (chosen a u) x) =
              ⟨.complete j want.1,(feed (chosen a u) x).length,remaining (chosen a u),want.2⟩ := by
            rw [segment_exact H cfg s _ x hl lo hi]
            change Receiver.Result.mk (.complete j out.1) _ _ out.2 = _
            rw [step]
          have bob : want.2.masks = Returns.revise s.masks j x pass := Returns.bob_reserve ..
          have after : Returns.Covered want.2.masks (stage store j x a.own) := by
            rw [bob]; exact retained _ _ sub front _ live x _ _ own
          have shape : Frontier (names want.2.masks) := by
            rw [bob,Returns.revise_names]
            exact Returns.frontier_step _ front _ live pass
          have tail : fails H (wire cfg) false (compile (next (publicTag a.own u) (reply e))
              (prev ++ [stamp a u (reply e)])) want.2 xs = false := by
            unfold e
            rw [Ledger.redact,← step]
            exact ok
          let prev' := prev ++ [stamp a u (reply e)]
          let P' := next (publicTag a.own u) (reply e)
          let log := (Ledger.transcript H (wire cfg) (compile P' prev') want.2 xs).1
          rw [compile,Ledger.transcript,ite_eq_left go,enable,eq] at ready
          change Aligned localLog prev (stamp a u (reply e) :: logOf P' log) at ready
          rw [compile,lucky,ite_eq_left go,enable,eq] at luck
          change (_ || _) = false at luck
          have clear := Bool.or_eq_false_iff.mp luck
          have early : strike (ballot (.step j a next)) u e x log = false := clear.1
          have late : lucky H (wire cfg) (compile P' prev') want.2 xs (ballot P') = false :=
            clear.2
          have agree : reply e = some (legitimate j x).2 ∨
              (reply e = none ∧ vote (stamp a u (reply e)::logOf P' log) 0 ≠
                some (Returns.token x)) := by
            have hit : e = none ∨ e = some ((legitimate j x).2,(legitimate j x).1.chunk) := by
              unfold e want
              cases pass
              · exact Or.inl rfl
              · exact Or.inr rfl
            cases hit with
            | inl he =>
              refine Or.inr ⟨by rw [he]; rfl,?_⟩
              intro bad
              have present : ballot (.step j a next) ((u,e)::log) 0 =
                  some (Returns.token x) := bad
              unfold strike at early
              rw [present,he] at early
              simp at early
            | inr he => exact Or.inl (by rw [he]; rfl)
          have post := align_next _ _ a u x (reply e) _ ready agree
          have t := ih (publicTag a.own u) (reply e) _ _ _ _ xs after shape post late tail
          rw [run,gateEq,ite_eq_left go]
          dsimp only
          rw [win,compile,Ledger.transcript,ite_eq_left go,enable,eq]
          dsimp only
          exact congrArg (fun z => ((u,e)::z.1,z.2)) t
        next => contradiction

end Retry.Renewal.Post
