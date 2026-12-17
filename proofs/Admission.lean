import OnwardWire

set_option autoImplicit false

/-!
# Admission in the continued reference experiment

The additional multiplicity checks on the union of both pools cannot cut off
a well-gated reference path from the eight roots. This uses the public log,
including first-candidate funding. No availability guarantee is implied.
-/

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Admission

def recorded (p : Nat) (prev : List (Slot w)) : Prop :=
  ∃ z ∈ prev, z.sent = true ∧ z.id = p ∧ z.ack.isSome = true

def Ready (prev : List (Slot w)) (ns : List Nat) : Prop :=
  Frontier ns ∧ ∀ j, 8 ≤ j → fresh j prev = true →
    (j < 16 ∨ recorded (j/2) prev) → j ∈ ns

theorem initial : Ready ([] : List (Slot w)) Octet.up := by
  refine ⟨Returns.roots,?_⟩
  intro j lo _ cond
  simp [recorded] at cond
  simp [Octet.up]
  omega

theorem witnessed (i : Nat) (prev : List (Slot w)) (h : Post.funded i prev = true) :
    recorded i prev := by
  induction prev with
  | nil => simp [Post.funded] at h
  | cons z zs ih =>
    simp only [Post.funded,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨a,b⟩,c⟩,_⟩ | tail
    · exact ⟨z,by simp,a,b,c⟩
    · obtain ⟨a,b,c⟩ := ih tail
      exact ⟨a,List.mem_cons_of_mem _ b,c⟩

theorem count_bound (ns : List Nat) (nd : ns.Nodup) (j : Nat) : ns.count j ≤ 1 := by
  induction ns with
  | nil => simp
  | cons i ns ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    by_cases hit : i = j
    · subst i; simp [List.count_eq_zero_of_not_mem no]
    · simpa [List.count_cons,hit,Ne.symm hit] using ih rest

theorem allowed (prev : List (Slot w)) (ns : List Nat) (inv : Ready prev ns) (j : Nat)
    (lo : 8 ≤ ogate j prev) : ns.count (ogate j prev) = 1 := by
  have lo' := lo
  rw [ogate_self j prev lo] at lo' ⊢
  unfold ogate at lo
  split at lo
  · rename_i ok
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have mem := inv.2 j lo' ok.1 (ok.2.imp_right (witnessed _ _))
    have := List.count_pos_iff.mpr mem
    have := count_bound ns inv.1.1 j
    omega
  · omega

theorem extend (prev : List (Slot w)) (ns : List Nat) (inv : Ready prev ns)
    (z : Slot w) (yes : z.sent = true) (live : z.id ∈ ns) :
    Ready (prev ++ [z]) (Returns.change ns z.id z.ack.isSome) := by
  refine ⟨Returns.frontier_step _ inv.1 _ live _,?_⟩
  intro j lo unused src
  simp [fresh,List.any_append,yes] at unused
  have old (src' : j < 16 ∨ recorded (j/2) prev) : j ∈ ns.filter (· != z.id) := by
    exact List.mem_filter.mpr ⟨inv.2 j lo (by simpa [fresh] using unused.1) src',
      by simp [Ne.symm unused.2]⟩
  have keep (src' : j < 16 ∨ recorded (j/2) prev) :
      j ∈ Returns.change ns z.id z.ack.isSome := by
    unfold Returns.change
    split <;> simp [old src']
  rcases src with lt | ⟨a,mem,sent,id,ack⟩
  · exact keep (.inl lt)
  simp only [List.mem_append,List.mem_singleton] at mem
  rcases mem with earlier | rfl
  · exact keep (.inr ⟨a,earlier,sent,id,ack⟩)
  · simp [Returns.change,ack]
    omega

theorem probe (prev : List (Slot w)) (ns ns' : List Nat) (inv : Ready prev ns)
    (z : Slot w) (no : z.sent = false) (p : ns.Perm ns') : Ready (prev ++ [z]) ns' := by
  refine ⟨front_perm _ _ inv.1 p,?_⟩
  intro j lo unused src
  rw [← p.mem_iff]
  apply inv.2 j lo
  · simpa [fresh,no] using unused
  rcases src with lt | ⟨a,mem,sent,id,ack⟩
  · exact .inl lt
  simp only [List.mem_append,List.mem_singleton] at mem
  rcases mem with earlier | rfl
  · exact .inr ⟨a,earlier,sent,id,ack⟩
  · simp [no] at sent

def inRange (cfg : Config) (c i : Nat) : Bool :=
  decide (8 ≤ i ∧ i < 2^31 ∧ atLimit cfg c = false)

theorem sending (prev : List (Slot w)) (p e : Pool w) (inv : Ready prev (names (p ++ e)))
    (j c : Nat) (cfg : Config) :
    sendable cfg c (names p) (names e) (ogate j prev) = inRange cfg c (ogate j prev) := by
  by_cases lo : 8 ≤ ogate j prev
  · have cnt := allowed prev _ inv j lo
    rw [show names (p ++ e) = names p ++ names e by simp [names]] at cnt
    simp [sendable,inRange,cnt]
  · simp [sendable,inRange,lo]

theorem probing (prev : List (Slot w)) (p e : Pool w) (inv : Ready prev (names (p ++ e)))
    (j c : Nat) (cfg : Config) :
    probable cfg c (names p) (names e) j = inRange cfg c j := by
  have le := count_bound _ inv.1.1 j
  rw [show names (p ++ e) = names p ++ names e by simp [names]] at le
  rw [List.count_append] at le
  simp [probable,inRange,le]

theorem moved_names (p e : Pool w) (front : Frontier (names (p ++ e))) (j : Nat)
    (a : Pad w) (mem : j ∈ names p) :
    (names (p ++ e)).Perm (names (spend p j ++ (j,a)::e)) := by
  rw [show names (spend p j ++ (j,a)::e) =
        names (spend p j) ++ j :: names e by simp [names],Returns.spent_names]
  rw [show names (p ++ e) = names p ++ names e by simp [names]] at front ⊢
  have nd : (names p).Nodup := (List.nodup_append.mp front.1).1
  rw [← nd.erase_eq_filter]
  exact ((List.perm_cons_erase mem).append_right _).trans List.perm_middle.symm

/-- Same reference law except that the hidden multiplicity checks are omitted. -/
def unchecked (H : Hash d w) (cfg : Config) :
    {r : Nat} → Plan d w m r → State w → Pool w → Tape (Raw d w) r → Book d w × Pool w
  | _, .done, s, _, .nil => ([],s.masks)
  | _, .send i act next, s, e, .cons x xs =>
    if inRange cfg s.checks i then
      if held s i then
        let u := tag H ((maskOf s.masks i).getD 0) x
        let out := ideal i s.checks (spend s.masks i) (intact (act u) u) x
        let a := record out.1
        let z := unchecked H cfg (next u a) out.2 e xs
        ((u,a)::z.1,z.2)
      else
        let u := tag H ((maskOf e i).getD 0) x
        let z := unchecked H cfg (next u none) (stall s) (spend e i) xs
        ((u,none)::z.1,z.2)
    else ([],s.masks)
  | _, .probe i _ next, s, e, .cons _ xs =>
    if inRange cfg s.checks i then
      if held s i then
        let z := unchecked H cfg (next none) ⟨spend s.masks i, count s.checks⟩
          ((i,(maskOf s.masks i).getD 0)::e) xs
        ((0,none)::z.1,z.2)
      else
        let z := unchecked H cfg (next none) (stall s) e xs
        ((0,none)::z.1,z.2)
    else ([],s.masks)

variable (H : Hash d w) (cfg : Config)

theorem guards (P : Net d w m label start r) (prev : List (Slot w)) (s : State w)
    (e : Pool w) (xs : Tape (Raw d w) r) (inv : Ready prev (names (s.masks ++ e))) :
    transcript H cfg (compile P prev) s e xs = unchecked H cfg (compile P prev) s e xs := by
  induction P generalizing prev s e with
  | done => cases xs; rfl
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      cases own : a.own with
      | true =>
        simp only [compile,own,ite_true,transcript,unchecked,sending prev _ _ inv]
        split
        · rename_i ok
          have lo := (of_decide_eq_true ok).1
          have one := allowed prev _ inv j lo
          have hj := ogate_self j prev lo
          rw [hj] at one ⊢
          have memU := List.count_pos_iff.mp (show 0 < (names (s.masks ++ e)).count j by omega)
          cases hd : held s j with
          | true =>
            have mem := (held_iff s j).mp hd
            rw [show names (s.masks ++ e) = names s.masks ++ names e by simp [names]] at one
            have ne := (once_left _ _ j one mem).2
            let u := tag H ((maskOf s.masks j).getD 0) x
            let pass := intact (Post.content (a.batch u)) u
            let out := ideal j s.checks (spend s.masks j) pass x
            let z := stamp a u (reply (record out.1))
            have step : Ready (prev ++ [z]) (names (out.2.masks ++ e)) := by
              have eq : out.2.masks = Returns.revise s.masks j x pass := Returns.bob_reserve ..
              have ack : z.ack.isSome = pass := by
                change (reply (record (ideal j s.checks (spend s.masks j) pass x).1)).isSome = pass
                cases pass <;> rfl
              rw [eq,revise_append _ _ j x pass ne,Returns.revise_names,← ack]
              exact extend _ _ inv z own memU
            simp only [ite_true]
            exact congrArg (fun y => ((u,record out.1)::y.1,y.2))
              (ih u (record out.1) _ out.2 e xs step)
          | false =>
            have nm : j ∉ names s.masks := by simp [← held_iff s j,hd]
            let u := tag H ((maskOf e j).getD 0) x
            have step : Ready (prev ++ [stamp a u none])
                (names ((stall s).masks ++ spend e j)) := by
              rw [stall,spend_append' _ _ j nm,Returns.spent_names]
              exact extend _ _ inv (stamp a u none) own memU
            simp only [Bool.false_eq_true,ite_false]
            exact congrArg (fun y => ((u,none)::y.1,y.2))
              (ih u none _ (stall s) (spend e j) xs step)
        · rfl
      | false =>
        simp only [compile,own,Bool.false_eq_true,ite_false,transcript,unchecked,probing prev _ _ inv]
        split
        · cases hd : held s j with
          | true =>
            have mem := (held_iff s j).mp hd
            let a' := (maskOf s.masks j).getD 0
            have step := probe _ _ _ inv (stamp a 0 none) own (moved_names _ _ inv.1 j a' mem)
            simp only [ite_true]
            exact congrArg (fun y => ((0,none)::y.1,y.2))
              (ih 0 none _ ⟨spend s.masks j,count s.checks⟩ ((j,a')::e) xs step)
          | false =>
            have step := probe _ _ _ inv (stamp a 0 none) own (List.Perm.refl _)
            simp only [Bool.false_eq_true,ite_false]
            exact congrArg (fun y => ((0,none)::y.1,y.2))
              (ih 0 none _ (stall s) e xs step)
        · rfl

/-- The only remaining tests on the reference side are sender authorization,
wire range and check budget. No membership assumption on the schedule. -/
theorem reference_unfiltered (P : Net d w m label start r) (s : State w)
    (xs : Tape (Raw d w) r) (roots : names s.masks = Octet.up) :
    reference H cfg P s xs =
      let z := unchecked H cfg (compile P []) s [] xs
      build P z.1 z.2 := by
  have inv : Ready ([] : List (Slot w)) (names (s.masks ++ [])) := by
    rw [List.append_nil,roots]
    exact initial
  unfold reference
  rw [guards H cfg P [] s [] xs inv]

theorem actual_unfiltered (P : Net d w m label start r) (s : State w)
    (xs : Tape (Raw d w) r) (roots : names s.masks = Octet.up)
    (strict : cfg.strict = true) (hl : label.length = 8)
    (good : fault H cfg (compile P []) s [] xs (ballot P) = false) :
    real H cfg P s xs =
      let z := unchecked H cfg (compile P []) s [] xs
      build P z.1 z.2 := by
  rw [coupled H cfg strict hl P s xs (by rw [roots]; exact Returns.roots) good]
  exact reference_unfiltered H cfg P s xs roots

end Admission
end Retry.Renewal.Onward
