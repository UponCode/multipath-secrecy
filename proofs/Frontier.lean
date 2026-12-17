import Returns

set_option autoImplicit false

namespace Retry.Renewal.Returns
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

/-- A live name has a retired parent and has not itself retired.
All ancestors of retired names have retired. This supports unbalanced trees. -/
def Frontier (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∃ past : Nat → Prop, (∀ j, past j → past (j/2)) ∧
    ∀ j ∈ ns, past (j/2) ∧ ¬ past j

theorem roots : Frontier Octet.up := by
  refine ⟨by decide,fun j => j < 8,by intro j; omega,?_⟩
  intro j mem
  simp [Octet.up] at mem
  omega

abbrev names (p : Pool w) := p.map Prod.fst

def change (ns : List Nat) (i : Nat) (yes : Bool) :=
  let rest := ns.filter (· != i)
  if yes then 2*i :: (2*i+1) :: rest else rest

theorem fresh (ns : List Nat) (h : Frontier ns) (i : Nat) (live : i ∈ ns) :
    2*i ∉ ns ∧ 2*i+1 ∉ ns := by
  obtain ⟨_,_,_,on⟩ := h
  constructor
  · intro bad
    exact (on i live).2 (by simpa using (on _ bad).1)
  · intro bad
    exact (on i live).2 (by rw [← show (2*i+1)/2 = i by omega]; exact (on _ bad).1)

theorem frontier_step (ns : List Nat) (h : Frontier ns) (i : Nat) (live : i ∈ ns)
    (yes : Bool) : Frontier (change ns i yes) := by
  obtain ⟨a,b⟩ := fresh ns h i live
  obtain ⟨nd,past,up,on⟩ := h
  have pos : i ≠ 0 := by
    intro eq
    subst i
    exact a live
  have keep : ∀ j ∈ ns.filter (· != i), past (j/2) ∧ ¬past j ∧ j ≠ i := by
    intro j mem
    simp only [List.mem_filter,bne_iff_ne] at mem
    exact ⟨(on _ mem.1).1,(on _ mem.1).2,mem.2⟩
  refine ⟨?_,fun j => past j ∨ j = i,?_,?_⟩
  · have nd' : (ns.filter (· != i)).Nodup := nd.filter (fun j => j != i)
    cases yes <;> simp [change,a,b,nd']
  · rintro j (p | rfl)
    · exact .inl (up _ p)
    · exact .inl (on _ live).1
  · intro j mem
    have rail : j ∈ ns.filter (· != i) → (past (j/2) ∨ j/2 = i) ∧ ¬(past j ∨ j = i) := by
      intro mem'
      obtain ⟨x,y,z⟩ := keep j mem'
      exact ⟨.inl x,by simp [y,z]⟩
    cases yes with
    | false => exact rail mem
    | true =>
      simp only [change,ite_true,List.mem_cons] at mem
      rcases mem with rfl | rfl | old
      · exact ⟨.inr (by omega),by
          rintro (p|e)
          · exact (on i live).2 (by simpa using up _ p)
          · omega⟩
      · exact ⟨.inr (by omega),by
          rintro (p|e)
          · exact (on i live).2 (by rw [← show (2*i+1)/2 = i by omega]; exact up _ p)
          · omega⟩
      · exact rail old

def revise (a : Pool w) (i : Nat) (x : Raw d w) (yes : Bool) : Pool w :=
  let z : Mat d w := Pilot.derive x
  if yes then (2*i,z.first)::(2*i+1,z.second)::spend a i else spend a i

theorem spent_names (a : Pool w) (i : Nat) :
    names (spend a i) = (names a).filter (· != i) := by
  induction a with
  | nil => rfl
  | cons z rest ih =>
    obtain ⟨j,t⟩ := z
    by_cases e : j = i <;> simp [names,spend,e,show _ = _ from ih]

theorem revise_names (a : Pool w) (i : Nat) (x : Raw d w) (yes : Bool) :
    names (revise a i x yes) = change (names a) i yes := by
  cases yes <;> simp only [change,revise,Bool.false_eq_true,ite_false,ite_true]
  · exact spent_names a i
  · exact congrArg (fun ns => 2*i::(2*i+1)::ns) (spent_names a i)

def Covered (a b : Pool w) := ∀ j ∈ names a, j ∈ names b ∧ maskOf a j = maskOf b j

theorem covered_step (a b : Pool w) (sub : Covered a b) (h : Frontier (names b))
    (i : Nat) (live : i ∈ names a) (x : Raw d w) (grant accept : Bool)
    (ok : grant = true → accept = true) :
    Covered (revise a i x grant) (revise b i x accept) := by
  have fr := fresh _ h i (sub i live).1
  intro j mem
  rw [revise_names] at mem ⊢
  have old : j ∈ (names a).filter (· != i) →
      j ∈ change (names b) i accept ∧
        maskOf (revise a i x grant) j = maskOf (revise b i x accept) j := by
    intro jmem
    simp only [List.mem_filter,bne_iff_ne] at jmem
    obtain ⟨jb,eq⟩ := sub j jmem.1
    have l : 2*i ≠ j := by rintro rfl; exact fr.1 jb
    have r : 2*i+1 ≠ j := by rintro rfl; exact fr.2 jb
    constructor
    · cases accept <;> simp [change,jb,jmem.2]
    · cases accept <;> cases grant <;>
        simp [revise,maskOf,l,r,maskOf_spend_ne _ j i jmem.2,eq]
  cases grant with
  | false => exact old mem
  | true =>
    have e := ok rfl
    simp only [change,ite_true,List.mem_cons] at mem
    rcases mem with rfl | rfl | rest
    · simp [revise,e,change,maskOf]
    · simp [revise,e,change,maskOf]
    · exact old rest

def echo (i : Nat) (t : Turn d w m) (ack : Option Bytes) : Bool :=
  match ack, t.back ack with
  | some bs, some z => decide (bs = bigBytes 4 i ++ toBytes w z)
  | _, _ => false

def issued (x : Raw d w) (t : Turn d w m) (ack : Option Bytes) : Bool :=
  decide (t.back ack = some (token x))

theorem echo_correct (i c : Nat) (rest : Pool w) (u : Pad w)
    (t : Turn d w m) (x : Raw d w) (ok : guessed u t x = false) :
    let reply := observeStep (ideal i c rest (intact t.action u) x).1
    issued x t reply = echo i t reply ∧
      (issued x t reply = true → intact t.action u = true) := by
  cases h : intact t.action u with
  | false =>
    have e : t.back none ≠ some (token x) := by simpa [guessed,h] using ok
    simp [ideal,observeStep,issued,echo,e]
  | true =>
    simp only [ideal,ite_true,observeStep]
    cases e : t.back (some (legitimate i x).2) with
    | none => simp [issued,echo,e]
    | some z =>
      have inj : token x = z ↔ toBytes w (token x) = toBytes w z := by
        constructor
        · exact congrArg _
        · intro he
          have ha := congrArg (ofBytes (8*w)) he
          simpa [ofBytes_toBytes w _ rfl] using ha
      have en : (legitimate i x).2 = bigBytes 4 i ++ toBytes w (token x) := rfl
      simp [issued,echo,e]
      rw [en]
      simp [eq_comm]
      exact (eq_comm.trans inj).trans eq_comm

theorem bob_reserve (i c : Nat) (b : Pool w) (x : Raw d w) (yes : Bool) :
    (ideal i c (spend b i) yes x).2.masks = revise b i x yes := by
  cases yes <;> rfl

theorem unique_count (ns : List Nat) (nd : ns.Nodup) (j : Nat) (mem : j ∈ ns) :
    ns.count j = 1 := by
  induction ns with
  | nil => cases mem
  | cons k ns ih =>
    have e := List.nodup_cons.mp nd
    by_cases eq : j = k
    · subst j; simp [List.count_eq_zero_of_not_mem e.1]
    · rw [List.count_cons]
      simp [Ne.symm eq,ih e.2 ((List.mem_cons.mp mem).resolve_left eq)]

theorem can_send (a b : Pool w) (sub : Covered a b) (h : Frontier (names b))
    (i c : Nat) (cfg : Rules) (go : valid cfg c (names a) i = true) :
    i ∈ names a ∧ valid cfg c (names b) i = true ∧ maskOf a i = maskOf b i := by
  have e := of_decide_eq_true go
  have mem := List.count_pos_iff.mp (show (names a).count i > 0 by rw [e.2.2.1]; decide)
  obtain ⟨ib,eq⟩ := sub i mem
  exact ⟨mem,decide_eq_true ⟨e.1,e.2.1,unique_count _ h.1 _ ib,e.2.2.2⟩,eq⟩

end Retry.Renewal.Returns
