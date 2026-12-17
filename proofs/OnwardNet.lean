import Onward

set_option autoImplicit false

/-!
# Byte windows for the continued game

The actual receiver runs `Receiver.window` on every serialized check. The sender keeps its
own technical store and private log. A sending step needs a fresh name: no earlier sending
of the same name, and either a root or a parent whose first candidate matched. An
unsolicited step carries a fixed set and shows the zero tag. A set without a receiver mask
is an ordinary counted refusal and the run continues.

`run` also carries the reference pool of receiver-spent masks. It is used only for the
admissibility test of the next step, exactly as in `Plan`.
-/

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk)
open Post (Slot Move publicTag stamp chosen privateRow Aligned stage funded vote first Pay
  localPay remotePay credited no_unbacked PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type}
variable {label : Bytes} {start : Cache d w}

/-- No earlier sending slot under this name. -/
def fresh (j : Nat) (prev : List (Slot w)) : Bool :=
  !(prev.any fun z => z.sent && decide (z.id = j))

/-- The sender's own gate: a fresh name that is a root or a child of a matched parent. -/
def ogate (j : Nat) (prev : List (Slot w)) : Nat :=
  if fresh j prev && (decide (j < 16) || funded (j/2) prev) then j else 0

inductive Net (d w m : Nat) (label : Bytes) : Cache d w → Nat → Type where
  | done {b : Cache d w} : Net d w m label b 0
  | step {b : Cache d w} {n : Nat} (i : Nat) (a : Move d w m label b i)
      (next : ∀ z : Pad w, Entry d w → Net d w m label (Post.remaining (a.batch z)) n) :
      Net d w m label b (n+1)

def compile : {b : Cache d w} → {n : Nat} → Net d w m label b n → List (Slot w) → Plan d w m n
  | _, _, .done, _ => .done
  | _, _, .step j a next, prev =>
    if a.own then
      .send (ogate j prev) (fun u => Post.content (a.batch u)) fun u e =>
        compile (next u e) (prev ++ [stamp a u (reply e)])
    else
      .probe j ((Post.content (a.batch 0)).body 0) fun e =>
        compile (next 0 e) (prev ++ [stamp a 0 (reply e)])

def logOf : {b : Cache d w} → {n : Nat} → Net d w m label b n → Book d w → List (Slot w)
  | _, _, .done, _ => []
  | _, _, .step _ _ _, [] => []
  | _, _, .step _ a next, (u,e)::ys =>
    if a.own then stamp a u (reply e) :: logOf (next u e) ys
    else stamp a 0 (reply e) :: logOf (next 0 e) ys

def ballot (P : Net d w m label start r) : Post.Rule d w := fun book => vote (logOf P book)

/-- The actual run. Sending slots use the sender's store and private log. -/
def run (H : Hash d w) (cfg : Config) :
    {b : Cache d w} → {n : Nat} → Net d w m label b n → List (Slot w) →
    Cache d w → Pool w → State w → Pool w → Tape (Raw d w) n → Book d w × Pool w
  | _, _, .done, _, _, _, s, _, .nil => ([],s.masks)
  | _, _, .step j a next, prev, buf, store, s, extra, .cons x xs =>
    if a.own then
      if sendable cfg s.checks (names s.masks) (names extra) (ogate j prev) then
        let u := tag H ((maskOf store j).getD 0) x
        let z := window m H cfg label buf s (Post.feed (a.batch u) x)
        match z.outcome with
        | .incomplete => ([],s.masks)
        | .complete _ dec =>
          let e := record dec
          let ex := if held s j then extra else spend extra j
          let out := run H cfg (next u e) (prev ++ [privateRow a u (reply e) x]) z.buffer
            (stage store j x true) z.state ex xs
          ((u,e)::out.1,out.2)
      else ([],s.masks)
    else
      if probable cfg s.checks (names s.masks) (names extra) j then
        let z := window m H cfg label buf s (Post.feed (a.batch 0) x)
        match z.outcome with
        | .incomplete => ([],s.masks)
        | .complete _ dec =>
          let e := record dec
          let ex := if held s j then (j,(maskOf s.masks j).getD 0)::extra else extra
          let out := run H cfg (next 0 e) (prev ++ [privateRow a 0 (reply e) x]) z.buffer
            store z.state ex xs
          ((0,e)::out.1,out.2)
      else ([],s.masks)

/-! ## Invariants of the union pool -/

theorem front_perm (l l' : List Nat) (h : Frontier l) (p : l.Perm l') : Frontier l' := by
  obtain ⟨nd,past,up,on⟩ := h
  exact ⟨p.nodup_iff.mp nd,past,up,fun j mem => on j (p.mem_iff.mpr mem)⟩

theorem fixed_body {i : Nat} (b : Post.Segment d w label start i m) (x y : Raw d w) (z : Raw d w)
    (constant : Post.fixedLast b = .overwrite z) :
    (Post.content b).body x = (Post.content b).body y := by
  cases b with
  | duo g =>
    change g.last.edit = _ at constant
    simp only [Post.content,Post.Two.action,constant,AuthRound.Edit.apply]
  | trio g =>
    change g.last.edit = _ at constant
    simp only [Post.content,Returns.turn,constant,AuthRound.Edit.apply]

theorem maskOf_append (a b : Pool w) (n : Nat) :
    maskOf (a ++ b) n = (maskOf a n).or (maskOf b n) := by
  induction a with
  | nil => rfl
  | cons q a ih =>
    obtain ⟨k,v⟩ := q
    by_cases e : k = n <;> simp [maskOf,e,ih]

theorem revise_append (a b : Pool w) (j : Nat) (x : Raw d w) (yes : Bool) (no : j ∉ names b) :
    Returns.revise a j x yes ++ b = Returns.revise (a ++ b) j x yes := by
  have sb : spend b j = b := unchanged b j no
  cases yes <;> simp [Returns.revise,Returns.Delay.spend_append,sb]

theorem spend_append' (a b : Pool w) (j : Nat) (no : j ∉ names a) :
    a ++ spend b j = spend (a ++ b) j := by
  rw [Returns.Delay.spend_append,unchanged a j no]

/-- The sender's store keeps every value of the union, also after its own sending. -/
theorem kept (a b : Pool w) (sub : Returns.Covered a b) (front : Frontier (names a))
    (j : Nat) (mem : j ∈ names a) (x : Raw d w) (grant : Bool) :
    Returns.Covered (Returns.revise a j x grant) (Returns.revise b j x true) := by
  have fr := Returns.fresh _ front j mem
  intro n live
  rw [Returns.revise_names] at live
  have old : n ∈ (names a).filter (· != j) →
      n ∈ names (Returns.revise b j x true) ∧
        maskOf (Returns.revise a j x grant) n = maskOf (Returns.revise b j x true) n := by
    intro e
    simp only [List.mem_filter,bne_iff_ne] at e
    obtain ⟨nb,eq⟩ := sub n e.1
    have l : 2*j ≠ n := by rintro rfl; exact fr.1 e.1
    have r : 2*j+1 ≠ n := by rintro rfl; exact fr.2 e.1
    constructor
    · rw [Returns.revise_names]
      simp [Returns.change,nb,e.2]
    · cases grant <;>
        simp [Returns.revise,maskOf,l,r,maskOf_spend_ne _ n j e.2,eq]
  cases grant with
  | false => exact old live
  | true =>
    simp only [Returns.change,ite_true,List.mem_cons] at live
    rcases live with rfl | rfl | rest
    · simp [Returns.revise,maskOf,Returns.names]
    · simp [Returns.revise,maskOf,Returns.names]
    · exact old rest

/-- A probe moves the receiver's mask into the sender pool without changing any value. -/
theorem moved (s e store : Pool w) (sub : Returns.Covered (s ++ e) store) (j : Nat) (a : Pad w)
    (hp : maskOf s j = some a) :
    Returns.Covered (spend s j ++ (j,a)::e) store := by
  intro n live
  have same : maskOf (spend s j ++ (j,a)::e) n = maskOf (s ++ e) n := by
    rw [maskOf_append,maskOf_append]
    by_cases eq : n = j
    · subst n
      rw [hp]
      have none : maskOf (spend s j) j = none := by
        apply absent_mask
        rw [Returns.spent_names]
        simp
      simp [none,maskOf]
    · rw [maskOf_spend_ne _ n j eq]
      simp [maskOf,Ne.symm eq]
  have inUnion : n ∈ names (s ++ e) := by
    simp only [names,List.map_append,List.mem_append,List.map_cons,List.mem_cons] at live ⊢
    rcases live with h | h | h
    · left
      have := spend_sub s j n (by simpa [names] using h)
      simpa [names] using this
    · subst n
      left
      by_cases hn : j ∈ names s
      · simpa [names] using hn
      · rw [absent_mask s j hn] at hp
        cases hp
    · right; exact h
  obtain ⟨ns,eq⟩ := sub n inUnion
  exact ⟨ns,same.trans eq⟩

def key (z : Slot w) : Nat × Bool := (z.id,z.sent)

theorem fresh_keys (A B : List (Slot w)) (h : A.map key = B.map key) (j : Nat) :
    fresh j A = fresh j B := by
  have e : ∀ l : List (Slot w), l.any (fun z => z.sent && decide (z.id = j)) =
      (l.map key).any (fun q => q.2 && decide (q.1 = j)) := by
    intro l
    induction l with
    | nil => rfl
    | cons z l ih => simp only [List.any_cons,List.map_cons,key,ih]
  simp only [fresh,e A,e B,h]

theorem align_ogate (A B future : List (Slot w)) (h : Aligned A B future)
    (keys : A.map key = B.map key) (j : Nat) : ogate j A = ogate j B := by
  have e := h [] future rfl (j/2)
  simp only [List.append_nil] at e
  rw [ogate,ogate,fresh_keys A B keys,e]

theorem ogate_self (j : Nat) (prev : List (Slot w)) (lo : 8 ≤ ogate j prev) : ogate j prev = j := by
  unfold ogate at lo ⊢
  split
  · rfl
  · rename_i h; rw [ite_eq_right h] at lo; omega

theorem held_iff (s : State w) (j : Nat) : held s j = true ↔ j ∈ names s.masks := by
  constructor
  · intro h
    by_cases m : j ∈ names s.masks
    · exact m
    · simp [held,absent_mask s.masks j m] at h
  · intro m
    obtain ⟨a,ha⟩ := exists_mask s.masks j m
    simp [held,ha]

theorem union_left (s e : Pool w) (j : Nat) (m : j ∈ names s) :
    maskOf (s ++ e) j = maskOf s j := by
  obtain ⟨a,ha⟩ := exists_mask s j m
  rw [maskOf_append,ha]; rfl

theorem union_right (s e : Pool w) (j : Nat) (m : j ∉ names s) :
    maskOf (s ++ e) j = maskOf e j := by
  rw [maskOf_append,absent_mask s j m]; rfl

theorem store_value (s e store : Pool w) (cov : Returns.Covered (s ++ e) store) (j : Nat)
    (m : j ∈ names (s ++ e)) : maskOf store j = maskOf (s ++ e) j :=
  (cov j m).2.symm

theorem fix_body {i : Nat} (a : Move d w m label start i) (own : a.own = false) (x : Raw d w) :
    (Post.content (a.batch 0)).body x = (Post.content (a.batch 0)).body 0 := by
  obtain ⟨z,hz⟩ := a.fixed own
  exact fixed_body _ x 0 z hz

theorem later_own {i : Nat} (a : Move d w m label start i)
    (next : ∀ z : Pad w, Entry d w → Net d w m label (Post.remaining (a.batch z)) r)
    (own : a.own = true) (u : Pad w) (e : Entry d w) :
    Post.later (ballot (Net.step i a next)) u e = ballot (next u e) := by
  funext tail j
  simp [Post.later,ballot,logOf,own,vote]

theorem later_probe {i : Nat} (a : Move d w m label start i)
    (next : ∀ z : Pad w, Entry d w → Net d w m label (Post.remaining (a.batch z)) r)
    (own : a.own = false) (e : Entry d w) :
    Post.later (ballot (Net.step i a next)) 0 e = ballot (next 0 e) := by
  funext tail j
  simp [Post.later,ballot,logOf,own,vote]

/-- **Coupling.** Outside the error event the actual byte run produces the reference book and
receiver reserve, also across `noMask` refusals and unsolicited checks. -/
theorem run_eq (H : Hash d w) (cfg : Config) (strict : cfg.strict = true)
    (hl : label.length = 8)
    (P : Net d w m label start r) (localLog prev : List (Slot w)) (store : Pool w)
    (s : State w) (extra : Pool w) (xs : Tape (Raw d w) r)
    (cov : Returns.Covered (s.masks ++ extra) store)
    (front : Frontier (names (s.masks ++ extra)))
    (keys : localLog.map key = prev.map key)
    (ready : Aligned localLog prev (logOf P (transcript H cfg (compile P prev) s extra xs).1))
    (luck : lucky H cfg (compile P prev) s extra xs (ballot P) = false)
    (ok : fails H cfg (compile P prev) s extra xs = false) :
    run H cfg P localLog start store s extra xs = transcript H cfg (compile P prev) s extra xs := by
  induction P generalizing localLog prev store s extra with
  | done => cases xs; rfl
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      have gateEq := align_ogate _ _ _ ready keys j
      cases own : a.own with
      | true =>
        simp only [compile,own,ite_true] at ready luck ok ⊢
        cases go : sendable cfg s.checks (names s.masks) (names extra) (ogate j prev) with
        | false =>
          simp only [run,own,ite_true,gateEq,go,transcript,Bool.false_eq_true,ite_false]
        | true =>
          have cond := of_decide_eq_true go
          have hj := ogate_self j prev cond.1
          rw [hj] at go cond
          have memU : j ∈ names (s.masks ++ extra) := by
            have := List.count_pos_iff.mp (show (names s.masks ++ names extra).count j > 0 by
              rw [cond.2.2.1]; decide)
            simpa [names] using this
          cases hd : held s j with
          | true =>
            have mem := (held_iff s j).mp hd
            have notE := (once_left _ _ j cond.2.2.1 mem).2
            have sv : maskOf store j = maskOf s.masks j :=
              (store_value _ _ _ cov j memU).trans (union_left _ _ j mem)
            let u := tag H ((maskOf s.masks j).getD 0) x
            let pass := intact (Post.content (a.batch u)) u
            let want := ideal j s.checks (spend s.masks j) pass x
            let out := execute H (wire cfg) s j ((Post.content (a.batch u)).body x)
            let e := record want.1
            rw [hj] at ok luck ready
            simp only [fails,go,hd,ite_true] at ok
            split at ok
            next same =>
              have step : out = want := (snapshot_exact _ _).mp same
              have win : window m H cfg label b s (Post.feed (a.batch u) x) =
                  ⟨.complete j want.1,(Post.feed (a.batch u) x).length,
                    Post.remaining (a.batch u),want.2⟩ := by
                rw [Post.segment_exact H cfg s _ x hl (by omega) cond.2.1]
                change Receiver.Result.mk (.complete j out.1) _ _ out.2 = _
                rw [step]
              have bob : want.2.masks = Returns.revise s.masks j x pass := Returns.bob_reserve ..
              have cov' : Returns.Covered (want.2.masks ++ extra) (stage store j x true) := by
                rw [bob,revise_append _ _ j x pass notE]
                exact kept _ _ cov front j memU x pass
              have front' : Frontier (names (want.2.masks ++ extra)) := by
                rw [bob,revise_append _ _ j x pass notE,Returns.revise_names]
                exact Returns.frontier_step _ front j memU pass
              have tail : fails H cfg (compile (next u e) (prev ++ [stamp a u (reply e)]))
                  want.2 extra xs = false := by
                unfold e
                rw [← step]
                exact ok
              simp only [transcript,go,hd,ite_true] at ready luck
              simp only [logOf,own,ite_true] at ready
              simp only [lucky,go,hd,ite_true] at luck
              have clear := Bool.or_eq_false_iff.mp luck
              have agree : reply e = some (legitimate j x).2 ∨
                  (reply e = none ∧ vote (stamp a u (reply e) :: logOf (next u e)
                    (transcript H cfg (compile (next u e) (prev ++ [stamp a u (reply e)]))
                      want.2 extra xs).1) 0 ≠ some (Returns.token x)) := by
                have hit : e = none ∨ e = some ((legitimate j x).2,(legitimate j x).1.chunk) := by
                  unfold e want
                  cases pass
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                cases hit with
                | inl he =>
                  refine Or.inr ⟨by rw [he]; rfl,?_⟩
                  intro bad
                  have early : Post.strike (ballot (Net.step j a next)) u e x
                      (transcript H cfg (compile (next u e) (prev ++ [stamp a u (reply e)]))
                        want.2 extra xs).1 = false := clear.1
                  unfold Post.strike at early
                  simp only [ballot,logOf,own,ite_true] at early
                  rw [he] at early bad
                  simp [bad] at early
                | inr he => exact Or.inl (by rw [he]; rfl)
              have post := Post.align_next _ _ a u x (reply e) _ ready agree
              have keys' : (localLog ++ [privateRow a u (reply e) x]).map key =
                  (prev ++ [stamp a u (reply e)]).map key := by
                simp [keys,key,privateRow,stamp]
              have late : lucky H cfg (compile (next u e) (prev ++ [stamp a u (reply e)])) want.2
                  extra xs (ballot (next u e)) = false := by
                rw [← later_own a next own u e]; exact clear.2
              have t := ih u e _ _ _ want.2 extra xs cov' front' keys' post late tail
              simp only [run,own,ite_true,gateEq,hj,go]
              rw [sv,win]
              simp only [hd,ite_true,transcript,go]
              exact congrArg (fun z => ((u,e)::z.1,z.2)) t
            next => contradiction
          | false =>
            have nm : j ∉ names s.masks := fun m => by
              rw [(held_iff s j).mpr m] at hd; cases hd
            have memE : j ∈ names extra := by
              simpa [names,nm] using memU
            have sv : maskOf store j = maskOf extra j :=
              (store_value _ _ _ cov j memU).trans (union_right _ _ j nm)
            let u := tag H ((maskOf extra j).getD 0) x
            have exe := stalled H cfg s j ((Post.content (a.batch u)).body x) cond.2.1 cond.2.2.2
              strict hd
            rw [hj] at ok luck ready
            simp only [fails,go,hd,ite_true,Bool.false_eq_true,ite_false] at ok
            rw [show execute H (wire cfg) s j ((Post.content (a.batch u)).body x) = (.noMask,stall s)
              from exe,ite_eq_left rfl] at ok
            have win : window m H cfg label b s (Post.feed (a.batch u) x) =
                ⟨.complete j .noMask,(Post.feed (a.batch u) x).length,
                  Post.remaining (a.batch u),stall s⟩ := by
              rw [Post.segment_exact H cfg s _ x hl (by omega) cond.2.1]
              change Receiver.Result.mk (.complete j
                (execute H (wire cfg) s j ((Post.content (a.batch u)).body x)).1) _ _
                (execute H (wire cfg) s j ((Post.content (a.batch u)).body x)).2 = _
              rw [exe]
            have cov' : Returns.Covered ((stall s).masks ++ spend extra j) (stage store j x true) := by
              have q := kept _ _ cov front j memU x false
              simp only [stall,stage,ite_true]
              rw [spend_append' _ _ j nm]
              simpa [Returns.revise] using q
            have front' : Frontier (names ((stall s).masks ++ spend extra j)) := by
              simp only [stall]
              rw [spend_append' _ _ j nm,Returns.spent_names]
              exact Returns.frontier_step _ front j memU false
            simp only [transcript,go,hd,ite_true,Bool.false_eq_true,ite_false] at ready luck
            simp only [logOf,own,ite_true] at ready
            simp only [lucky,go,hd,ite_true,Bool.false_eq_true,ite_false] at luck
            have clear := Bool.or_eq_false_iff.mp luck
            have agree : (reply (none : Entry d w)) = some (legitimate j x).2 ∨
                ((reply (none : Entry d w)) = none ∧ vote (stamp a u (reply (none : Entry d w)) :: logOf (next u none)
                  (transcript H cfg (compile (next u none) (prev ++ [stamp a u (reply (none : Entry d w))]))
                    (stall s) (spend extra j) xs).1) 0 ≠ some (Returns.token x)) := by
              refine Or.inr ⟨rfl,?_⟩
              intro bad
              have early : Post.strike (ballot (Net.step j a next)) u none x
                  (transcript H cfg (compile (next u none) (prev ++ [stamp a u (reply (none : Entry d w))]))
                    (stall s) (spend extra j) xs).1 = false := clear.1
              unfold Post.strike at early
              simp only [ballot,logOf,own,ite_true] at early
              simp [bad] at early
            have post := Post.align_next _ _ a u x (reply (none : Entry d w)) _ ready agree
            have keys' : (localLog ++ [privateRow a u (reply (none : Entry d w)) x]).map key =
                (prev ++ [stamp a u (reply (none : Entry d w))]).map key := by
              simp [keys,key,privateRow,stamp]
            have late : lucky H cfg (compile (next u none) (prev ++ [stamp a u (reply (none : Entry d w))])) (stall s)
                (spend extra j) xs (ballot (next u none)) = false := by
              rw [← later_own a next own u none]; exact clear.2
            have t := ih u none _ _ _ (stall s) (spend extra j) xs cov' front' keys' post late ok
            simp only [run,own,ite_true,gateEq,hj,go]
            rw [sv,win]
            simp only [hd,Bool.false_eq_true,ite_false,transcript,go,ite_true]
            exact congrArg (fun z => ((u,none)::z.1,z.2)) t
      | false =>
        simp only [compile,own,Bool.false_eq_true,ite_false] at ready luck ok ⊢
        let t := (Post.content (a.batch 0)).body 0
        have body := fix_body a own x
        cases go : probable cfg s.checks (names s.masks) (names extra) j with
        | false =>
          simp only [run,own,Bool.false_eq_true,ite_false,go,transcript]
        | true =>
          have cond := of_decide_eq_true go
          cases hd : held s j with
          | true =>
            have mem := (held_iff s j).mp hd
            obtain ⟨am,ham⟩ := exists_mask s.masks j mem
            simp only [fails,go,hd,ite_true,ham,Option.getD_some] at ok
            split at ok
            next same =>
              have step := (snapshot_exact _ _).mp same
              have win : window m H cfg label b s (Post.feed (a.batch 0) x) =
                  ⟨.complete j .badTag,(Post.feed (a.batch 0) x).length,
                    Post.remaining (a.batch 0),⟨spend s.masks j,count s.checks⟩⟩ := by
                rw [Post.segment_exact H cfg s _ x hl cond.1 cond.2.1,body]
                change Receiver.Result.mk (.complete j (execute H (wire cfg) s j t).1) _ _
                  (execute H (wire cfg) s j t).2 = _
                rw [step]
              have cov' := moved s.masks extra store cov j am ham
              have front' : Frontier (names (spend s.masks j ++ (j,am)::extra)) := by
                have e1 : names (spend s.masks j ++ (j,am)::extra) =
                    (names s.masks).filter (· != j) ++ j :: names extra := by
                  rw [show names (spend s.masks j ++ (j,am)::extra) =
                    names (spend s.masks j) ++ j :: names extra by simp [names]]
                  rw [Returns.spent_names]
                have e2 : names (s.masks ++ extra) = names s.masks ++ names extra := by
                  simp [names]
                rw [e1]
                rw [e2] at front
                have nd : (names s.masks).Nodup := (List.nodup_append.mp front.1).1
                rw [← nd.erase_eq_filter]
                exact front_perm _ _ front
                  (((List.perm_cons_erase mem).append_right _).trans List.perm_middle.symm)
              simp only [transcript,go,hd,ite_true,ham,Option.getD_some] at ready luck
              simp only [logOf,own,Bool.false_eq_true,ite_false] at ready
              simp only [lucky,go,hd,ite_true,ham,Option.getD_some] at luck
              have agree : (reply (none : Entry d w)) = some (legitimate j x).2 ∨
                  ((reply (none : Entry d w)) = none ∧ vote (stamp a 0 (reply (none : Entry d w)) :: logOf (next 0 none)
                    (transcript H cfg (compile (next 0 none) (prev ++ [stamp a 0 (reply (none : Entry d w))]))
                      ⟨spend s.masks j,count s.checks⟩ ((j,am)::extra) xs).1) 0 ≠
                    some (Returns.token x)) :=
                Or.inr ⟨rfl,by simp [Post.vote,stamp,own]⟩
              have post := Post.align_next _ _ a 0 x (reply (none : Entry d w)) _ ready agree
              have keys' : (localLog ++ [privateRow a 0 (reply (none : Entry d w)) x]).map key =
                  (prev ++ [stamp a 0 (reply (none : Entry d w))]).map key := by
                simp [keys,key,privateRow,stamp]
              have late : lucky H cfg (compile (next 0 none) (prev ++ [stamp a 0 (reply (none : Entry d w))]))
                  ⟨spend s.masks j,count s.checks⟩ ((j,am)::extra) xs (ballot (next 0 none)) = false := by
                rw [← later_probe a next own none]; exact luck
              have ok' : fails H cfg (compile (next 0 none) (prev ++ [stamp a 0 (reply (none : Entry d w))]))
                  ⟨spend s.masks j,count s.checks⟩ ((j,am)::extra) xs = false := by
                rw [step] at ok; exact ok
              have t := ih 0 none _ _ store _ _ xs cov' front' keys' post late ok'
              simp only [run,own,Bool.false_eq_true,ite_false,go,ite_true]
              rw [win]
              simp only [hd,ite_true,ham,Option.getD_some,transcript,go]
              exact congrArg (fun z => ((0,none)::z.1,z.2)) t
            next => contradiction
          | false =>
            have exe := stalled H cfg s j t cond.2.1 cond.2.2.2 strict hd
            simp only [fails,go,hd,ite_true,Bool.false_eq_true,ite_false] at ok
            rw [show execute H (wire cfg) s j ((Post.content (a.batch 0)).body 0) = (.noMask,stall s)
              from exe,ite_eq_left rfl] at ok
            have win : window m H cfg label b s (Post.feed (a.batch 0) x) =
                ⟨.complete j .noMask,(Post.feed (a.batch 0) x).length,
                  Post.remaining (a.batch 0),stall s⟩ := by
              rw [Post.segment_exact H cfg s _ x hl cond.1 cond.2.1,body]
              change Receiver.Result.mk (.complete j (execute H (wire cfg) s j t).1) _ _
                (execute H (wire cfg) s j t).2 = _
              rw [exe]
            simp only [transcript,go,hd,ite_true,Bool.false_eq_true,ite_false] at ready luck
            simp only [logOf,own,Bool.false_eq_true,ite_false] at ready
            simp only [lucky,go,hd,ite_true,Bool.false_eq_true,ite_false] at luck
            have agree : (reply (none : Entry d w)) = some (legitimate j x).2 ∨
                ((reply (none : Entry d w)) = none ∧ vote (stamp a 0 (reply (none : Entry d w)) :: logOf (next 0 none)
                  (transcript H cfg (compile (next 0 none) (prev ++ [stamp a 0 (reply (none : Entry d w))]))
                    (stall s) extra xs).1) 0 ≠ some (Returns.token x)) :=
              Or.inr ⟨rfl,by simp [Post.vote,stamp,own]⟩
            have post := Post.align_next _ _ a 0 x (reply (none : Entry d w)) _ ready agree
            have keys' : (localLog ++ [privateRow a 0 (reply (none : Entry d w)) x]).map key =
                (prev ++ [stamp a 0 (reply (none : Entry d w))]).map key := by
              simp [keys,key,privateRow,stamp]
            have late : lucky H cfg (compile (next 0 none) (prev ++ [stamp a 0 (reply (none : Entry d w))]))
                (stall s) extra xs (ballot (next 0 none)) = false := by
              rw [← later_probe a next own none]; exact luck
            have t := ih 0 none _ _ store (stall s) extra xs (by simpa [stall] using cov)
              (by simpa [stall] using front) keys' post late ok
            simp only [run,own,Bool.false_eq_true,ite_false,go,ite_true]
            rw [win]
            simp only [hd,Bool.false_eq_true,ite_false,transcript,go,ite_true]
            exact congrArg (fun z => ((0,none)::z.1,z.2)) t

/-! ## Both endpoints' issue -/

theorem tl_own {i : Nat} (a : Move d w m label start i)
    (next : ∀ z : Pad w, Entry d w → Net d w m label (Post.remaining (a.batch z)) r)
    (own : a.own = true) (u : Pad w) (e : Entry d w) (ys : Book d w) :
    Post.tl (ballot (Net.step i a next) ((u,e)::ys)) = ballot (next u e) ys := by
  funext j
  simp [Post.tl,ballot,logOf,own,vote]

theorem tl_probe {i : Nat} (a : Move d w m label start i)
    (next : ∀ z : Pad w, Entry d w → Net d w m label (Post.remaining (a.batch z)) r)
    (own : a.own = false) (u : Pad w) (e : Entry d w) (ys : Book d w) :
    Post.tl (ballot (Net.step i a next) ((u,e)::ys)) = ballot (next 0 e) ys := by
  funext j
  simp [Post.tl,ballot,logOf,own,vote]

/-- Outside a lucky candidate, the sender's credits computed from its own words equal the
credits computed from the receiver's accepted entries and the first candidates. -/
theorem pay_net (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (prev : List (Slot w)) (s : State w) (extra : Pool w) (xs : Tape (Raw d w) r)
    (ok : lucky H cfg (compile P prev) s extra xs (ballot P) = false) :
    localPay xs (transcript H cfg (compile P prev) s extra xs).1
        (ballot P (transcript H cfg (compile P prev) s extra xs).1) =
      remotePay (transcript H cfg (compile P prev) s extra xs).1
        (ballot P (transcript H cfg (compile P prev) s extra xs).1) := by
  induction P generalizing prev s extra with
  | done => cases xs; rfl
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      cases own : a.own with
      | true =>
        simp only [compile,own,ite_true] at ok ⊢
        cases go : sendable cfg s.checks (names s.masks) (names extra) (ogate j prev) with
        | false => simp only [transcript,go,Bool.false_eq_true,ite_false,localPay,remotePay]
        | true =>
          cases hd : held s (ogate j prev) with
          | true =>
            let u := tag H ((maskOf s.masks (ogate j prev)).getD 0) x
            let pass := intact (Post.content (a.batch u)) u
            let out := ideal (ogate j prev) s.checks (spend s.masks (ogate j prev)) pass x
            let e := record out.1
            let rest := transcript H cfg (compile (next u e) (prev ++ [stamp a u (reply e)]))
              out.2 extra xs
            simp only [lucky,go,hd,ite_true,Bool.or_eq_false_iff] at ok
            have tail := ih u e (prev ++ [stamp a u (reply e)]) out.2 extra xs
              (by rw [← later_own a next own u e]; exact ok.2)
            have miss : Post.strike (ballot (Net.step j a next)) u e x rest.1 = false := ok.1
            simp only [transcript,go,hd,ite_true,localPay,remotePay]
            rw [tl_own a next own u e rest.1]
            refine congr (congrArg List.cons ?_) tail
            unfold Post.strike at miss
            change (if ballot (Net.step j a next) ((u,e)::rest.1) 0 = some (Returns.token x)
              then some (legitimate 0 x).1.chunk else none) =
              credited e (ballot (Net.step j a next) ((u,e)::rest.1) 0)
            generalize ballot (Net.step j a next) ((u,e)::rest.1) 0 = v at miss ⊢
            cases ep : pass with
            | true =>
              have ha : e = some ((legitimate (ogate j prev) x).2,(legitimate 0 x).1.chunk) := by
                unfold e out; rw [ep]; rfl
              rw [ha,credited,Ledger.Demo.forwarded]
            | false =>
              have ha : e = none := by unfold e out; rw [ep]; rfl
              simp [ha] at miss
              simp [credited,ha,miss]
          | false =>
            let u := tag H ((maskOf extra (ogate j prev)).getD 0) x
            let rest := transcript H cfg (compile (next u none) (prev ++ [stamp a u (reply (none : Entry d w))]))
              (stall s) (spend extra (ogate j prev)) xs
            simp only [lucky,go,hd,ite_true,Bool.false_eq_true,ite_false,Bool.or_eq_false_iff] at ok
            have tail := ih u none (prev ++ [stamp a u (reply (none : Entry d w))]) (stall s)
              (spend extra (ogate j prev)) xs
              (by rw [← later_own a next own u none]; exact ok.2)
            have miss : Post.strike (ballot (Net.step j a next)) u none x rest.1 = false := ok.1
            simp only [transcript,go,hd,ite_true,Bool.false_eq_true,ite_false,localPay,remotePay]
            rw [tl_own a next own u none rest.1]
            refine congr (congrArg List.cons ?_) tail
            unfold Post.strike at miss
            change (if ballot (Net.step j a next) ((u,none)::rest.1) 0 = some (Returns.token x)
              then some (legitimate 0 x).1.chunk else none) =
              credited none (ballot (Net.step j a next) ((u,none)::rest.1) 0)
            generalize ballot (Net.step j a next) ((u,none)::rest.1) 0 = v at miss ⊢
            simp only [Option.isNone_none,Bool.true_and,decide_eq_false_iff_not] at miss
            simp [credited,miss]
      | false =>
        simp only [compile,own,Bool.false_eq_true,ite_false] at ok ⊢
        cases go : probable cfg s.checks (names s.masks) (names extra) j with
        | false => simp only [transcript,go,Bool.false_eq_true,ite_false,localPay,remotePay]
        | true =>
          have v0 : ∀ ys, ballot (Net.step j a next) (((0 : Pad w),(none : Entry d w))::ys) 0 = none := by
            intro ys; simp [ballot,logOf,own,vote,stamp]
          cases hd : held s j with
          | true =>
            simp only [lucky,go,hd,ite_true] at ok
            have tail := ih 0 none (prev ++ [stamp a 0 (reply (none : Entry d w))]) _ _ xs
              (by rw [← later_probe a next own none]; exact ok)
            simp only [transcript,go,hd,ite_true,localPay,remotePay]
            rw [tl_probe a next own 0 none,v0]
            refine congr (congrArg List.cons ?_) tail
            simp [credited]
          | false =>
            simp only [lucky,go,hd,ite_true,Bool.false_eq_true,ite_false] at ok
            have tail := ih 0 none (prev ++ [stamp a 0 (reply (none : Entry d w))]) _ _ xs
              (by rw [← later_probe a next own none]; exact ok)
            simp only [transcript,go,hd,ite_true,Bool.false_eq_true,ite_false,localPay,remotePay]
            rw [tl_probe a next own 0 none,v0]
            refine congr (congrArg List.cons ?_) tail
            simp [credited]

/-- The actual terminal view: receiver book, sender credits by slot, final receiver reserve. -/
def real (H : Hash d w) (cfg : Config) (P : Net d w m label start r) (s : State w)
    (xs : Tape (Raw d w) r) : PairView d w :=
  let z := run H cfg P [] start s.masks s [] xs
  (z.1,localPay xs z.1 (ballot P z.1),z.2)

def build (P : Net d w m label start r) (book : Book d w) (p : Pool w) : PairView d w :=
  (book,remotePay book (ballot P book),p)

def reference (H : Hash d w) (cfg : Config) (P : Net d w m label start r) (s : State w)
    (xs : Tape (Raw d w) r) : PairView d w :=
  let z := transcript H cfg (compile P []) s [] xs
  build P z.1 z.2

theorem coupled (H : Hash d w) (cfg : Config) (strict : cfg.strict = true)
    (hl : label.length = 8) (P : Net d w m label start r) (s : State w)
    (xs : Tape (Raw d w) r) (front : Frontier (names s.masks))
    (good : fault H cfg (compile P []) s [] xs (ballot P) = false) :
    real H cfg P s xs = reference H cfg P s xs := by
  obtain ⟨ok,luck⟩ := Bool.or_eq_false_iff.mp good
  have re := run_eq H cfg strict hl P [] [] s.masks s [] xs
    (fun j h => ⟨by simpa [names] using h,by simp⟩)
    (by simpa using front) rfl (fun _ _ _ _ => rfl) luck ok
  unfold real reference build
  rw [re]
  dsimp only
  rw [pay_net H cfg P [] s [] xs luck]

def honestSlots (P : Net d w m label start r) (book : Book d w) :=
  (logOf P book).all fun z => z.sent || z.ack.isNone

theorem no_solo (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (prev : List (Slot w)) (s : State w) (extra : Pool w) (xs : Tape (Raw d w) r) :
    honestSlots P (transcript H cfg (compile P prev) s extra xs).1 = true := by
  induction P generalizing prev s extra with
  | done => cases xs; rfl
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      cases own : a.own with
      | true =>
        simp only [compile,own,ite_true]
        unfold honestSlots
        simp only [transcript]
        split
        · split
          · simp only [logOf,own,ite_true,List.all_cons,stamp]
            simp only [Bool.true_or,Bool.true_and]
            exact ih _ _ _ _ _ xs
          · simp only [logOf,own,ite_true,List.all_cons,stamp]
            simp only [Bool.true_or,Bool.true_and]
            exact ih _ _ _ _ _ xs
        · rfl
      | false =>
        simp only [compile,own,Bool.false_eq_true,ite_false]
        unfold honestSlots
        simp only [transcript]
        split
        · split
          · simp only [logOf,own,Bool.false_eq_true,ite_false,List.all_cons,stamp,reply]
            simp only [Option.map_none,Option.isNone_none,Bool.or_true,Bool.true_and]
            exact ih _ _ _ _ _ xs
          · simp only [logOf,own,Bool.false_eq_true,ite_false,List.all_cons,stamp,reply]
            simp only [Option.map_none,Option.isNone_none,Bool.or_true,Bool.true_and]
            exact ih _ _ _ _ _ xs
        · rfl

/-- An unsolicited set that the receiver accepted, or a sender credit that does not match the
receiver's entry and the first candidate. -/
def broken (P : Net d w m label start r) (v : PairView d w) :=
  !(honestSlots P v.1 && decide (v.2.1 = remotePay v.1 (ballot P v.1)))

theorem sound (H : Hash d w) (cfg : Config) (strict : cfg.strict = true)
    (hl : label.length = 8) (P : Net d w m label start r) (s : State w)
    (xs : Tape (Raw d w) r) (front : Frontier (names s.masks))
    (good : fault H cfg (compile P []) s [] xs (ballot P) = false) :
    broken P (real H cfg P s xs) = false := by
  rw [coupled H cfg strict hl P s xs front good]
  simp [broken,reference,build,no_solo]

def errors (ks : List K) (h : K → Hash d w) (cfg : Config) (P : Net d w m label start r)
    (c : Nat) :=
  joint2 ks Octet.up [] fun k p _ => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (broken P (real (h k) cfg P ⟨p,c⟩ xs))

theorem auth_reduction (ks : List K) (h : K → Hash d w) (cfg : Config)
    (strict : cfg.strict = true) (hl : label.length = 8) (P : Net d w m label [] r) (c : Nat) :
    errors ks h cfg P c ≤ tally h cfg ks (compile P []) c Octet.up [] (ballot P) := by
  unfold errors tally joint2 joint
  apply mass_mono; intro k
  apply Ticket.mass_mono_mem; intro p hp
  apply Ticket.mass_mono_mem; intro e he
  have ee : e = [] := by simpa [stocks] using he
  subst ee
  have fr : Frontier (names p) := by
    rw [show names p = Octet.up from stock_names _ _ hp]; exact Returns.roots
  apply mass_mono; intro xs
  cases f : fault (h k) cfg (compile P []) ⟨p,c⟩ [] xs (ballot P) with
  | false => rw [sound (h k) cfg strict hl P ⟨p,c⟩ xs fr f]; exact Nat.le_refl _
  | true => simp [flag]; split <;> omega

/-- **Profile 6, continued after `noMask`.** Strict counting, two routes, 128-bit fields.
With `q` the remaining receiver budget, `2q/2^128 + q/2^8704` bounds the probability of an
accepted unsolicited set or a mismatch of the sender's issue. -/
theorem wide_net (P : Net 1024 16 m label [] r) (cfg : Config) (strict : cfg.strict = true)
    (hl : label.length = 8) (c : Nat) :
    N 16 * R 1024 16 * errors (byteKeys 1104) Post.wideHash cfg P c ≤
      (2 * Post.budget (wire cfg) c r * R 1024 16 + Post.budget (wire cfg) c r * N 16) *
        total2 (d := 1024) (w := 16) (byteKeys 1104) Octet.up [] r :=
  Nat.le_trans (Nat.mul_le_mul_left _ (auth_reduction _ _ cfg strict hl P c))
    (wide_onward cfg strict (compile P []) c (ballot P))

end Retry.Renewal.Onward
