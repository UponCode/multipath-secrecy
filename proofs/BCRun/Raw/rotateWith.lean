import BCRun.WithCore
import BCRun.Raw.rotateIn

set_option autoImplicit false

/-! `controller.Controller.rotate`: the `with` statement over the two endpoints of the next epoch. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Role Loose Request Bytes Word serialOf Handover)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The managers of the `with` block in front. -/
def withItems : Stmts → Items
  | .cons (.with_ m _) _ => m
  | _ => .nil

section
variable {c : CAdr} {s0 s : St} {w0 w : World} {la lb : Ref}

/-- The addresses that two constructors have handed out one after the other. -/
theorem Newly.apart {q : Prop} {k k' na nb : Nat} {s1 s2 : St} {w1 w2 : World} {x z : Adr} (hc : Ct s w c na nb)
    (new : ∀ r ∈ [la, lb], r ≠ w.ctl.a ∧ r ≠ w.ctl.b) (ne : la ≠ lb) (n1 : Newly q la k s w x s1 w1) (h1 : Held la s.next x s1 w1)
    (n2 : Newly q lb k' s1 w1 z s2 w2) : Apart c s w la lb s.next s1.next x z := by
  obtain ⟨_, i1⟩ := n1.isOpen
  obtain ⟨_, i2⟩ := n2.isOpen
  obtain ⟨_, e⟩ := h1.ep
  have a1 := i1.db; have a2 := i1.pend; have a3 := n1.obj
  have b1 := i2.db; have b2 := i2.pend; have b3 := n2.obj
  have up : s.next + 1 ≤ s1.next := n1.opening.grow.next
  simp only [St.alloc] at a1 a2 b1 b2
  refine ⟨hc.below, new, ne, ?_, ?_, ?_⟩ <;> intro l hl <;>
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
  · omega
  · omega
  · have := h1.co.lt; have := e.obj_lt; have := e.db_lt; have := e.pend_lt
    omega

/-- The `with` statement of `rotate`. -/
theorem rotate_with (q : Prop) (C : Crypto) (d k kr na nb : Nat) (y : Yield) (h : s.mode = .live) (hq : q → Quiet s.env)
    (f : Files s.world w) (hc : Ct s w c na nb) (R : Ready q c s w 0 0) (new : ∀ r ∈ [la, lb], r ≠ w.ctl.a ∧ r ≠ w.ctl.b)
    (ne : la ≠ lb) (req : Loose Request) (ha : Asked req (serialOf req)) (label : Nat) (hlb : label < 18446744073709551616)
    (bd : q → w.ctl.depth + 1 < 9223372036854775808) (t : Nat) (kvs : List (V × V)) (doc : Bytes)
    (tc : s.cell t = some (.dict kvs)) (tl : t < s.next) (td : dictFind (strV n!"document") kvs = some (some (bytesV doc)))
    (N : Next q C d k kr la lb w) (L : PyBC.Env Obj)
    (l1 : L n!"self" = some (.obj (.ref c.obj))) (l2 : L n!"req" = some (requestV req)) (l3 : L n!"a" = some (.obj (.ref c.ca)))
    (l4 : L n!"depth" = some (.lit (.int (w.ctl.depth + 1)))) (l5 : L n!"label" = some (.lit (.bytes (encB (labelBytes label)))))
    (l6 : L n!"left" = some (.tup [storeV la, anchorV la])) (l7 : L n!"right" = some (.tup [storeV lb, anchorV lb]))
    (l8 : L n!"taken" = some (.obj (.ref t))) :
    Done (EndsL q s.txns (Host.withCore la fun x => Host.withCore lb fun y => rotateIn C req w.ctl.a doc label (w.ctl.depth + 1) x y)
        w (supply s.env)
      (fun _ fl L' s' w' => fl = .go ∧ L' n!"depth" = some (.lit (.int (w.ctl.depth + 1))) ∧ PostN [la, lb] 0 0 c s w s' w')
      (fun _ s' w' => PostN [la, lb] 0 0 c s w s' w'))
      (evalWith (prims C (call C (d + 5)) .Controller_rotate y) 0 rotate_sc (withItems (dropS 13 Controller_rotate_body))
        (evalSs (prims C (call C (d + 5)) .Controller_rotate y) 0 rotate_sc (withBody (dropS 13 Controller_rotate_body)) none) none L s) := by
  obtain ⟨B, hB⟩ : ∃ B, B = evalSs (prims C (call C (d + 5)) .Controller_rotate y) 0 rotate_sc (withBody (dropS 13 Controller_rotate_body)) none :=
    ⟨_, rfl⟩
  rw [← hB]
  simp only [Controller_rotate_body, dropS, withItems]
  have p0 : PostN [la, lb] 0 0 c s w s w := (PostC.refl hc f).wide
  refine Done.weaken (with_core (r := la) noYield _ (Newly q la (k + 1) s w) (open_core q C d k noYield s w la h hq f R.below
      (fun i z e => (N.row1 i z e).mono (by omega)) N.first) ?_
    (fun a _ fl L' s' w' => fl = .go ∧ L' n!"depth" = some (.lit (.int (w.ctl.depth + 1))) ∧ (∀ l ∈ a.own, s.next ≤ l) ∧
      PostN [la, lb] 0 0 c s w s' w')
    (fun a _ s' w' => (∀ l ∈ a.own, s.next ≤ l) ∧ PostN [la, lb] 0 0 c s w s' w') ?_) ?_ ?_
  · ev [h, l6, storeV, anchorV]
    rcases call C (d + 5) .Core_open none noYield _ _ _ with ⟨_ | _, _⟩ <;> rfl
  · intro s1 w1 a m1 q1 h1 i1
    have p1 : PostN [la, lb] 0 0 c s w s1 w1 := p0.opening hc.below new (by simp) i1.opening i1.alike
    have t1 := p1.grow.txns
    have far : ∀ l ∈ a.own, s.next ≤ l := by
      obtain ⟨_, x⟩ := i1.isOpen
      have := x.db; have := x.pend; have := i1.obj
      simp only [St.alloc] at *
      intro l hl
      simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
      omega
    ev [m1]
    rw [← t1]
    refine Done.weaken (with_core (r := lb) noYield _ (Newly q lb (k + 1) s1 w1) (open_core q C d k noYield s1 w1 lb m1 q1 p1.files
      (by rw [t1]; exact fun t k => Nat.lt_of_lt_of_le (R.below t k) p1.grow.next)
      (fun i z e => (N.row2 i w1 i1.gave z e).mono (by omega)) (N.second w1 i1.gave)) ?_
      (fun a2 _ fl L' s' w' => fl = .go ∧ L' n!"depth" = some (.lit (.int (w.ctl.depth + 1))) ∧
        Apart c s w la lb s.next s1.next a a2 ∧ ∃ mx my, Duo c s w la lb s.next s1.next a a2 0 0 mx my s' w')
      (fun a2 _ s' w' => Apart c s w la lb s.next s1.next a a2 ∧ ∃ mx my, Duo c s w la lb s.next s1.next a a2 0 0 mx my s' w') ?_) ?_ ?_
    · ev [m1, l7, storeV, anchorV]
      rcases call C (d + 5) .Core_open none noYield _ _ _ with ⟨_ | _, _⟩ <;> rfl
    · intro s2 w2 b m2 q2 h2 i2
      have p2 : PostN [la, lb] 0 0 c s w s2 w2 := p1.opening hc.below new (by simp) i2.opening i2.alike
      have t2 := p2.grow.txns
      have A := i1.apart hc new ne h1 i2
      have D : Duo c s w la lb s.next s1.next a b 0 0 (w2.handle la).mark (w2.handle lb).mark s2 w2 :=
        ⟨p2, h1.opening ne i2.opening, h2, Nat.le_refl _, Nat.le_refl _⟩
      have g : Grow [s.next, s1.next] s s2 :=
        (((Grow.alloc (.refl [s.next] _) _).trans i1.opening.grow).mono (by simp)).trans
          (((Grow.alloc (.refl [s1.next] _) _).trans i2.opening.grow).mono (by simp))
      have up : s.next + 1 ≤ s1.next := i1.opening.grow.next
      have key := rotate_in q C d kr y A D m2 q2 R req ha label hlb (fun i => by
          obtain ⟨_, _, _, _, _, z, _, e, _, _, _, _, m⟩ := i1.isOpen
          obtain ⟨_, _, _, _, _, z', _, e', _, _, _, _, m'⟩ := i2.isOpen
          have := (N.row1 i z e).1
          have := (N.row2 i w1 i1.gave z' e').1
          have := bd i
          rw [i2.opening.others la ne]
          omega)
        (fun i => by obtain ⟨_, x⟩ := i2.isOpen; exact x.loaded i) t kvs doc
        ((g.cells t tl (by simp; omega)).trans tc) (Nat.lt_of_lt_of_le tl g.next) td (N.unlocks w1 w2 _ _ _ i1.gave i2.gave) (by rw [i2.opening.others la ne]; exact i1.marked) i2.marked
        ((L.set n!"x" (some (.obj (.ref s.next)))).set n!"y" (some (.obj (.ref s1.next))))
        ⟨by simp only [bc, l1], by simp only [bc, l2], by simp only [bc, l3], by simp only [bc, l4], by simp only [bc, l5],
          by simp only [bc], by simp only [bc]⟩ (by simp only [bc, l8])
      rw [← hB, t2, ← t1] at key
      ev [m2]
      exact key.weaken (fun _ _ _ _ _ e => ⟨e.2.2.hy, e.1, e.2.1, A, _, _, e.2.2⟩) fun _ _ _ e => ⟨e.hy, A, _, _, e⟩
    · rintro _ fl L' s3 w3 ⟨a2, s2, w2, ⟨rfl, k1, A, _, _, D⟩, sh⟩
      exact ⟨(D.shutY A sh).2, rfl, k1, far, (D.shutY A sh).1⟩
    · rintro L' s3 w3 (⟨-, o, al⟩ | ⟨a2, s2, w2, ⟨A, _, _, D⟩, sh⟩)
      · exact ⟨h1.opening ne o, far, p1.opening hc.below new (by simp) o al⟩
      · exact ⟨(D.shutY A sh).2, far, (D.shutY A sh).1⟩
  · rintro _ fl L' s3 w3 ⟨a, s2, w2, ⟨rfl, k1, far, p2⟩, sh⟩
    exact ⟨rfl, k1, p2.shut hc.below new (by simp) far sh⟩
  · rintro L' s3 w3 (⟨-, o, al⟩ | ⟨a, s2, w2, ⟨far, p2⟩, sh⟩)
    · exact p0.opening hc.below new (by simp) o al
    · exact p2.shut hc.below new (by simp) far sh
end
end BCRun
