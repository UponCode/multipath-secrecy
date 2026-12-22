import BCRun.Answers
import BCRun.Loose3
import BCRun.Raw.provision

set_option autoImplicit false

/-! `create`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def create_sc : Scope :=
  ⟨[n!"store", n!"anchor", n!"role", n!"seed", n!"session", n!"limit", n!"rotation_starts", n!"session_cap", n!"stream", n!"managed"],
    [], [], create_around.imports⟩

/-- The arguments of `provision` in this call, in the order of its parameters. -/
def provisionArgs (p : Ref) (role : Role) (seed : Bytes) (session limit starts cap : Nat) : List V :=
  [storeV p, roleV role, bytesV seed, direction, .obj .pilot6, labelV session, nat limit, nat limit, anchorV p, boolV true,
    boolV false, noneV, nat 0, boolV true, nat starts, nat cap, boolV true, boolV true]

/-- `create(store, anchor, role, seed, session, limit=.., rotation_starts=.., session_cap=.., stream=True, managed=True)`:
`provision` with the same values, for any theorem about `provision`. `K`, `P`: what `provision` leaves behind, after a value and after an
exception. The conditions
under `q` are the tests that Python makes and the translation leaves to the surroundings. -/
theorem raw_createWith (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (p : Ref) (role : Role)
    (seed : Bytes) (session limit starts cap : Nat) (h : s.mode = .live) (hq : q → Quiet s.env)
    (hl : q → 5 ≤ limit ∧ limit ≤ 9223372036854775807 ∧ 5 ≤ starts) (P K : St → World → Prop) (start : P s w)
    (h_provision : ∀ y : Yield, Ends q s.txns (Host.provision (.final p) role seed session limit limit none 0 starts cap) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ K s' w') P
      (call C d .provision none y (provisionArgs p role seed session limit starts cap) [] s)) :
    Ends q s.txns (Host.create p role seed session limit starts cap) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ K s' w') P
      (call C (d + 1) .create none y [storeV p, anchorV p, roleV role, bytesV seed, labelV session, nat limit, nat starts, nat cap,
        boolV true, boolV true] [] s) := by
  refine of_tree create_same C d .create none rfl y _ _ s create_sc
    [n!"store", n!"anchor", n!"role", n!"seed", n!"session", n!"limit", n!"rotation_starts", n!"session_cap", n!"stream",
      n!"managed"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [create_src, Src.eval, create_body, h, storeV, anchorV]
  simp only [Host.create, tr]
  by_cases a : 5 ≤ limit ∧ limit ≤ 9223372036854775807 ∧ 5 ≤ starts
  rotate_left
  · -- Python raises, the translation is refused
    splits
    all_goals first
      | (exfalso; omega)
      | (raises (.bind_raised (.refused fun x => by have := hl x; omega)), start)
  obtain ⟨a1, a2, a3⟩ := a
  have b1 : 1 ≤ limit := by omega
  have b2 : ¬limit < 4 := by omega
  have b3 : ¬limit < 5 := by omega
  have b4 : ¬starts < 5 := by omega
  by_cases b5 : 1 < cap
  all_goals
    ev [h, b1, a2, b2, b3, b4, b5]
    refine Done.step (.done rfl) ?_
    refine Done.step (.done rfl) ?_
    refine Done.step (.done rfl) ?_
    refine Done.step (.done rfl) ?_
    callee h_provision _
    intro v s1 _ w1 h1 q1 ⟨hv, k⟩
    subst v
    go
    returns (.pure _), ⟨rfl, k⟩

/-- **`create`.** After a value the two files of the place hold exactly the new store and its mark; in every case nothing else has
changed. The conditions under `q` are the tests that Python makes and the translation leaves to the surroundings, the numbers that
fit into the columns of SQLite, and that no mark is there yet. -/
theorem raw_create (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (p : Ref) (role : Role)
    (seed : Bytes) (session limit starts cap : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (hl : q → 5 ≤ limit ∧ limit ≤ 9223372036854775807 ∧ 5 ≤ starts ∧ Allotted session 0 starts cap) (free : q → w.anchor p = none)
    (ht : ∀ j, s.next ≤ j → s.txns.lookup j = none) :
    Ends q s.txns (Host.create p role seed session limit starts cap) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Beside (.final p) s w s' w' ∧ seed.length = 2272 ∧ Allotted session 0 starts cap ∧
        ∃ i, 0 < i ∧ w' = (Slot.final p).marked ((Slot.final p).fill w (Host.madeStore role seed session limit limit none 0 starts cap i)) (i, 0))
      (Beside (.final p) s w)
      (call C (d + 3) .create none y [storeV p, anchorV p, roleV role, bytesV seed, labelV session, nat limit, nat starts, nat cap,
        boolV true, boolV true] [] s) := by
  refine raw_createWith q C (d + 2) y s w p role seed session limit starts cap h hq (fun x => ⟨(hl x).1, (hl x).2.1, (hl x).2.2.1⟩) _
    (fun s' w' => Beside (.final p) s w s' w' ∧ _) ⟨f, .refl _ _, rfl⟩ fun y => ?_
  exact raw_provision q C d y s w (.final p) role seed session limit limit none 0 starts cap h hq f
    (fun x => ⟨(hl x).2.2.2, by have := (hl x).2.1; omega, by have := (hl x).2.1; omega⟩)
    (fun x => (congrFun f.anchor p).symm.trans (free x)) (fun _ e => nomatch e) ht

end BCRun
