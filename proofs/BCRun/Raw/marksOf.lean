import BCRun.Controller

set_option autoImplicit false

/-! `controller._marks`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def marksOf_sc : Scope := ⟨[n!"a", n!"b"], [], [], marksOf_around.imports⟩

/-- The marks of two handles, read from the endpoints of two `Core` objects. -/
theorem raw_marksOf (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (ra rb : Ref) (a b : Adr) (ca cb na nb : Nat)
    (ha : Co s ca a) (hb : Co s cb b)
    (ea : Ep s w ra a na) (eb : Ep s w rb b nb) :
    Ends q s.txns (Host.marksOf ra rb) w (supply s.env)
      (fun x v s' w' => v = .tup [nat x.1, nat x.2] ∧ x = ((w.handle ra).mark, (w.handle rb).mark) ∧
        s' = s ∧ w' = w) (fun _ _ => False)
      (call C (d + 1) .marksOf none y [.obj (.ref ca), .obj (.ref cb)] [] s) := by
  refine of_tree marksOf_same C d .marksOf none rfl y _ _ s marksOf_sc
    [n!"a", n!"b"] false 0 rfl rfl rfl rfl rfl rfl ?_
  have h1 := ea.obj
  have h2 := eb.obj
  have c1 := ha.cell
  have c2 := hb.cell
  ev [marksOf_src, Src.eval, marksOf_body, h, c1, c2, h1, h2]
  exact .returns h hq (.bind .attr (.bind .attr (.pure _))) ⟨rfl, rfl, rfl, rfl⟩

end BCRun
