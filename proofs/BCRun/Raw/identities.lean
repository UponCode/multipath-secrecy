import BCRun.Controller

set_option autoImplicit false

/-! `controller._identities`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def identities_sc : Scope :=
  ⟨[n!"a", n!"b", n!"label", n!"depth", n!"device", n!"role", n!"ep"], [], [], identities_around.imports⟩

theorem raw_identities (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (ra rb : Ref) (a b : Adr) (ca cb na nb : Nat)
    (ha : Co s ca a) (hb : Co s cb b) (ea : Ep s w ra a na) (eb : Ep s w rb b nb) (lb depth : Nat) :
    Ends q s.txns (Host.identities ra rb lb depth) w (supply s.env)
      (fun x v s' w' => v = .tup [namedV x.1, namedV x.2] ∧ Mem s w s' w') (fun s' w' => Mem s w s' w')
      (call C (d + 1) .identities none y [.obj (.ref ca), .obj (.ref cb), labelV lb, nat depth] [] s) := by
  refine of_tree identities_same C d .identities none rfl y _ _ s identities_sc
    [n!"a", n!"b", n!"label", n!"depth"] false 3 rfl rfl rfl rfl rfl rfl ?_
  have h1 := ea.obj
  have h2 := eb.obj
  have c1 := ha.cell
  have c2 := hb.cell
  have l1 := ha.lt
  have l2 := hb.lt
  have l3 := ea.obj_lt
  have l4 := eb.obj_lt
  ev [identities_src, Src.eval, identities_body, h, c1, c2, h1, h2]
  simp only [Host.identities, Host.each, tr, ends_attr]
  splits
  · exact .exc (by left) h hq (isExc _ _) .raise (by same_files)
  · exact .exc (by left) h hq (isExc _ _) .raise (by same_files)
  · exact .exc (by left) h hq (isExc _ _) .raise (by same_files)
  · exact .exc (by left) h hq (isExc _ _) .raise (by same_files)
  · exact .exc (by left) h hq (isExc _ _) .raise (by same_files)
  · exact .exc (by left) h hq (isExc _ _) .raise (by same_files)
  · exact .exc (by left) h hq (isExc _ _) .raise (by same_files)
  · exact .exc (by left) h hq (isExc _ _) .raise (by same_files)
  · exact .ret (by left) h hq (.pure _) ⟨rfl, by same_files⟩

end BCRun
