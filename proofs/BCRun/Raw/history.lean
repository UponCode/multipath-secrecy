import BCRun.Controller

set_option autoImplicit false

/-! `Controller._history`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def history_sc : Scope := ⟨[n!"self", n!"row"], [], [], Controller_history_around.imports⟩

/-- `type(x) is str and x` -/
def isText (v : V) : Bool := match v with | .obj (.named _ n) => decide (n ≠ 0) | _ => false

def history_gen (C : Crypto) (k a b : Nat) (s : St) :
    GenOf C .Controller_history 0 [] k s [namedV a, namedV b] (fun v => v) where
  tgt := .name n!"x"
  itr := .name n!"row"
  elt := Controller_history_0_elt
  cx := Controller_history_0_around
  c := Controller_history_0_code
  same := Controller_history_0_same
  code := rfl
  sc := ⟨[dot0, n!"x"], [], [n!"self", n!"row"], Controller_history_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"x" (some v), ha.set _, by simp only [bc], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp only [bc, Controller_history_0_elt, ht]

/-- The two stamps of the policy. The condition under `q`: neither is the empty string, which Python tests
and the translation replaces by a refusal of the surroundings. -/
theorem raw_history (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (o p n : Nat) (fs : List (Name × V))
    (hd : Desk s o p fs n) (hr : fs.lookup n!"_registry" = some (.obj (.path .site)))
    (hm : q → ∀ x, w.policy = some x → x.prior ≠ 0 ∧ x.pending ≠ 0) :
    Ends q s.txns Host.Controller.history w (supply s.env)
      (fun x v s' w' => v = .tup (x.map namedV) ∧
        (∃ z, w.policy = some z ∧ x = [z.prior, z.pending] ∧ z.prior ≠ 0 ∧ z.pending ≠ 0) ∧ Mem s w s' w')
      (fun s' w' => Mem s w s' w')
      (call C (d + 2) .Controller_history none y [.obj (.ref o)] [] s) := by
  refine of_tree Controller_history_same C (d + 1) .Controller_history none rfl y _ _ s history_sc
    [n!"self"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨h1, h2, h3, l1, l2⟩ := hd
  have fp := f.policy
  ev [Controller_history_src, Src.eval, Controller_history_body, Controller_history_0_gens, h, h1, h2, h3, hr]
  simp only [Host.Controller.history, Host.Policy.read, tr]
  dop e1
  rcases hp : s.world.policy with _ | z
  · go
    exact .exc (by left) h (by calm) (isExc _ _) (.bind_raised (.fails (by rw [fp, hp]; rfl))) (by closing)
  · go
    have hz : w.policy = some z := fp.trans hp
    search history_gen C _ z.prior z.pending _, isText
    simp only [bc, List.all_cons, List.all_nil, isText]
    refine Done.step (.done (by rw [hz]; rfl)) ?_
    splits
    · next c =>
      exact .exc (by left) h (by calm) (isExc _ _) (.bind_raised (.refused fun x => (hm x z hz).2 (c (hm x z hz).1)))
        (by closing)
    · next c =>
      exact .ret (by left) h (by calm) (.bind (.done rfl) (.pure _)) ⟨rfl, ⟨z, rfl, rfl, Classical.not_imp.mp c⟩, by closing⟩

end BCRun
