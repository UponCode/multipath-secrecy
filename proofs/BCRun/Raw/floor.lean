import BCRun.Controller

set_option autoImplicit false

/-! `Controller._floor`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def floor_sc : Scope := ⟨[n!"self", n!"marks"], [], [], Controller_floor_around.imports⟩

/-- `type(n) is not int or n < 1` -/
def below1 (v : V) : Bool := match v with | .lit (.int n) => decide (n < 1) | _ => true

def floor_gen (C : Crypto) (k a b : Nat) (s : St) :
    GenOf C .Controller_floor 0 [] k s [nat a, nat b] (fun v => boolV (below1 v)) where
  tgt := .name n!"n"
  itr := .name n!"marks"
  elt := Controller_floor_0_elt
  cx := Controller_floor_0_around
  c := Controller_floor_0_code
  same := Controller_floor_0_same
  code := rfl
  sc := ⟨[dot0, n!"n"], [], [n!"self", n!"marks"], Controller_floor_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"n" (some v), ha.set _, by simp only [bc], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;>
      simp only [bc, Controller_floor_0_elt, ht, below1]

/-- The checkpoint of the policy. The condition under `q`: the two marks are at least 1, which Python
tests and the translation replaces by a refusal of the surroundings. -/
theorem raw_floor (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (o p n : Nat) (fs : List (Name × V))
    (hd : Desk s o p fs n)
    (hm : q → ∀ x, w.policy = some x → 1 ≤ x.sender ∧ 1 ≤ x.receiver) :
    Ends q s.txns Host.Controller.floor w (supply s.env)
      (fun x v s' w' => v = .tup [nat x.1, nat x.2] ∧
        (∃ z, w.policy = some z ∧ x = (z.sender, z.receiver)) ∧ Mem s w s' w') (fun s' w' => Mem s w s' w')
      (call C (d + 2) .Controller_floor none y [.obj (.ref o)] [] s) := by
  refine of_tree Controller_floor_same C (d + 1) .Controller_floor none rfl y _ _ s floor_sc
    [n!"self"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨h1, h2, h3, l1, l2⟩ := hd
  have fp := f.policy
  ev [Controller_floor_src, Src.eval, Controller_floor_body, Controller_floor_0_gens, h, h1, h2, h3]
  simp only [Host.Controller.floor, Host.Policy.read, tr]
  dop e1
  tdone
  rcases hp : s.world.policy with _ | z
  · go
    exact .exc (by left) h (by calm) (isExc _ _) (.bind_raised (.fails (by rw [fp, hp]; rfl))) (by closing)
  · go
    dop e2

    search floor_gen C _ z.sender z.receiver _, below1
    simp only [bc, List.any_cons, List.any_nil, below1]
    have hz : w.policy = some z := fp.trans hp
    refine Done.step (.done (by rw [hz]; rfl)) ?_
    splits
    · next c =>
      exact .exc (by left) h (by calm) (isExc _ _) (.bind_raised (.refused fun x => by
        have := hm x z hz; omega)) (by closing)
    · exact .ret (by left) h (by calm) (.bind (.done rfl) (.pure _)) ⟨rfl, ⟨z, rfl, rfl⟩, by closing⟩

end BCRun
