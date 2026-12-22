import BCRun.Args
import BCRun.Keys
import BCRun.Raw.fetchLocal

set_option autoImplicit false

/-! `controller.Controller._agree`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Batch Bytes)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `batch_ok` is the rule of the translation. -/
theorem batchOk_rule (a b c d : Nat) : batchOk a b c d = Host.rule Dispatch.batchDecision a b c d 0 := by
  unfold Host.rule batchOk
  rw [Dispatch.compile_correct]
  simp only [Dispatch.batchDecision, Dispatch.run, Dispatch.Term.read]
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> omega

/-- `len(k) == KEY_BYTES` -/
def full (v : V) : Bool := match v with | .lit (.bytes n) => decide ((decB n).length = 32) | _ => false
theorem full_key (k : Bytes) : full (bytesV k) = decide (k.length = 32) := by unfold full bytesV; simp only [decB_encB]
@[bc] theorem full_bytes (k : Bytes) : full (.lit (.bytes (encB k))) = decide (k.length = 32) := full_key k
theorem all_full (ks : List Bytes) : (ks.map bytesV).all full = ks.all fun k => decide (k.length = 32) := by
  rw [List.all_map]; congr 1; funext k; exact full_key k

def agree_gen (C : Crypto) (k : Nat) (ks : List Bytes) (s : St) :
    GenOf C .Controller_agree 0 [] k s (ks.map bytesV) (fun v => boolV (full v)) where
  tgt := .name n!"k"
  itr := .attr (.name n!"fetched") n!"keys"
  elt := Controller_agree_0_elt
  cx := Controller_agree_0_around
  c := Controller_agree_0_code
  same := Controller_agree_0_same
  code := rfl
  sc := ⟨[dot0, n!"k"], [], [n!"issued", n!"fetched"], Controller_agree_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"k" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    simp only [bc, Controller_agree_0_elt, ht, bytesV]

def agree_sc : Scope := ⟨[n!"issued", n!"fetched"], [], [], Controller_agree_around.imports⟩

/-- The comparison of two batches by the generated rule. -/
theorem raw_agree (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (issued fetched : Batch) :
    Ends q s.txns (Host.Controller.agree issued fetched) w (supply s.env)
      (fun x v s' w' => v = nat x ∧ Mem s w s' w') (fun s' w' => Mem s w s' w')
      (call C (d + 2) .Controller_agree none y [localV issued, localV fetched] [] s) := by
  refine of_tree Controller_agree_same C (d + 1) .Controller_agree none rfl y _ _ s agree_sc
    [n!"issued", n!"fetched"] false 0 rfl rfl rfl rfl rfl rfl ?_
  ev [Controller_agree_src, Src.eval, Controller_agree_body, Controller_agree_0_gens, localV, h]
  simp only [Host.Controller.agree, tr]
  search agree_gen C _ fetched.keys _, full
  rw [all_full]
  go
  rw [batchOk_rule]
  exact .ret rfl h hq (.pure _) ⟨rfl, by same_files⟩

end BCRun
