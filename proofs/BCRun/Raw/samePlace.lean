import BCRun.Lib3b

set_option autoImplicit false

/-! `Endpoint._same_place`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Handover)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The dictionary that `_record` makes for a recorded handover. -/
def recordCell (h : Handover) : Cell := dictV
  [(n!"role", strV (if h.issuer then n!"issuer" else n!"taker")), (n!"new_session", labelV h.next),
   (n!"identifiers", .obj .unknown), (n!"document", bytesV h.document), (n!"digest", .obj .unknown),
   (n!"new_store", pathV (.store h.place false)), (n!"new_anchor", pathV (.anchor h.place false))]

def samePlace_sc : Scope :=
  ⟨[n!"record", n!"new_store", n!"new_anchor", n!"given", n!"kept"], [], [], Endpoint_samePlace_around.imports⟩

/-- `_same_place(record, new_store, new_anchor)` for the two paths of one new store: an exception if and only
if it is not the recorded one. -/
theorem raw_samePlace (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (i : Nat) (k : Handover) (hr : s.cell i = some (recordCell k))
    (hi : i < s.next) (p : Ref) :
    Ends q s.txns (Host.Endpoint.samePlace k p) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ w' = w ∧ s'.world = s.world ∧ Grow [] s s')
      (fun s' w' => w' = w ∧ s'.world = s.world ∧ Grow [] s s')
      (call C (d + 1) .Endpoint_samePlace none y
        [.obj (.ref i), .obj (.path (.store p false)), .obj (.path (.anchor p false))] [] s) := by
  refine of_tree Endpoint_samePlace_same C d .Endpoint_samePlace none rfl y _ _ s samePlace_sc
    [n!"record", n!"new_store", n!"new_anchor"] false 3 rfl rfl (by rfl) rfl rfl rfl ?_
  simp only [recordCell, dictV, List.map_cons, List.map_nil] at hr
  ev [Endpoint_samePlace_src, Src.eval, Endpoint_samePlace_body, h, hr]
  simp only [Host.Endpoint.samePlace, tr]
  splits
  · raises .raise, ⟨rfl, rfl, by grows⟩
  · returns (.pure _), ⟨rfl, rfl, rfl, by grows⟩

end BCRun
