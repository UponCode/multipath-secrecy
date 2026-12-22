import BCRun.StatusTree
import BCRun.CoreObj
import BCRun.Reads
import BCRun.Dict
import BCRun.Raw.transition

set_option autoImplicit false

/-! The expressions of `Core.status`: their values, and that they change nothing. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Store Device Handle Spot Status Word)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def status_sc : Scope := ⟨[n!"self", n!"ep", n!"blocks", n!"pending", n!"phase", n!"application", n!"options",
  n!"starts_left", n!"missing", n!"starts", n!"width", n!"reserved", n!"masks", n!"checks", n!"answers", n!"released",
  n!"state", n!"available", n!"can_issue", n!"can_rotate", n!"held"], [], [], Core_status_around.imports⟩

/-- The position that `status` reports. -/
def spotV (p : Spot) : V := .obj (.inst .StreamPosition [labelV p.session, nat p.generation, nat p.name])
def optSpotV : Option Spot → V
  | none => noneV
  | some p => spotV p

theorem intOf_read (x : Int) : intOf (intV x) = some x := by cases x <;> rfl

/-- The words that name a state. -/
def wordV : Word → V
  | .handedOut => strV n!"handed_out"
  | .taken => strV n!"taken"
  | .needsNew => strV n!"needs_new_provisioning"
  | .refused => strV n!"ticket_refused"
  | .opened => strV n!"opened"
  | .waitingReceipt => strV n!"waiting_receipt"
  | .retired => strV n!"retired"
  | .closed => strV n!"closed"
  | .waitingActivation => strV n!"waiting_activation"
  | .frozen => strV n!"frozen"
  | .pending => strV n!"pending"
  | .open => strV n!"open"

/-- The state that `status` reports. -/
def stateOf (h : Handle) (phase : Nat) (out : Option Spot) : Word :=
  if h.abandoned then .retired else if h.closed then .closed else if h.locked then .waitingReceipt
  else if phase = 2 then .waitingActivation else if phase = 1 then .frozen
  else if !h.pending.isEmpty || out.isSome then .pending else .open

/-- What the expressions need from the heap: the endpoint, its dictionary `pending` and the `Core`. -/
structure Here (r : Ref) (a : Adr) (c : Nat) (h : Handle) (s : St) : Prop where
  live : s.mode = .live
  obj : s.cell a.obj = some (.inst .Store (epFields r h a))
  pend : ∃ kvs, s.cell a.pend = some (.dict kvs) ∧ (kvs = [] ↔ h.pending = [])
  core : s.cell c = some (.inst .Core (coreFields a))

section
variable (C : Crypto) (run : Runner) (y : Yield) (L : PyBC.Env Obj) (s : St) {r : Ref} {a : Adr} {c : Nat} {h : Handle}

/-- `self._transition()` as an equation. -/
theorem call_transition (d : Nat) (z : Here r a c h s) :
    call C (d + 1) .Core_transition none y [.obj (.ref c)] [] s =
      (.ok (boolV (decide (h.depth + 1 < h.sessionCap))), s) := by
  refine of_tree (P := fun o => o = _) Core_transition_same C d .Core_transition none rfl y _ _ s
    transition_sc [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Core_transition_src, Src.eval, Core_transition_body, z.live, z.obj, z.core]

theorem missing_val (z : Here r a c h s) (out : Option Spot) (reserved starts : Nat)
    (l1 : L n!"ep" = some (.obj (.ref a.obj))) (l2 : L n!"pending" = some (optSpotV out))
    (l3 : L n!"reserved" = some (nat reserved)) (l4 : L n!"width" = some (nat 4)) (l5 : L n!"starts" = some (nat starts)) :
    (evalE (prims C run .Core_status y) 0 status_sc status_missing).val L none s =
      some (.ok (boolV (decide (reserved < min 4 starts) && (h.pending.isEmpty && (out.isNone && !h.closed)))), s) := by
  obtain ⟨hm, eo, ⟨kvs, ep, hp⟩, _⟩ := z
  have he : kvs.isEmpty = h.pending.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]; exact hp
  unfold status_missing
  rcases hk : h.pending.isEmpty with _ | _ <;> rw [hk] at he <;> cases out <;> rcases hc : h.closed with _ | _ <;>
  · by_cases h1 : starts < 4
    · have e : min 4 starts = starts := by omega
      rw [e]
      by_cases h2 : reserved < starts <;> ev [hm, eo, ep, l1, l2, l3, l4, l5, h1, h2, he, hc, optSpotV, spotV, Option.isNone]
    · have e : min 4 starts = 4 := by omega
      rw [e]
      by_cases h2 : reserved < 4 <;> ev [hm, eo, ep, l1, l2, l3, l4, l5, h1, h2, he, hc, optSpotV, spotV, Option.isNone]

theorem state_val (z : Here r a c h s) (out : Option Spot) (phase : Nat)
    (l1 : L n!"ep" = some (.obj (.ref a.obj))) (l2 : L n!"pending" = some (optSpotV out))
    (l3 : L n!"phase" = some (nat phase)) :
    (evalE (prims C run .Core_status y) 0 status_sc status_state).val L none s =
      some (.ok (wordV (stateOf h phase out)), s) := by
  obtain ⟨hm, eo, ⟨kvs, ep, hp⟩, _⟩ := z
  have he : kvs.isEmpty = h.pending.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]; exact hp
  unfold status_state stateOf
  rcases hk : h.pending.isEmpty with _ | _ <;> rw [hk] at he <;> cases out <;>
    rcases h1 : h.abandoned with _ | _ <;> rcases h2 : h.closed with _ | _ <;> rcases h3 : h.locked with _ | _ <;>
    by_cases h4 : phase = 2 <;> by_cases h5 : phase = 1 <;> (try omega) <;>
    ev [hm, eo, ep, l1, l2, l3, h1, h2, h3, h4, h5, he, optSpotV, spotV, wordV, Option.isSome, Bool.or_true, Bool.or_false]

theorem available_val (z : Here r a c h s) (st : Word) (m : Bool)
    (l1 : L n!"ep" = some (.obj (.ref a.obj))) (l2 : L n!"state" = some (wordV st)) (l3 : L n!"missing" = some (boolV m)) :
    (evalE (prims C run .Core_status y) 0 status_sc status_available).val L none s =
      some (.ok (boolV (decide (h.role = .alice) && (decide (st = .open) && !m))), s) := by
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_available
  by_cases h1 : h.role = .alice
  · cases st <;> cases m <;> ev [hm, eo, l1, l2, l3, h1, wordV]
  · ev [hm, eo, l1, l2, l3, h1]

/-- No whole batch leaves a stream store. -/
theorem issue_val (d : Nat) (z : Here r a c h s) (m : Bool)
    (l0 : L n!"self" = some (.obj (.ref c))) (l1 : L n!"ep" = some (.obj (.ref a.obj))) (l2 : L n!"available" = some (boolV m)) :
    (evalE (prims C (call C (d + 1)) .Core_status y) 0 status_sc status_issue).val L none s = some (.ok (boolV false), s) := by
  have hc := call_transition C noYield s d z
  obtain ⟨hm, eo, _, ec⟩ := z
  unfold status_issue
  cases m <;> by_cases h1 : h.depth + 1 < h.sessionCap <;> ev [hm, eo, ec, l0, l1, l2, hc, h1]

theorem rotate_val (d : Nat) (z : Here r a c h s) (m : Bool)
    (l0 : L n!"self" = some (.obj (.ref c))) (l1 : L n!"ep" = some (.obj (.ref a.obj))) (l2 : L n!"available" = some (boolV m)) :
    (evalE (prims C (call C (d + 1)) .Core_status y) 0 status_sc status_rotate).val L none s =
      some (.ok (boolV (m && decide (h.depth + 1 < h.sessionCap))), s) := by
  have hc := call_transition C noYield s d z
  obtain ⟨hm, eo, _, ec⟩ := z
  unfold status_rotate
  cases m <;> ev [hm, eo, ec, l0, l1, l2, hc]

theorem held_val (z : Here r a c h s) (l1 : L n!"ep" = some (.obj (.ref a.obj))) :
    (evalE (prims C run .Core_status y) 0 status_sc status_held).val L none s = some (.ok (nat 3), s) := by
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_held
  ev [hm, eo, l1]

theorem answers_val (z : Here r a c h s) (l1 : L n!"ep" = some (.obj (.ref a.obj))) (v : V) (l2 : L n!"answers" = some v) :
    (evalE (prims C run .Core_status y) 0 status_sc status_remaining_answers).val L none s =
      some (.ok (if h.role = .alice then v else noneV), s) := by
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_remaining_answers
  by_cases h1 : h.role = .alice <;> ev [hm, eo, l1, l2, h1]

/-- The entries of the result that nothing in the controller reads: they have a value, and it does not depend on
the state. -/
def Has (C : Crypto) (d : Nat) (y : Yield) (L : PyBC.Env Obj) (r : Ref) (a : Adr) (c : Nat) (h : Handle) (e : Expr) : Prop :=
  ∃ v, ∀ s, Here r a c h s →
    (evalE (prims C (call C (d + 1)) .Core_status y) 0 status_sc e).val L none s = some (.ok v, s)

variable (d : Nat)
theorem has_local_keys (l1 : L n!"ep" = some (.obj (.ref a.obj))) (m : Bool) (l2 : L n!"available" = some (boolV m)) (i : Nat)
    (l3 : L n!"application" = some (nat i)) : Has C d y L r a c h status_local_keys := by
  cases m
  · refine ⟨nat 0, fun s z => ?_⟩
    obtain ⟨hm, eo, _, _⟩ := z
    unfold status_local_keys
    ev [hm, eo, l1, l2, l3]
  · refine ⟨nat (32 * min 250 i), fun s z => ?_⟩
    obtain ⟨hm, eo, _, _⟩ := z
    unfold status_local_keys
    by_cases h1 : i < 250
    · have : min 250 i = i := by omega
      ev [hm, eo, l1, l2, l3, h1, this]
    · have : min 250 i = 250 := by omega
      ev [hm, eo, l1, l2, l3, h1, this]
theorem has_profile (l1 : L n!"ep" = some (.obj (.ref a.obj))) : Has C d y L r a c h status_profile := by
  refine ⟨strV n!"IC-PILOT-6", fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_profile
  ev [hm, eo, l1]
theorem has_role (l1 : L n!"ep" = some (.obj (.ref a.obj))) : Has C d y L r a c h status_role := by
  refine ⟨roleV h.role, fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_role
  ev [hm, eo, l1]
theorem has_session (l1 : L n!"ep" = some (.obj (.ref a.obj))) : Has C d y L r a c h status_session := by
  refine ⟨textV (hexText (labelBytes h.label)), fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_session
  ev [hm, eo, l1]
theorem has_generation (l1 : L n!"ep" = some (.obj (.ref a.obj))) : Has C d y L r a c h status_generation := by
  refine ⟨nat h.depth, fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_generation
  ev [hm, eo, l1]
theorem has_rotation_first (l1 : L n!"ep" = some (.obj (.ref a.obj))) : Has C d y L r a c h status_rotation_first := by
  refine ⟨boolV true, fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_rotation_first
  ev [hm, eo, l1]
theorem has_session_cap (l1 : L n!"ep" = some (.obj (.ref a.obj))) : Has C d y L r a c h status_session_cap := by
  refine ⟨nat h.sessionCap, fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_session_cap
  ev [hm, eo, l1]
theorem has_stream (l1 : L n!"ep" = some (.obj (.ref a.obj))) : Has C d y L r a c h status_stream := by
  refine ⟨boolV true, fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_stream
  ev [hm, eo, l1]
theorem has_control_only (l0 : L n!"self" = some (.obj (.ref c))) (l1 : L n!"ep" = some (.obj (.ref a.obj))) :
    Has C d y L r a c h status_control_only := by
  refine ⟨boolV false, fun s z => ?_⟩
  have hc := call_transition C noYield s d z
  obtain ⟨hm, eo, _, ec⟩ := z
  unfold status_control_only
  by_cases h1 : h.depth + 1 < h.sessionCap <;> ev [hm, eo, ec, l0, l1, hc, h1]
theorem has_remaining_rotations (l1 : L n!"ep" = some (.obj (.ref a.obj))) :
    Has C d y L r a c h status_remaining_rotations := by
  refine ⟨intV ((h.sessionCap : Int) - h.depth - 1), fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_remaining_rotations
  ev [hm, eo, l1, intOf_read]
  rfl
theorem has_remaining_checks (l1 : L n!"ep" = some (.obj (.ref a.obj))) (v : V) (l2 : L n!"checks" = some v) :
    Has C d y L r a c h status_remaining_checks := by
  refine ⟨if h.role = .bob then v else noneV, fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_remaining_checks
  by_cases h1 : h.role = .bob <;> ev [hm, eo, l1, l2, h1]
theorem has_next_batch_keys (l1 : L n!"can_issue" = some (boolV false)) : Has C d y L r a c h status_next_batch_keys := by
  refine ⟨nat 0, fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_next_batch_keys
  ev [hm, l1]
theorem has_can_offer_rotation (m : Bool) (l1 : L n!"can_rotate" = some (boolV m)) (i : Nat) (l2 : L n!"blocks" = some (nat i)) :
    Has C d y L r a c h status_can_offer_rotation := by
  refine ⟨boolV (m && decide (4 ≤ i)), fun s z => ?_⟩
  obtain ⟨hm, eo, _, _⟩ := z
  unfold status_can_offer_rotation
  cases m <;> ev [hm, l1, l2]
end

/-! ### The statements behind the block -/

theorem Here.more {r : Ref} {a : Adr} {c : Nat} {h : Handle} {s t : St} (z : Here r a c h s) (m : More s t)
    (l1 : a.obj < s.next) (l2 : a.pend < s.next) (l3 : c < s.next) : Here r a c h t :=
  ⟨m.mode.trans z.live, (m.cell l1).trans z.obj, by obtain ⟨k, e, i⟩ := z.pend; exact ⟨k, (m.cell l2).trans e, i⟩,
    (m.cell l3).trans z.core⟩

/-- What the translation takes from the store. -/
def outOf (h : Handle) (d : Device) : Option Spot :=
  if d.outstanding = 0 then none else some ⟨h.label, h.depth, d.outstanding⟩
def lackOf (h : Handle) (d : Device) : Bool :=
  decide (h.role = .alice) && (decide (((Host.Sql.names d.chunks).filter fun i => 8 ≤ i && i ≤ 7 + 4).length < min 4 d.starts) &&
    (h.pending.isEmpty && ((outOf h d).isNone && !h.closed)))

/-- The local variables after the block. -/
structure StatusL (h : Handle) (d : Device) (a : Adr) (c : Nat) (L : PyBC.Env Obj) : Prop where
  self : L n!"self" = some (.obj (.ref c))
  ep : L n!"ep" = some (.obj (.ref a.obj))
  blocks : ∃ i, L n!"blocks" = some (nat i)
  pending : L n!"pending" = some (optSpotV (outOf h d))
  phase : L n!"phase" = some (nat d.phase)
  application : ∃ i, L n!"application" = some (nat i)
  startsLeft : L n!"starts_left" = some (if h.role = .alice then intV (h.startCap - d.starts) else noneV)
  missing : L n!"missing" = some (boolV (lackOf h d))
  masks : ∃ i, L n!"masks" = some i
  checks : ∃ i, L n!"checks" = some i
  answers : L n!"answers" = some (intV (d.answerCap - d.answers))
  released : ∃ i, L n!"released" = some i

/-- The entries of the dictionary that the controller reads. -/
structure StatusV (h : Handle) (d : Device) (kvs : List (V × V)) : Prop where
  state : dictFind (strV n!"state") kvs = some (some (wordV (stateOf h d.phase (outOf h d))))
  outstanding : dictFind (strV n!"outstanding") kvs = some (some (optSpotV (outOf h d)))
  startsLeft : dictFind (strV n!"remaining_starts") kvs =
    some (some (if h.role = .alice then intV (h.startCap - d.starts) else noneV))
  prefixFailed : dictFind (strV n!"prefix_failed") kvs = some (some (boolV (lackOf h d)))
  answersLeft : dictFind (strV n!"remaining_answers") kvs =
    some (some (if h.role = .alice then intV (d.answerCap - d.answers) else noneV))

theorem status_tail_eval (C : Crypto) (d : Nat) (y : Yield) (L : PyBC.Env Obj) (s : St) {r : Ref} {a : Adr} {c : Nat}
    {h : Handle} {v : Device} (z : Here r a c h s) (o1 : a.obj < s.next) (o2 : a.pend < s.next) (o3 : c < s.next)
    (l : StatusL h v a c L) :
    ∃ L' t i kvs, evalSs (prims C (call C (d + 1)) .Core_status y) 0 status_sc status_tail none L s =
      some (.ok (.ret (.obj (.ref i))), L', t) ∧ More s t ∧ t.cell i = some (.dict kvs) ∧ s.next ≤ i ∧ i < t.next ∧
      StatusV h v kvs := by
  obtain ⟨l0, l1, ⟨n1, l2⟩, l3, l4, ⟨n2, l5⟩, l6, l7, ⟨n3, l8⟩, ⟨n4, l9⟩, l10, ⟨n5, l11⟩⟩ := l
  unfold status_tail
  have e1 := state_val C (call C (d + 1)) y L s z _ _ l1 l3 l4
  ev [e1]
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = wordV (stateOf h v.phase (outOf h v)) := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1, L1 = PyBC.Env.set L n!"state" (some (wordV (stateOf h v.phase (outOf h v)))) := ⟨_, rfl⟩
  have k1 : ∀ x, x ≠ n!"state" → L1 x = L x := fun x hx => by rw [hL1, env_set, ite_eq_right hx]
  have m0 : L1 n!"state" = some (wordV (stateOf h v.phase (outOf h v))) := by rw [hL1, env_set, ite_eq_left rfl]
  rw [← hL1]
  clear hL1
  have e2 := available_val C (call C (d + 1)) y L1 s z _ _ ((k1 _ (by decide)).trans l1) m0 ((k1 _ (by decide)).trans l7)
  ev [e2]
  generalize (decide (h.role = .alice) && (decide (stateOf h v.phase (outOf h v) = .open) && !lackOf h v)) = av
  obtain ⟨L2, hL2⟩ : ∃ L2, L2 = PyBC.Env.set L1 n!"available" (some (.lit (.bool av))) := ⟨_, rfl⟩
  have k2 : ∀ x, x ≠ n!"available" → L2 x = L1 x := fun x hx => by rw [hL2, env_set, ite_eq_right hx]
  have m1 : L2 n!"available" = some (boolV av) := by rw [hL2, env_set, ite_eq_left rfl]; rfl
  rw [← hL2]
  clear hL2
  have e3 := issue_val C y L2 s d z av ((k2 _ (by decide)).trans ((k1 _ (by decide)).trans l0))
    ((k2 _ (by decide)).trans ((k1 _ (by decide)).trans l1)) m1
  ev [e3]
  obtain ⟨L3, hL3⟩ : ∃ L3, L3 = PyBC.Env.set L2 n!"can_issue" (some (.lit (.bool false))) := ⟨_, rfl⟩
  have k3 : ∀ x, x ≠ n!"can_issue" → L3 x = L2 x := fun x hx => by rw [hL3, env_set, ite_eq_right hx]
  have m2 : L3 n!"can_issue" = some (boolV false) := by rw [hL3, env_set, ite_eq_left rfl]; rfl
  rw [← hL3]
  clear hL3
  have e4 := rotate_val C y L3 s d z av ((k3 _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _ (by decide)).trans l0)))
    ((k3 _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _ (by decide)).trans l1))) ((k3 _ (by decide)).trans m1)
  ev [e4]
  generalize (av && decide (h.depth + 1 < h.sessionCap)) = ro
  obtain ⟨L4, hL4⟩ : ∃ L4, L4 = PyBC.Env.set L3 n!"can_rotate" (some (.lit (.bool ro))) := ⟨_, rfl⟩
  have k4 : ∀ x, x ≠ n!"can_rotate" → L4 x = L3 x := fun x hx => by rw [hL4, env_set, ite_eq_right hx]
  have m3 : L4 n!"can_rotate" = some (boolV ro) := by rw [hL4, env_set, ite_eq_left rfl]; rfl
  rw [← hL4]
  clear hL4
  have e5 := held_val C (call C (d + 1)) y L4 s z
    ((k4 _ (by decide)).trans ((k3 _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _ (by decide)).trans l1))))
  ev [e5]
  obtain ⟨L5, hL5⟩ : ∃ L5, L5 = PyBC.Env.set L4 n!"held" (some (.lit (.int 3))) := ⟨_, rfl⟩
  have k5 : ∀ x, x ≠ n!"held" → L5 x = L4 x := fun x hx => by rw [hL5, env_set, ite_eq_right hx]
  rw [← hL5]
  clear hL5
  have k0 : ∀ x, x ≠ n!"held" → x ≠ n!"can_rotate" → x ≠ n!"can_issue" → x ≠ n!"available" → x ≠ n!"state" →
      L5 x = L x := fun x a b c d e => (k5 x a).trans ((k4 x b).trans ((k3 x c).trans ((k2 x d).trans (k1 x e))))
  have m0 : L5 n!"state" = _ := (k5 _ (by decide)).trans ((k4 _ (by decide)).trans ((k3 _ (by decide)).trans
    ((k2 _ (by decide)).trans m0)))
  have m1 : L5 n!"available" = _ := (k5 _ (by decide)).trans ((k4 _ (by decide)).trans ((k3 _ (by decide)).trans m1))
  have m2 : L5 n!"can_issue" = _ := (k5 _ (by decide)).trans ((k4 _ (by decide)).trans m2)
  have m3 : L5 n!"can_rotate" = _ := (k5 _ (by decide)).trans m3
  replace l0 := (k0 n!"self" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l0
  replace l1 := (k0 n!"ep" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l1
  replace l2 := (k0 n!"blocks" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l2
  replace l3 := (k0 n!"pending" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l3
  replace l5 := (k0 n!"application" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l5
  replace l6 := (k0 n!"starts_left" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l6
  replace l7 := (k0 n!"missing" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l7
  replace l8 := (k0 n!"masks" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l8
  replace l9 := (k0 n!"checks" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l9
  replace l10 := (k0 n!"answers" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l10
  replace l11 := (k0 n!"released" (by decide) (by decide) (by decide) (by decide) (by decide)).trans l11
  clear k0 k1 k2 k3 k4 k5 e1 e2 e3 e4 e5 hw0 w0 l4
  have up : ∀ {t}, More s t → Here r a c h t := fun m => z.more m o1 o2 o3
  have hm := z.live
  obtain ⟨v_profile, h_profile⟩ := has_profile C y L5 (r := r) (h := h) (a := a) (c := c) d l1
  obtain ⟨v_role, h_role⟩ := has_role C y L5 (r := r) (h := h) (a := a) (c := c) d l1
  obtain ⟨v_session, h_session⟩ := has_session C y L5 (r := r) (h := h) (a := a) (c := c) d l1
  obtain ⟨v_generation, h_generation⟩ := has_generation C y L5 (r := r) (h := h) (a := a) (c := c) d l1
  obtain ⟨v_rotation_first, h_rotation_first⟩ := has_rotation_first C y L5 (r := r) (h := h) (a := a) (c := c) d l1
  obtain ⟨v_session_cap, h_session_cap⟩ := has_session_cap C y L5 (r := r) (h := h) (a := a) (c := c) d l1
  obtain ⟨v_control_only, h_control_only⟩ := has_control_only C y L5 (r := r) (h := h) (a := a) (c := c) d l0 l1
  obtain ⟨v_stream, h_stream⟩ := has_stream C y L5 (r := r) (h := h) (a := a) (c := c) d l1
  obtain ⟨v_local_keys, h_local_keys⟩ := has_local_keys C y L5 (r := r) (h := h) (a := a) (c := c) d l1 _ m1 _ l5
  obtain ⟨v_remaining_rotations, h_remaining_rotations⟩ := has_remaining_rotations C y L5 (r := r) (h := h) (a := a) (c := c) d l1
  obtain ⟨v_remaining_checks, h_remaining_checks⟩ := has_remaining_checks C y L5 (r := r) (h := h) (a := a) (c := c) d l1 _ l9
  obtain ⟨v_next_batch_keys, h_next_batch_keys⟩ := has_next_batch_keys C y L5 (r := r) (h := h) (a := a) (c := c) d m2
  obtain ⟨v_can_offer_rotation, h_can_offer_rotation⟩ := has_can_offer_rotation C y L5 (r := r) (h := h) (a := a) (c := c) d _ m3 _ l2
  have h_remaining_answers := fun t (z : Here r a c h t) => answers_val C (call C (d + 1)) y L5 t z l1 _ l10
  obtain ⟨es, hes⟩ : ∃ es : List Entry, es = [(n!"profile", status_profile, v_profile),
    (n!"role", status_role, v_role),
    (n!"state", .name n!"state", wordV (stateOf h v.phase (outOf h v))),
    (n!"session", status_session, v_session),
    (n!"generation", status_generation, v_generation),
    (n!"rotation_first", status_rotation_first, v_rotation_first),
    (n!"session_cap", status_session_cap, v_session_cap),
    (n!"control_only", status_control_only, v_control_only),
    (n!"stream", status_stream, v_stream),
    (n!"outstanding", .name n!"pending", optSpotV (outOf h v)),
    (n!"application_blocks", .name n!"application", nat n2),
    (n!"local_keys", status_local_keys, v_local_keys),
    (n!"remaining_rotations", status_remaining_rotations, v_remaining_rotations),
    (n!"remaining_starts", .name n!"starts_left", if h.role = .alice then intV (h.startCap - v.starts) else noneV),
    (n!"prefix_failed", .name n!"missing", boolV (lackOf h v)),
    (n!"whole_blocks", .name n!"blocks", nat n1),
    (n!"mask_count", .name n!"masks", n3),
    (n!"released_keys", .name n!"released", n5),
    (n!"remaining_checks", status_remaining_checks, v_remaining_checks),
    (n!"remaining_answers", status_remaining_answers, if h.role = .alice then intV (v.answerCap - v.answers) else noneV),
    (n!"next_batch_keys", status_next_batch_keys, v_next_batch_keys),
    (n!"can_offer_rotation", status_can_offer_rotation, v_can_offer_rotation)] := ⟨_, rfl⟩
  have names : namesOf es = [n!"profile", n!"role", n!"state", n!"session", n!"generation", n!"rotation_first", n!"session_cap", n!"control_only", n!"stream", n!"outstanding", n!"application_blocks", n!"local_keys", n!"remaining_rotations", n!"remaining_starts", n!"prefix_failed", n!"whole_blocks", n!"mask_count", n!"released_keys", n!"remaining_checks", n!"remaining_answers", n!"next_batch_keys", n!"can_offer_rotation"] := by rw [hes]; rfl
  have len : es.length = 22 := by rw [hes]; rfl
  have name : ∀ (x : Name) (u : V), L5 x = some u → status_sc.kind x = .fast → ∀ t, More s t →
      (evalE (prims C (call C (d + 1)) .Core_status y) 0 status_sc (.name x)).val L5 none t = some (.ok u, t) :=
    fun x u hx hk t _ => by rw [val_name, load_fast _ _ _ _ _ _ hk, hx]; rfl
  have valued : Valued C (call C (d + 1)) .Core_status y 0 status_sc L5 s es := by
    rw [hes]
    unfold Valued
    refine List.forall_mem_cons.mpr ⟨fun t m => h_profile t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_role t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨name _ _ m0 rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_session t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_generation t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_rotation_first t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_session_cap t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_control_only t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_stream t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨name _ _ l3 rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨name _ _ l5 rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_local_keys t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_remaining_rotations t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨name _ _ l6 rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨name _ _ l7 rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨name _ _ l2 rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨name _ _ l8 rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨name _ _ l11 rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_remaining_checks t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_remaining_answers t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_next_batch_keys t (up m), ?_⟩
    refine List.forall_mem_cons.mpr ⟨fun t m => h_can_offer_rotation t (up m), ?_⟩
    exact fun _ h => absurd h List.not_mem_nil
  obtain ⟨t, ht, mo, hcell, hlt⟩ := eval_dict es hm (by omega) (by omega) (by rw [names]; decide) valued
  rw [hes] at ht
  simp only [entries] at ht
  ev [ht]
  refine ⟨_, t, s.next, _, rfl, mo, hcell, Nat.le_refl _, hlt, ?_⟩
  rw [hes]
  constructor <;> simp only [bc, pairsOf]

end BCRun
