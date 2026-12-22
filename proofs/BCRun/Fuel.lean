import BCRun.Few
import BCRun.End

set_option autoImplicit false

/-!
The executable machine `callF`, with its limit on the instructions of a frame, and the machine `call` of the theorems.

- `agree`: whatever the limits, a history that `callF` ends without `wrong` is the history of `call`.
- `callF_finishes`, `finishes_of`: a call, and a history from provisioning, that ends without `wrong` under `call` is
  reproduced by `callF` with every limit from some number on.
- `agree_ends`: in a history as in `agree`, provisioning and every command also end in the same way (`End`).

For the second one: `callF` is right about each single call from some limit on, and a run asks only finitely many calls (`BCRun.Few`).
`Known K` is `call`, except that it reports `diverges` for the calls which `callF` still gets wrong with some limit from `K` on. It
answers the finitely many calls of the run like `call` for a large `K`, so it leads to the same end. It is related to `callF` with
the limit `K` by `Alike`, so `callF` leads to the same end or this end is `wrong`.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Shown Command)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)

theorem wrong_none {s : St} (h : s.wrong = none) : ¬ Bad s := by
  rintro ⟨w, e⟩
  unfold St.wrong at h; rw [e] at h; exact nomatch h
theorem not_bad {s : St} (h : ¬ Bad s) : s.wrong = none := by
  unfold St.wrong
  split
  · rename_i w e; exact absurd ⟨w, e⟩ h
  · rfl

/-! ### Two runs of calls in a history -/
section
variable {C : Crypto} {run1 run2 : Runner} (g : Alike run1 run2) (root registry : V)

theorem ended_bad {s : St} (h : Bad s) : Bad (ended s).st := by
  obtain ⟨w, h⟩ := h
  exact ⟨w, by unfold ended fresh; rw [h]⟩
theorem finished_bad (v : V) (c : Command) (o : Res St) (h : Bad o.2) : Bad (finished v c o).1.st := by
  obtain ⟨r, s⟩ := o
  obtain ⟨w, e⟩ := h
  unfold finished
  dsimp only at e ⊢
  rw [e]
  exact ended_bad ⟨w, e⟩

/-- Equal processes, or the first one has left the meaning. -/
def Same2 (x y : Proc × Option Shown) : Prop := x = y ∨ Bad x.1.st

include g in
theorem Alike.step (m : Proc) (e : HEnv) (c : Command) : Same2 (step C run1 root registry m e c) (step C run2 root registry m e c) := by
  unfold BCRun.step
  split
  · rename_i live
    split
    · exact .inl rfl
    · rename_i p
      rcases g.callV (C := C) (clsV .Controller) [root, looseV siteV p] [(n!"registry", registry)] ((fresh m.st.world .live).setEnv e) rfl
        with k | k
      · rw [k]; exact .inl rfl
      · right
        generalize BCRun.callV C run1 _ _ _ _ = o at k ⊢
        obtain ⟨r, s⟩ := o
        obtain ⟨w, k⟩ := k
        dsimp only at k
        cases r
        · exact ended_bad ⟨w, k⟩
        · dsimp only; rw [k]; exact ended_bad ⟨w, k⟩
    · split
      · rename_i v f args kw _ _
        rcases g.callFn f (v :: args) kw {(m.st.setEnv e) with saves := [], out := []} live with k | k
        · rw [k]; exact .inl rfl
        · exact .inr (finished_bad _ _ _ k)
      · exact .inl rfl
  · exact .inl rfl

theorem step_stopped (run : Runner) {m : Proc} (h : Bad m.st) (e : HEnv) (c : Command) : BCRun.step C run root registry m e c = (m, none) := by
  unfold BCRun.step
  split
  · rename_i live; exact absurd live h.stopped
  · rfl
theorem history_stopped (run : Runner) {m : Proc} (h : Bad m.st) (cs : List Call) : (history C run root registry m cs).1 = m := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold history
    rw [step_stopped root registry run h]
    exact ih

include g in
theorem Alike.history (m : Proc) (cs : List Call) :
    history C run1 root registry m cs = history C run2 root registry m cs ∨ Bad (history C run1 root registry m cs).1.st := by
  induction cs generalizing m with
  | nil => exact .inl rfl
  | cons c cs ih =>
    unfold BCRun.history
    rcases g.step (C := C) root registry m c.2 c.1 with k | k
    · rw [k]
      generalize BCRun.step C run2 root registry m c.2 c.1 = o
      obtain ⟨m', x⟩ := o
      dsimp only
      rcases ih m' with e | b
      · rw [e]; exact .inl rfl
      · exact .inr b
    · right
      generalize BCRun.step C run1 root registry m c.2 c.1 = o at k ⊢
      obtain ⟨m', x⟩ := o
      show Bad (BCRun.history C run1 root registry m' cs).1.st
      rw [history_stopped root registry run1 k]; exact k

include g in
theorem Alike.boot (b : Boot) : boot C run1 root registry b = boot C run2 root registry b ∨ Bad (boot C run1 root registry b).st := by
  unfold BCRun.boot provisioned
  rcases g.callV (C := C) (.obj (.fn .provisionPair)) [root, namedV b.client, namedV b.purpose, labelV b.label]
    [(n!"limit", nat b.limit), (n!"starts", nat b.starts), (n!"sessions", nat b.sessions), (n!"registry", registry)]
    ((fresh noFiles .live).setEnv b.env) rfl with k | k
  · rw [k]; exact .inl rfl
  · exact .inr (ended_bad k)

include g in
/-- A history from provisioning. -/
theorem Alike.outcome (b : Boot) (cs : List Call) :
    BCRun.history C run1 root registry (BCRun.boot C run1 root registry b) cs = BCRun.history C run2 root registry (BCRun.boot C run2 root registry b) cs ∨
    Bad (BCRun.history C run1 root registry (BCRun.boot C run1 root registry b) cs).1.st := by
  rcases g.boot (C := C) root registry b with k | k
  · rw [k]; exact g.history root registry _ cs
  · right; rw [history_stopped root registry run1 k]; exact k
end

/-- **A finished history of the executable machine, whatever its limits, is the history of `call`.** -/
theorem agree (C : Crypto) (fuel d : Nat) (root registry : V) (b : Boot) (cs : List Call)
    (h : (history C (callF C fuel d) root registry (boot C (callF C fuel d) root registry b) cs).1.wrong = none) :
    history C (callF C fuel d) root registry (boot C (callF C fuel d) root registry b) cs =
      history C (call C d) root registry (boot C (call C d) root registry b) cs :=
  ((callF_alike C fuel d).outcome root registry b cs).resolve_right (wrong_none h)

/-! ### A history asks finitely many calls -/
section
variable (C : Crypto) (R : Runner) (root registry : V)

theorem step_asks (m : Proc) (e : HEnv) (c : Command) :
    ∃ L, ∀ r, On L r R → step C r root registry m e c = step C R root registry m e c := by
  unfold BCRun.step
  split
  · split
    · exact ⟨[], fun _ _ => rfl⟩
    · rename_i p
      obtain ⟨L, k⟩ := callV_few C R (clsV .Controller) [root, looseV siteV p] [(n!"registry", registry)] ((fresh m.st.world .live).setEnv e)
      exact ⟨L, fun r a => by rw [k r a]⟩
    · split
      · rename_i v f args kw _ _
        obtain ⟨L, k⟩ := callFn_few R f (v :: args) kw {(m.st.setEnv e) with saves := [], out := []}
        exact ⟨L, fun r a => by rw [k r a]⟩
      · exact ⟨[], fun _ _ => rfl⟩
  · exact ⟨[], fun _ _ => rfl⟩

theorem history_asks (m : Proc) (cs : List Call) :
    ∃ L, ∀ r, On L r R → history C r root registry m cs = history C R root registry m cs := by
  induction cs generalizing m with
  | nil => exact ⟨[], fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨L, k⟩ := step_asks C R root registry m c.2 c.1
    obtain ⟨M, k'⟩ := ih (step C R root registry m c.2 c.1).1
    refine ⟨L ++ M, fun r a => ?_⟩
    unfold history
    rw [k r a.left]
    dsimp only
    rw [k' r a.right]

theorem outcome_asks (b : Boot) (cs : List Call) : ∃ L, ∀ r, On L r R →
    history C r root registry (boot C r root registry b) cs = history C R root registry (boot C R root registry b) cs := by
  obtain ⟨L, k⟩ := callV_few C R (.obj (.fn .provisionPair)) [root, namedV b.client, namedV b.purpose, labelV b.label]
    [(n!"limit", nat b.limit), (n!"starts", nat b.starts), (n!"sessions", nat b.sessions), (n!"registry", registry)]
    ((fresh noFiles .live).setEnv b.env)
  obtain ⟨M, k'⟩ := history_asks C R root registry (boot C R root registry b) cs
  refine ⟨L ++ M, fun r a => ?_⟩
  have e : boot C r root registry b = boot C R root registry b := by unfold boot provisioned; rw [k r a.left]
  rw [e]; exact k' r a.right
end

/-! ### Large limits -/

/-- For each single call that ends well under `R`, the runs `r K` give the same from some `K` on. -/
def Tends (r : Nat → Runner) (R : Runner) : Prop := ∀ f i y args cells s, s.mode = .live → ¬ Bad (R f i y args cells s).2 →
  ∃ least, ∀ K, least ≤ K → r K f i y args cells s = R f i y args cells s

open Classical in
/-- `R`, but `diverges` for the calls that some `r K'` with `K ≤ K'` still gets wrong. -/
noncomputable def Known (r : Nat → Runner) (R : Runner) (K : Nat) : Runner := fun f i y args cells s =>
  if s.mode = .live ∧ ¬ Bad (R f i y args cells s).2 ∧ ¬ ∀ K', K ≤ K' → r K' f i y args cells s = R f i y args cells s then lostRun .diverges s
  else R f i y args cells s

theorem Known.alike (r : Nat → Runner) (R : Runner) (K : Nat) : Alike (Known r R K) (r K) := by
  intro f i y args cells s h
  unfold Known
  split
  · exact .inr (lostRun_bad _ _ h)
  · rename_i n
    by_cases b : Bad (R f i y args cells s).2
    · exact .inr b
    · by_cases a : ∀ K', K ≤ K' → r K' f i y args cells s = R f i y args cells s
      · exact .inl (a K (Nat.le_refl _)).symm
      · exact absurd ⟨h, b, a⟩ n

/-- For a finite list of calls it is `R` from some `K` on. -/
theorem Known.on {r : Nat → Runner} {R : Runner} (h : Tends r R) (L : List Ask) : ∃ least, ∀ K, least ≤ K → On L (Known r R K) R := by
  induction L with
  | nil => exact ⟨0, fun _ _ _ m => nomatch m⟩
  | cons q L ih =>
    obtain ⟨n, ih⟩ := ih
    have one : ∃ m, ∀ K, m ≤ K → q.of (Known r R K) = q.of R := by
      by_cases c : q.s.mode = .live ∧ ¬ Bad (q.of R).2
      · obtain ⟨m, k⟩ := h q.f q.i q.y q.args q.cells q.s c.1 c.2
        refine ⟨m, fun K l => ?_⟩
        unfold Ask.of Known
        exact ite_eq_right fun x => x.2.2 fun K' l' => k K' (Nat.le_trans l l')
      · refine ⟨0, fun K _ => ?_⟩
        unfold Ask.of Known
        exact ite_eq_right fun x => c ⟨x.1, x.2.1⟩
    obtain ⟨m, k⟩ := one
    refine ⟨max m n, fun K l q' hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact k K (by omega)
    · exact ih K (by omega) q' hq

/-- What asks finitely many calls, and is equal or bad for runs that are, comes to the same end for a large `K`. -/
theorem Tends.reaches {r : Nat → Runner} {R : Runner} (h : Tends r R) {X : Type} (F : Runner → X) (B : X → Prop)
    (few : ∃ L, ∀ r', On L r' R → F r' = F R) (al : ∀ run1 run2, Alike run1 run2 → F run1 = F run2 ∨ B (F run1)) (nb : ¬ B (F R)) :
    ∃ least, ∀ K, least ≤ K → F (r K) = F R := by
  obtain ⟨L, few⟩ := few
  obtain ⟨n, on⟩ := Known.on h L
  refine ⟨n, fun K l => ?_⟩
  have e := few _ (on K l)
  rcases al _ _ (Known.alike r R K) with k | k
  · rw [← k, e]
  · rw [e] at k; exact absurd k nb

/-- The machine under two runs that are equal or bad. -/
theorem Alike.steps {run1 run2 : Runner} (g : Alike run1 run2) (C : Crypto) (f : Fn) (y : Yield) (c : Code) (n : Nat)
    (z : Cfg Nat Obj St) : PyBC.steps (c.step (prims C run1 f y)) n z = PyBC.steps (c.step (prims C run2 f y)) n z ∨
      (PyBC.steps (c.step (prims C run1 f y)) n z).All Bad := by
  have near := g.near (C := C) f y
  have : ∀ (n : Nat) (r r2 : Cfg Nat Obj St), r = r2 ∨ r.All Bad →
      PyBC.steps (c.step (prims C run1 f y)) n r = PyBC.steps (c.step (prims C run2 f y)) n r2 ∨
      (PyBC.steps (c.step (prims C run1 f y)) n r).All Bad := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ihn => exact fun r r2 h => ihn _ _ (near.step c h)
  exact this n z z (.inl rfl)

/-- **A call that ends well under `call` is reproduced by `callF` with every limit from some number on.** -/
theorem callF_finishes (C : Crypto) (d : Nat) : Tends (fun fuel => callF C fuel d) (call C d) := by
  induction d with
  | zero => exact fun f i y args cells s _ _ => ⟨0, fun _ _ => rfl⟩
  | succ d ih =>
    intro f i y args cells s live nb
    rcases hc : codeOf f i with _ | c
    · exact ⟨0, fun K _ => by dsimp only; unfold callF call; rw [hc]⟩
    by_cases ex : ∃ r : Outcome Obj × St, ∃ n, c.run (prims C (call C d) f y) args cells s n = .done r.1 r.2
    · obtain ⟨⟨o, t⟩, n, hn⟩ := ex
      dsimp only at hn
      have e := call_done C d f i y args cells s c hc hn
      rw [e, give_state] at nb
      unfold Code.run at hn
      obtain ⟨m, k⟩ := ih.reaches (fun run => PyBC.steps (c.step (prims C run f y)) n (c.start args cells s)) (·.All Bad)
        (steps_few C (call C d) f y c n _) (fun _ _ g => g.steps C f y c n _) (by rw [hn]; exact nb)
      refine ⟨max m n, fun K l => ?_⟩
      have k := k K (by omega)
      rw [hn] at k
      dsimp only
      rw [e]
      unfold callF
      rw [hc]
      dsimp only
      rw [runTo_steps, show K = n + (K - n) by omega, steps_add, show n + (K - n) = K by omega, k, steps_final (code_absorb _ c) rfl]
    · have e : call C (d + 1) f i y args cells s = lostRun .diverges s := by simp only [call, hc, ex, dite_false]
      rw [e] at nb
      exact absurd (lostRun_bad _ _ live) nb

/-- **A history that ends well under `call` is reproduced by the executable machine with every limit from some number on.** -/
theorem finishes_of (C : Crypto) (d : Nat) (root registry : V) (b : Boot) (cs : List Call)
    (h : (history C (call C d) root registry (boot C (call C d) root registry b) cs).1.wrong = none) :
    ∃ least, ∀ fuel, least ≤ fuel →
      history C (callF C fuel d) root registry (boot C (callF C fuel d) root registry b) cs =
        history C (call C d) root registry (boot C (call C d) root registry b) cs :=
  (callF_finishes C d).reaches (fun run => history C run root registry (boot C run root registry b) cs) (fun z => Bad z.1.st)
    (outcome_asks C (call C d) root registry b cs) (fun _ _ g => g.outcome root registry b cs) (wrong_none h)

/-! ### The same for the ends -/
section
variable {C : Crypto} {run1 run2 : Runner} (g : Alike run1 run2) (root registry : V)

include g in
/-- A command ends alike in both runs, or the first one has left the meaning. -/
theorem Alike.stepEnd (m : Proc) (e : HEnv) (c : Command) :
    stepEnd C run1 root registry m e c = stepEnd C run2 root registry m e c ∨ Bad (BCRun.step C run1 root registry m e c).1.st := by
  have one : ∀ (v : V) (c : Command) (f : Fn) (args : List V) (kw : List (Name × V)) (s : St), s.mode = .live →
      callEnd (shownOf c) (BCRun.callFn run1 f args kw s) = callEnd (shownOf c) (BCRun.callFn run2 f args kw s) ∨
        Bad (finished v c (BCRun.callFn run1 f args kw s)).1.st := fun v c f args kw s live => by
    rcases g.callFn f args kw s live with k | k
    · rw [k]; exact .inl rfl
    · exact .inr (finished_bad _ _ _ k)
  unfold BCRun.stepEnd BCRun.step
  cases hm : m.st.mode <;> try exact .inl rfl
  cases c <;> try exact .inl rfl
  case construct p =>
    dsimp only
    rcases g.callV (C := C) (clsV .Controller) [root, looseV siteV p] [(n!"registry", registry)] ((fresh m.st.world .live).setEnv e) rfl
      with k | k
    · rw [k]; exact .inl rfl
    · right
      generalize BCRun.callV C run1 _ _ _ _ = o at k ⊢
      obtain ⟨r, s⟩ := o
      obtain ⟨w, k⟩ := k
      dsimp only at k
      cases r
      · exact ended_bad ⟨w, k⟩
      · dsimp only; rw [k]; exact ended_bad ⟨w, k⟩
  all_goals
    cases hv : m.ctl with
    | none => exact .inl rfl
    | some v => exact one v _ _ _ _ _ hm

include g in
theorem Alike.commandEnds (m : Proc) (cs : List Call) :
    commandEnds C run1 root registry m cs = commandEnds C run2 root registry m cs ∨ Bad (BCRun.history C run1 root registry m cs).1.st := by
  induction cs generalizing m with
  | nil => exact .inl rfl
  | cons c cs ih =>
    unfold BCRun.history BCRun.commandEnds
    have stop : Bad (BCRun.step C run1 root registry m c.2 c.1).1.st →
        Bad (BCRun.history C run1 root registry (BCRun.step C run1 root registry m c.2 c.1).1 cs).1.st := fun b => by
      rw [history_stopped root registry run1 b]; exact b
    rcases g.stepEnd (C := C) root registry m c.2 c.1 with e | b
    · rcases g.step (C := C) root registry m c.2 c.1 with k | k
      · rcases ih (BCRun.step C run1 root registry m c.2 c.1).1 with i | b
        · left; rw [e, i, k]
        · exact .inr b
      · exact .inr (stop k)
    · exact .inr (stop b)

include g in
theorem Alike.bootEnd (b : Boot) : bootEnd C run1 root registry b = bootEnd C run2 root registry b ∨ Bad (BCRun.boot C run1 root registry b).st := by
  unfold BCRun.bootEnd provisionEnd BCRun.boot provisioned
  rcases g.callV (C := C) (.obj (.fn .provisionPair)) [root, namedV b.client, namedV b.purpose, labelV b.label]
    [(n!"limit", nat b.limit), (n!"starts", nat b.starts), (n!"sessions", nat b.sessions), (n!"registry", registry)]
    ((fresh noFiles .live).setEnv b.env) rfl with k | k
  · rw [k]; exact .inl rfl
  · exact .inr (ended_bad k)
end

/-- **`agree` for the ends**: provisioning and every command of a finished history of the executable machine end as under `call`. -/
theorem agree_ends (C : Crypto) (fuel d : Nat) (root registry : V) (b : Boot) (cs : List Call)
    (h : (history C (callF C fuel d) root registry (boot C (callF C fuel d) root registry b) cs).1.wrong = none) :
    bootEnd C (callF C fuel d) root registry b = bootEnd C (call C d) root registry b ∧
      commandEnds C (callF C fuel d) root registry (boot C (callF C fuel d) root registry b) cs =
        commandEnds C (call C d) root registry (boot C (call C d) root registry b) cs := by
  have g := callF_alike C fuel d
  have stop : ¬ Bad (boot C (callF C fuel d) root registry b).st := fun k => wrong_none h (by
    rw [history_stopped root registry _ k]; exact k)
  refine ⟨(g.bootEnd root registry b).resolve_right stop, ?_⟩
  have e := (g.boot (C := C) root registry b).resolve_right stop
  rw [← e]
  exact (g.commandEnds root registry _ cs).resolve_right (wrong_none h)
end BCRun
