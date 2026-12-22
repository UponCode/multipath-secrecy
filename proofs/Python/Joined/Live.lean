import Python.Joined.TraceAll
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open Py Py.Program
namespace Py.Joined
variable [Stop]
variable (C : Crypto) (n : Nat)

open Execution
variable (v root registry : Val) (p : Peer)

/-- The joined history driven by a participant `p` (`Peer`): at each step `p` chooses the next
command and its environment from the values shown so far by this interpreter, the step gets the
next bundle of words `w` as its coins, and the run ends when `p` answers `none` or the words run
out. Each decision uses only results already returned by this interpreter. -/
def live : List (List Bytes) → Process → List (Option Shown) →
    Option (Process × List (Option Shown))
  | [], m, _ => some (m,[])
  | w::ws, m, seen =>
    match p.act seen with
    | none => some (m,[])
    | some (c,e) => do
      let (z,x) ← advance C n v root registry m {e with coins := w} c
      let (last,out) ← live ws z (seen ++ [x])
      pure (last,x::out)

variable (b : Boot)
/-- The interactive joined history is `trace` of the translated controller over the commands that
`p` chooses against the translated controller (`Peer.script`), from the process after any list
`pre` of translated commands of any boot record and any values `seen` shown before. -/
theorem live_eq (ws : List (List Bytes)) (pre : List Call) (seen : List (Option Shown)) :
    live C n v root registry p ws (b.process.history C pre).1 seen =
      some (trace C (b.process.history C pre).1
        (p.script C ws (b.process.history C pre).1 seen)) := by
  induction ws generalizing pre seen with
  | nil => rfl
  | cons w ws ih =>
    rw [live,Peer.script]
    cases p.act seen with
    | none => rfl
    | some pair =>
      obtain ⟨c,e⟩ := pair
      let f := {e with coins := w}
      specialize ih (pre ++ [(c,f)]) (seen ++ [((b.process.history C pre).1.next C c f).2])
      rw [history_snoc] at ih
      simp [advance_eq,trace,ih,f] at *

/-- The process after `provision_pair` run as Python (`pyProvisioned`, calls at most `n+7` deep)
with the parameters and environment of the boot record. -/
def booted :=
  pyProvisioned C (n+7) root registry b.client b.purpose b.label b.limit b.starts b.sessions b.env

/-- Python provisioning ends in the process of the translated provisioning, for a registry other
than `None` and `1 ≤ label + sessions` (`pyProvisioned_eq`). -/
theorem boot_eq (hr : registry ≠ .none) (hp : 1 ≤ b.label + b.sessions) :
    booted C n root registry b = b.process :=
  pyProvisioned_eq C n root registry hr _ _ _ _ _ _ hp _

/-- **Every joined history is a history of the specification.** Assume a registry other than
`None` and `1 ≤ label + sessions`. For any boot record (provisioning parameters and environment)
and any list of commands of all eleven kinds with their environments, `provision_pair` run as
Python and then the joined history give a process `z` and shown values `ys`; the shown values
are those of one history of the specification from an initial state of these parameters, and
`z` represents the state that history reaches. `python_every_history` without
`Command.Covered`. -/
theorem all_histories (hr : registry ≠ .none) (hp : 1 ≤ b.label + b.sessions) (cs : List Call) :
    ∃ z ys st0 st, history C n v root registry (booted C n root registry b) cs = some (z,ys) ∧
      Initial b.label b.limit b.starts b.sessions st0 ∧ History C st0 (ys.filterMap id) st ∧
      Represents z st := by
  rw [boot_eq C n root registry b hr hp]
  obtain ⟨s,t,hi,hh,hz⟩ := every_history C b.client b.purpose b.label b.limit b.starts b.sessions b.env cs
  change History C s (b.process.history C cs).2 t at hh
  change Represents (b.process.history C cs).1 t at hz
  rw [trace_history] at hh hz
  exact ⟨_,_,s,t,history_eq C n v root registry b cs [],hi,hh,hz⟩

/-- The online run for the profile `profile6`: provisioning run as Python, then the joined
history driven by `p` on the words `ws`. -/
def online (ws : List (List Bytes)) :=
  live _root_.profile6 n v root registry p ws (booted _root_.profile6 n root registry b) []

/-- Under the conditions of `boot_eq`, the online run is `actual b p ws`, the run of the
translated controller under `p`. -/
theorem online_eq (hr : registry ≠ .none) (hp : 1 ≤ b.label + b.sessions)
    (ws : List (List Bytes)) :
    online n v root registry p b ws = some (actual b p ws) := by
  rw [online,boot_eq _ n root registry b hr hp]
  exact live_eq _ n v root registry p b ws [] []

/-- **The joined history in the experiment.** Assume a registry other than `None` and
`1 ≤ label + sessions`. For the profile `profile6`, any participant `p`, boot record and words,
the online run gives a process `z` and shown values `xs`, the probabilistic experiment
`Execution.experiment b p ws` gives a state `t` and the same `xs`, `z` represents `t`, `t` has
`SafeSize`, and the identifiers of the issued batches are distinct. -/
theorem experiment_eq (hr : registry ≠ .none) (hp : 1 ≤ b.label + b.sessions)
    (ws : List (List Bytes)) :
    ∃ z t xs, online n v root registry p b ws = some (z,xs) ∧
      experiment b p ws = some (t,xs) ∧ Represents z t ∧ SafeSize t ∧
      ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup := by
  obtain ⟨t,ht,hz,hs,hu⟩ := full_trace b p ws
  exact ⟨_,t,_,online_eq n v root registry p b hr hp ws,ht,hz,hs,hu⟩
end Py.Joined
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
