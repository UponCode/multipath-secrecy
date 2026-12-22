import BCRun.Mark
import BCRun.Reads

set_option autoImplicit false

/-! `Endpoint._paths`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def paths_sc : Scope := ⟨[n!"self", n!"new_store", n!"new_anchor", n!"path"], [], [], Endpoint_paths_around.imports⟩

/-- There is no file at the place `p`, under its own names or under the staging names. -/
structure FreePlace (w : World) (p : Ref) : Prop where
  store : w.store p = none
  staged : w.staged p = none
  anchor : w.anchor p = none
  stagedAnchor : w.stagedAnchor p = none

/-- The pair of paths of a store and its anchor. -/
@[bc] def pathPair (p : Ref) : V := .tup [.obj (.path (.store p false)), .obj (.path (.anchor p false))]

set_option hygiene false in
/-- One of the four files is looked for. If it is there, Python raises. -/
local macro "looked" e1:ident t:term:max part:ident : tactic => `(tactic| (
  op $e1
  rcases hs : $t with _ | z
  rotate_left
  · go
    have nq : ¬q := fun y => by have := $part (free y); rw [hs] at this; exact nomatch this
    raises (.bind_raised (.refused nq)), (by posts f)
  refine Done.step (.done rfl) ?_
  go
  clear hs))

/-- `self._paths(new_store, new_anchor)` for the two paths of the place `p`. Python raises if a file is there or if the
place is the endpoint's own; the translation counts this as a refusal by the surroundings, so an undisturbed run needs
`free` and `other`. `fresh`: the intent is not written already, otherwise the row is overwritten with itself. -/
theorem raw_paths (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (hm : q → (w.handle r).mark + 1 < 9223372036854775808) (p : Ref)
    (free : q → FreePlace s.world p) (other : q → p ≠ r)
    (fresh : q → ∀ x, s.world.store r = some x → x.intent ≠ some p) :
    Ends q s.txns (Host.Endpoint.paths r p) w (supply s.env)
      (fun x v s' w' => v = pathPair x ∧ x = p ∧ p ≠ r ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 3) .Endpoint_paths none y [.obj (.ref a.obj), .obj (.path (.store p false)),
        .obj (.path (.anchor p false))] [] s) := by
  refine of_tree Endpoint_paths_same C (d+2) .Endpoint_paths none rfl y _ _ s paths_sc
    [n!"self", n!"new_store", n!"new_anchor"] false 3 rfl rfl (by rfl) rfl rfl rfl ?_
  parts e
  ev [Endpoint_paths_src, Src.eval, Endpoint_paths_body, h, e.obj]
  simp only [Host.Endpoint.paths, tr]
  by_cases hp : p = r
  · subst hp
    go
    have nq : ¬q := fun y => other y rfl
    raises (.bind_raised (.refused nq)), (.refl f e)
  go
  looked e1 (s.world.store p) FreePlace.store
  looked e2 (s.world.staged p) FreePlace.staged
  looked e3 (s.world.anchor p) FreePlace.anchor
  looked e4 (s.world.stagedAnchor p) FreePlace.stagedAnchor
  here s2 hs
  have k2 : Rest q (supply s.env) 0 r a n s w s2 w := by
    subst hs; exact ⟨h, by assumption, by left, by posts f⟩
  have same : s2.world = s.world := by subst hs; rfl
  clear hs
  proceed k2
  rw [← u2]
  piece step_with (K := fun _ fl L _ _ => fl = .go ∧ L n!"new_store" = some (.obj (.path (.store p false))) ∧
    L n!"new_anchor" = some (.obj (.path (.anchor p false)))) m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht) hm (by go) ?_
  · intro x s3 z st
    obtain ⟨h3, q3, f3, e3, hx⟩ := st.body f2 z
    clear st
    have new : q → x.intent ≠ some p := fun y => fresh y x (by rw [← same, ← f2.store, z.store])
    parts e3
    have fs := f3.store
    go
    op e5
    go
    op e6
    tr1 [fs, hx]
    go
    exact Ends.ret (by left) h3 (by assumption) (.pure _)
      ⟨⟨by posts f3.putStore, fun y hs => absurd hs (by go; exact some_ne (·.intent) fun h => new y h.symm)⟩,
        rfl, by simp [PyBC.Env.set], by simp [PyBC.Env.set]⟩
  · rintro x fl L s7 w7 h7 q7 ⟨p7, _, _, ⟨rfl, l1, l2⟩, _, _⟩
    go
    exact Ends.returns h7 q7 (.pure _) ⟨rfl, rfl, PostM.next p2 e2 p7 (by omega)⟩

end BCRun
