import BCRun.Lib3

set_option autoImplicit false

/-! `Endpoint._take_chunk`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Purpose)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def purposeV : Purpose → V
  | .local => strV n!"local"
  | .ticket => strV n!"ticket"
def optV : Option Bytes → V
  | none => noneV
  | some b => bytesV b

def takeChunk_sc : Scope :=
  ⟨[n!"self", n!"name", n!"purpose", n!"row"], [], [], Endpoint_takeChunk_around.imports⟩

/-- What `_take_chunk` has read and written: `x` is the row, afterwards the store has none of this name. -/
def Taken (r : Ref) (a : Adr) (name : Nat) (s s' : St) (x : Option Bytes) : Prop :=
  ∃ z, s.world.store r = some z ∧ Host.dictGet z.dev.chunks name = x ∧
    (x = none → s'.world = s.world ∧ s'.cell a.db = s.cell a.db) ∧
    ∀ c, x = some c → s'.world.store r =
      some {z with dev := {z.dev with chunks := Host.dictPop z.dev.chunks name}}

/-- `self._take_chunk(name, purpose=...)`: one query and one deletion against `Endpoint.takeChunk`. -/
theorem raw_takeChunkMore (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (name : Nat) (p : Purpose) :
    Ends q s.txns (Host.Endpoint.takeChunk r name p) w (supply s.env)
      (fun x v s' w' => v = optV x ∧ Post r a n s w s' w' ∧ Taken r a name s s' x) (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_takeChunk none y [.obj (.ref a.obj), nat name, purposeV p] [] s) := by
  refine of_tree Endpoint_takeChunk_same C d .Endpoint_takeChunk none rfl y _ _ s takeChunk_sc
    [n!"self", n!"name", n!"purpose"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  cases p <;>
  · ev [Endpoint_takeChunk_src, Src.eval, Endpoint_takeChunk_body, h, eo, purposeV]
    simp only [Host.Endpoint.takeChunk, Host.Sql.chunk, Host.Sql.dropChunk, tr]
    conds
    -- the name does not fit the purpose
    all_goals try exact .raises h hq (isExc _ _) .raise (.refl f e0)
    disk e1 he
    · have qe : q → Quiet e1 := fun x => he.quiet (hq x)
      rcases hw : s.world.store r with _ | x
      · go
        exact .raises h qe (isExc _ _) (by
          rw [env_setEnv, he.supply]; exact .bind_raised (.fails (by simp only [fs, hw]; rfl)))
          (by post e0, f)
      · refine .step (a := x) (w1 := w) (u1 := supply s.env) (.done (by simp only [fs, hw]; rfl)) ?_
        rcases hx : Host.dictGet x.dev.chunks name with _ | b
        · go
          exact .returns h qe (by rw [env_alloc, env_setEnv, he.supply]; exact .pure _)
            ⟨rfl, by post e0, f, x, hw, hx, fun _ => ⟨rfl, by go⟩, fun _ h => nomatch h⟩
        · go
          disk e2 he2
          · go
            have hh := hits_pos hx
            exact .returns h (fun x => he2.quiet (qe x))
              (by simp only [env_alloc, env_setCell, env_setWorld, env_setEnv, he2.supply, he.supply]
                  exact .bind (.done (by simp only [fs, hw]; rfl)) (.pure _))
              ⟨rfl, by post e0, f.putStore, x, hw, hx, (fun h => nomatch h), fun _ _ => Host.put_same _ _ _⟩
          · go
            refuse he2 qe he.supply
          · go
            vanish he2 qe he.supply
    · go
      refuse he hq rfl
    · go
      vanish he hq rfl

theorem raw_takeChunk (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (name : Nat) (p : Purpose) :
    Ends q s.txns (Host.Endpoint.takeChunk r name p) w (supply s.env)
      (fun x v s' w' => v = optV x ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_takeChunk none y [.obj (.ref a.obj), nat name, purposeV p] [] s) :=
  (raw_takeChunkMore q C d y s w r a n h hq f e name p).imp (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) fun _ _ h => h

end BCRun
