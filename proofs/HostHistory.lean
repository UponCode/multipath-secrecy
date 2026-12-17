import HostConstruct

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Every finite history of the registered controller. The caller chooses commands
and arguments freely and may react to what was shown. Each command has its own
faults, samples and tokens. One controller object exists at a time: opening
replaces the previous one. A lost process leaves only files.
-/

variable {C : Crypto} {w : World} {st : State}

/-- The interface of the registered profile. -/
inductive Command where
  | construct (pair : Loose Nat)
  | close
  | start (req : Loose Request)
  | receive (req : Loose Request) (frames : Loose (List (Loose Bytes)))
  | finish (req : Loose Request) (ack : Loose Bytes)
  | settle (req : Loose Request) (position : Loose Position) (retire : Loose Bool)
  | recoverPrefix (req : Loose Request)
  | release (req : Loose Request) (names : Loose (List (Loose Int)))
  | offer (req : Loose Request)
  | rotate (req : Loose Request) (ticket : Loose Bytes)
  | revoke

/-- The translated method and what its return value shows. -/
def Command.run (C : Crypto) : Command → M (Option Shown)
  | .construct p => do Controller.open p; pure none
  | .close => do Controller.close; pure none
  | .start r => do let x ← Controller.start C r; pure (some (.frames x))
  | .receive r f => do let x ← Controller.receive C r f; pure (some (.reply x))
  | .finish r a => do let x ← Controller.finish r a; pure (some (.verdict x))
  | .settle r p q => do let x ← Controller.settle r p q; pure (some (.settled x))
  | .recoverPrefix r => do let x ← Controller.recoverPrefix r; pure (some (.recovered x))
  | .release r n => do let x ← Controller.release r n; pure (some (.batch x))
  | .offer r => do let x ← Controller.offer C r; pure (some (.document x))
  | .rotate r t => do let x ← Controller.rotate C r t; pure (some (.epoch x))
  | .revoke => do Controller.revoke; pure none

/-- Files and, while `live`, a constructed controller in a running process. -/
structure Process where
  world : World
  live : Bool

/-- One command with its surroundings. A closed or failed controller shows nothing. -/
def Process.next (C : Crypto) (m : Process) (c : Command) (e : Env) : Process × Option Shown :=
  match c with
  | .close => (⟨m.world.lost,false⟩,none)
  | .construct p =>
    match Command.run C (.construct p) e m.world.lost with
    | (.ok x,_,v) => (⟨v,true⟩,x)
    | (.raised,_,v) | (.died,_,v) => (⟨v.lost,false⟩,none)
  | c =>
    if m.live then
      match c.run C e m.world with
      | (.ok x,_,v) => (⟨v,true⟩,x)
      | (.raised,_,v) => (⟨v,true⟩,none)
      | (.died,_,v) => (⟨v.lost,false⟩,none)
    else (m,none)

def Process.history (C : Crypto) (m : Process) : List (Command × Env) → Process × List Shown
  | [] => (m,[])
  | (c,e)::rest =>
    let (n,x) := m.next C c e
    let (z,xs) := n.history C rest
    (z,x.toList ++ xs)

/-- The files represent the state. A live controller holds the handles of one epoch. -/
def Represents (m : Process) (st : State) : Prop := Rep m.world st ∧ (m.live = true → Wired m.world)

theorem wired_of {v : World} (h : Wired w) (e : v.ctl.wires = w.ctl.wires) : Wired v := by
  simp only [Control.wires,Prod.mk.injEq] at e
  exact ⟨by rw [e.1,e.2.2]; exact h.a,by rw [e.2.1,e.2.2]; exact h.b⟩

/-- Every command other than construction, in the form used by the induction. -/
theorem command_sat (c : Command) (plain : ∀ p, c ≠ .construct p) (h : Rep w st) (wi : Wired w) :
    Sat (c.run C) w (fun x v => Wired v ∧ match x with
      | none => Safe C st v
      | some y => Ends C st y v) (fun v => Wired v ∧ Safe C st v) := by
  have go : ∀ {α : Type} {m : M α} {f : α → Shown}, Steady m →
      Sat m w (fun a v => Ends C st (f a) v) (Safe C st) →
      Sat (do let x ← m; pure (some (f x))) w (fun x v => Wired v ∧ match x with
        | none => Safe C st v
        | some y => Ends C st y v) (fun v => Wired v ∧ Safe C st v) := by
    intro α m f s k
    refine sat_bind ((Sat.both (s.at_ w) k).mono ?_ fun v x => ⟨wired_of wi x.1,x.2⟩)
    rintro a v ⟨e,k⟩
    exact sat_pure _ ⟨wired_of wi e,k⟩
  cases c with
  | construct p => exact absurd rfl (plain p)
  | close =>
    refine sat_bind ((Sat.both ((by
      unfold Controller.close clearControl
      steadily : Steady Controller.close).at_ w) (close_sat (C := C) h)).mono ?_
        fun v x => ⟨wired_of wi x.1,x.2⟩)
    rintro _ v ⟨e,k⟩
    exact sat_pure _ ⟨wired_of wi e,Safe.self k⟩
  | start r => exact go (Wires.start C r) (start_command h wi r)
  | receive r f => exact go (Wires.receive C r f) (receive_command h wi r f)
  | finish r a => exact go (Wires.finish r a) (finish_command h wi r a)
  | settle r p q => exact go (Wires.settle r p q) (settle_command h wi r p q)
  | recoverPrefix r => exact go (Wires.recover r) (recover_command h wi r)
  | release r n => exact go (Wires.release r n) (release_command h wi r n)
  | offer r => exact go (Wires.offer C r) (offer_command h wi r)
  | rotate r t => exact go (Wires.rotate C r t) (rotate_command h wi r t)
  | revoke =>
    refine sat_bind ((Sat.both (Wires.revoke.at_ w) (revoke_sat (C := C) h)).mono ?_
      fun v x => ⟨wired_of wi x.1,x.2⟩)
    rintro _ v ⟨e,s1,a,b,_⟩
    exact sat_pure _ ⟨wired_of wi e,s1,a,b⟩

theorem Sat.result {α : Type} {m : M α} {Q : α → World → Prop} {E : World → Prop} (h : Sat m w Q E)
    (e : Env) {r : Res α} {e' : Env} {v : World} (hr : m e w = (r,e',v)) :
    match r with | .ok a => Q a v | .raised => E v | .died => E v := by
  have := h e
  rw [hr] at this
  cases r <;> exact this

/-- One command: zero or more silent actions, and its result shown at the end. -/
theorem next_exact (m : Process) (h : Represents m st) (c : Command) (e : Env) :
    ∃ st', History C st (m.next C c e).2.toList st' ∧ Represents (m.next C c e).1 st' := by
  have silent : ∀ {v : World}, Safe C st v → ∃ st', History C st [] st' ∧
      Represents ⟨v.lost,false⟩ st' := fun k =>
    k.elim fun s x => ⟨s,History.refl.reach x.1,x.2.lost,by simp⟩
  have plain : ∀ c : Command, (∀ p, c ≠ .construct p) → c ≠ .close →
      (m.next C c e) = if m.live then
        match c.run C e m.world with
        | (.ok x,_,v) => (⟨v,true⟩,x)
        | (.raised,_,v) => (⟨v,true⟩,none)
        | (.died,_,v) => (⟨v.lost,false⟩,none)
      else (m,none) := by
    intro c a b
    cases c <;> first | rfl | exact absurd rfl (a _) | exact absurd rfl b
  have other : ∀ c : Command, (∀ p, c ≠ .construct p) → c ≠ .close →
      ∃ st', History C st (m.next C c e).2.toList st' ∧ Represents (m.next C c e).1 st' := by
    intro c a b
    rw [plain c a b]
    cases hl : m.live with
    | false => exact ⟨st,.refl,h⟩
    | true =>
      have k := command_sat (C := C) c a h.1 (h.2 hl) e
      simp only [ite_true]
      revert k
      rcases c.run C e m.world with ⟨r,e',v⟩
      cases r with
      | ok x =>
        cases x with
        | none =>
          rintro ⟨wi,s,r,p⟩
          exact ⟨s,History.refl.reach r,p,fun _ => wi⟩
        | some y =>
          rintro ⟨wi,s,r,p,b⟩
          refine ⟨{s with box := none},?_,?_,fun _ => wi⟩
          · exact History.show_ (History.refl.reach r) b
          · exact p.outer rfl rfl rfl rfl rfl rfl rfl p.site p.policy
      | raised =>
        rintro ⟨wi,s,r,p⟩
        exact ⟨s,History.refl.reach r,p,fun _ => wi⟩
      | died => rintro ⟨_,k⟩; exact silent k
  cases c with
  | close => exact ⟨st,.refl,h.1.lost,by simp [Process.next]⟩
  | construct p =>
    have k : Sat (Command.run C (.construct p)) m.world.lost
        (fun x v => x = none ∧ Safe C st v ∧ Wired v) (Safe C st) :=
      sat_bind ((open_command (C := C) h.1.lost p).mono (fun _ _ x => sat_pure _ ⟨rfl,x⟩) fun _ x => x)
    rcases hr : Command.run C (.construct p) e m.world.lost with ⟨r,e',v⟩
    have q := k.result e hr
    simp only [Process.next,hr]
    cases r with
    | ok x =>
      obtain ⟨rfl,⟨s,r,p⟩,wi⟩ := q
      exact ⟨s,History.refl.reach r,p,fun _ => wi⟩
    | raised => exact silent q
    | died => exact silent q
  | _ => exact other _ (by simp) (by simp)

theorem History.trans {s t u : State} {xs ys : List Shown} (a : History C s xs t)
    (b : History C t ys u) : History C s (xs ++ ys) u := by
  induction b with
  | refl => simpa using a
  | step _ k ih => exact .step ih k
  | show_ _ k ih => rw [← List.append_assoc]; exact .show_ ih k

/-- Any finite history of commands and failures is a history of the specification
with the same shown results in the same order, ending in represented states. -/
theorem history_exact (m : Process) (h : Represents m st) (cs : List (Command × Env)) :
    ∃ st', History C st (m.history C cs).2 st' ∧ Represents (m.history C cs).1 st' := by
  induction cs generalizing m st with
  | nil => exact ⟨st,.refl,h⟩
  | cons c cs ih =>
    obtain ⟨c,e⟩ := c
    obtain ⟨s1,a,b⟩ := next_exact (C := C) m h c e
    obtain ⟨s2,a2,b2⟩ := ih _ b
    exact ⟨s2,a.trans a2,b2⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
