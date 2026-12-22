/-
Simulation between computations of the evaluator and runs of compiled code.

`Sim n r c ok er` relates the result `r` of a computation with loop budget `n` to the
configuration `c`: a value or an exception is reached by finitely many steps; if the computation
gives no result, the machine is still running after `n` steps.
-/
import PyBC.Compile
set_option autoImplicit false
namespace PyBC

variable {A B X S P : Type}

def Cfg.isRun : Cfg P X S → Bool
  | .run _ _ => true
  | _ => false

/-- A final configuration stays as it is. -/
def Absorb (f : Cfg P X S → Cfg P X S) : Prop := ∀ c, c.isRun = false → f c = c

theorem cstep_absorb (O : Ops X S) (C : Cd) : Absorb (cstep O C) := by
  intro c h; cases c with
  | run a d => simp [Cfg.isRun] at h
  | done o s => rfl
  | stuck => rfl

theorem code_absorb (O : Ops X S) (c : Code) : Absorb (c.step O) := by
  intro c h; cases c with
  | run a d => simp [Cfg.isRun] at h
  | done o s => rfl
  | stuck => rfl

theorem steps_add (f : Cfg P X S → Cfg P X S) (m n : Nat) (c : Cfg P X S) :
    steps f (m + n) c = steps f n (steps f m c) := by
  induction m generalizing c with
  | zero => simp [steps]
  | succ m ih => rw [Nat.succ_add]; exact ih (f c)

theorem steps_final {f : Cfg P X S → Cfg P X S} (hf : Absorb f) {c : Cfg P X S}
    (h : c.isRun = false) (n : Nat) : steps f n c = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [steps, hf c h, ih]

/-- Reachable in finitely many steps. -/
def Star (f : Cfg P X S → Cfg P X S) (c c' : Cfg P X S) : Prop := ∃ n, steps f n c = c'

theorem Star.refl (f : Cfg P X S → Cfg P X S) (c : Cfg P X S) : Star f c c := ⟨0, rfl⟩

theorem Star.trans {f : Cfg P X S → Cfg P X S} {a b c : Cfg P X S} :
    Star f a b → Star f b c → Star f a c := by
  rintro ⟨m, hm⟩ ⟨n, hn⟩
  exact ⟨m + n, by rw [steps_add, hm, hn]⟩

theorem Star.head {f : Cfg P X S → Cfg P X S} {a b c : Cfg P X S} (h : f a = b) :
    Star f b c → Star f a c := Star.trans ⟨1, h⟩

/-- Still running after `n` steps. -/
def Busy (f : Cfg P X S → Cfg P X S) (n : Nat) (c : Cfg P X S) : Prop :=
  (steps f n c).isRun = true

theorem Busy.of_add {f : Cfg P X S → Cfg P X S} (hf : Absorb f) {m n : Nat} {c : Cfg P X S}
    (h : Busy f (n + m) c) : Busy f n c := by
  unfold Busy at *
  rw [steps_add] at h
  cases h' : (steps f n c).isRun with
  | true => rfl
  | false => rw [steps_final hf h', h'] at h; cases h

theorem Busy.mono {f : Cfg P X S → Cfg P X S} (hf : Absorb f) {m n : Nat} {c : Cfg P X S}
    (h : Busy f n c) (hm : m ≤ n) : Busy f m c := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hm
  exact h.of_add hf

theorem Busy.of_star {f : Cfg P X S → Cfg P X S} (hf : Absorb f) {n : Nat} {c c' : Cfg P X S}
    (hs : Star f c c') (h : Busy f n c') : Busy f n c := by
  obtain ⟨m, hm⟩ := hs
  have : Busy f (n + m) c := by
    unfold Busy; rw [Nat.add_comm, steps_add, hm]; exact h
  exact this.of_add hf

theorem Busy.succ {f : Cfg P X S → Cfg P X S} {n : Nat} {c c' : Cfg P X S}
    (h : f c = c') (hb : Busy f n c') : Busy f (n + 1) c := by
  unfold Busy; simp only [steps, h]; exact hb

/-! ### Expression level -/

def Sim (f : Cfg P X S → Cfg P X S) (n : Nat) (r : Option (Except (Val X) A × S))
    (c : Cfg P X S) (ok : A → S → Cfg P X S) (er : Val X → S → Cfg P X S) : Prop :=
  match r with
  | none => Busy f n c
  | some (.ok a, s) => Star f c (ok a s)
  | some (.error e, s) => Star f c (er e s)

section
variable {f : Cfg P X S → Cfg P X S} {n : Nat}

theorem Sim.star {r : Option (Except (Val X) A × S)} {c c' : Cfg P X S}
    {ok : A → S → Cfg P X S} {er : Val X → S → Cfg P X S} (hf : Absorb f) (h : Star f c c')
    (hs : Sim f n r c' ok er) : Sim f n r c ok er := by
  match r, hs with
  | none, hs => exact Busy.of_star hf h hs
  | some (.ok a, s), hs => exact h.trans hs
  | some (.error e, s), hs => exact h.trans hs

theorem Sim.step {r : Option (Except (Val X) A × S)} {c c' : Cfg P X S}
    {ok : A → S → Cfg P X S} {er : Val X → S → Cfg P X S} (hf : Absorb f) (h : f c = c')
    (hs : Sim f n r c' ok er) : Sim f n r c ok er := hs.star hf ⟨1, h⟩

theorem Sim.bind {m : EM X S A} {g : A → EM X S B} {s : S} {c : Cfg P X S}
    {ok : A → S → Cfg P X S} {ok' : B → S → Cfg P X S} {er er' : Val X → S → Cfg P X S}
    (hf : Absorb f) (hm : Sim f n (m s) c ok er)
    (her : ∀ e s, er e s = er' e s)
    (hg : ∀ a s', m s = some (.ok a, s') → Sim f n (g a s') (ok a s') ok' er') :
    Sim f n ((m >>= g) s) c ok' er' := by
  match hr : m s with
  | none =>
    have h : (m >>= g) s = none := by simp only [Bind.bind, hr]
    rw [hr] at hm; rw [h]; exact hm
  | some (.error e, s') =>
    have h : (m >>= g) s = some (.error e, s') := by simp only [Bind.bind, hr]
    rw [hr] at hm; rw [h]; show Star f c _; rw [← her]; exact hm
  | some (.ok a, s') =>
    have h : (m >>= g) s = g a s' := by simp only [Bind.bind, hr]
    rw [hr] at hm; rw [h]; exact (hg a s' hr).star hf hm

theorem Sim.after {r : Option (Except (Val X) A × S)} {c : Cfg P X S}
    {ok ok' : A → S → Cfg P X S} {er er' : Val X → S → Cfg P X S} (h : Sim f n r c ok er)
    (ho : ∀ a s, r = some (.ok a, s) → Star f (ok a s) (ok' a s)) (he : ∀ e s, er e s = er' e s) :
    Sim f n r c ok' er' := by
  match r, h with
  | none, h => exact h
  | some (.ok a, s), h => exact Star.trans h (ho a s rfl)
  | some (.error e, s), h => show Star f c (er' e s); rw [← he]; exact h

theorem EM.bind_inv {m : EM X S A} {g : A → EM X S B} {s s' : S} {b : B}
    (h : (m >>= g) s = some (.ok b, s')) :
    ∃ a s1, m s = some (.ok a, s1) ∧ g a s1 = some (.ok b, s') := by
  match hr : m s with
  | none => simp only [Bind.bind, hr] at h; cases h
  | some (.error e, s1) => simp only [Bind.bind, hr] at h; cases h
  | some (.ok a, s1) => simp only [Bind.bind, hr] at h; exact ⟨a, s1, rfl, h⟩

theorem Sim.pure {a : A} {s : S} {c : Cfg P X S} {ok : A → S → Cfg P X S}
    {er : Val X → S → Cfg P X S} (h : Star f c (ok a s)) :
    Sim f n ((Pure.pure a : EM X S A) s) c ok er := h

/-! ### Statement level -/

def SimM (f : Cfg P X S → Cfg P X S) (n : Nat) (r : Option (Except (Val X) A × Env X × S))
    (c : Cfg P X S) (ok : A → Env X → S → Cfg P X S → Prop)
    (er : Val X → Env X → S → Cfg P X S) : Prop :=
  match r with
  | none => Busy f n c
  | some (.ok a, L, s) => ∃ c', Star f c c' ∧ ok a L s c'
  | some (.error e, L, s) => Star f c (er e L s)

theorem SimM.star {r : Option (Except (Val X) A × Env X × S)} {c c' : Cfg P X S}
    {ok : A → Env X → S → Cfg P X S → Prop} {er : Val X → Env X → S → Cfg P X S}
    (hf : Absorb f) (h : Star f c c') (hs : SimM f n r c' ok er) : SimM f n r c ok er := by
  match r, hs with
  | none, hs => exact Busy.of_star hf h hs
  | some (.ok a, L, s), ⟨c2, h2, ho⟩ => exact ⟨c2, h.trans h2, ho⟩
  | some (.error e, L, s), hs => exact h.trans hs

theorem SimM.step {r : Option (Except (Val X) A × Env X × S)} {c c' : Cfg P X S}
    {ok : A → Env X → S → Cfg P X S → Prop} {er : Val X → Env X → S → Cfg P X S}
    (hf : Absorb f) (h : f c = c') (hs : SimM f n r c' ok er) : SimM f n r c ok er :=
  hs.star hf ⟨1, h⟩

theorem SimM.pure {a : A} {L : Env X} {s : S} {c c' : Cfg P X S}
    {ok : A → Env X → S → Cfg P X S → Prop} {er : Val X → Env X → S → Cfg P X S}
    (h : Star f c c') (ho : ok a L s c') :
    SimM f n ((Pure.pure a : SM X S A) L s) c ok er := ⟨c', h, ho⟩

theorem SimM.bind {m : SM X S A} {g : A → SM X S B} {L : Env X} {s : S} {c : Cfg P X S}
    {ok : A → Env X → S → Cfg P X S → Prop} {ok' : B → Env X → S → Cfg P X S → Prop}
    {er er' : Val X → Env X → S → Cfg P X S} (hf : Absorb f) (hm : SimM f n (m L s) c ok er)
    (her : ∀ e L s, er e L s = er' e L s)
    (hg : ∀ a L' s' c', m L s = some (.ok a, L', s') → ok a L' s' c' →
      SimM f n (g a L' s') c' ok' er') :
    SimM f n ((m >>= g) L s) c ok' er' := by
  match hr : m L s with
  | none =>
    have h : (m >>= g) L s = none := by simp only [Bind.bind, hr]
    rw [hr] at hm; rw [h]; exact hm
  | some (.error e, L', s') =>
    have h : (m >>= g) L s = some (.error e, L', s') := by simp only [Bind.bind, hr]
    rw [hr] at hm; rw [h]; show Star f c _; rw [← her]; exact hm
  | some (.ok a, L', s') =>
    have h : (m >>= g) L s = g a L' s' := by simp only [Bind.bind, hr]
    rw [hr] at hm; rw [h]
    obtain ⟨c', h1, h2⟩ := hm
    exact (hg a L' s' c' hr h2).star hf h1

/-- An expression level computation inside a statement level one. -/
theorem SimM.lift_bind {m : Env X → EM X S A} {g : A → SM X S B} {L : Env X} {s : S}
    {c : Cfg P X S} {ok : A → S → Cfg P X S} {ok' : B → Env X → S → Cfg P X S → Prop}
    {er : Val X → S → Cfg P X S} {er' : Val X → Env X → S → Cfg P X S} (hf : Absorb f)
    (hm : Sim f n (m L s) c ok er) (her : ∀ e s, er e s = er' e L s)
    (hg : ∀ a s', m L s = some (.ok a, s') → SimM f n (g a L s') (ok a s') ok' er') :
    SimM f n ((lift m >>= g) L s) c ok' er' := by
  refine SimM.bind (ok := fun a L' s' c' => L' = L ∧ c' = ok a s' ∧ m L s = some (.ok a, s'))
    (er := fun e L' s' => er' e L' s') hf ?_ (fun _ _ _ => rfl) ?_
  · match hr : m L s with
    | none => simp only [lift, hr]; rw [hr] at hm; exact hm
    | some (.error e, s') =>
      simp only [lift, hr]; rw [hr] at hm; show Star f c (er' e L s'); rw [← her]; exact hm
    | some (.ok a, s') => simp only [lift, hr]; rw [hr] at hm; exact ⟨_, hm, rfl, rfl, rfl⟩
  · rintro a L' s' c' - ⟨rfl, rfl, h⟩
    exact hg a s' h

theorem SimM.after {r : Option (Except (Val X) A × Env X × S)} {c : Cfg P X S}
    {ok ok' : A → Env X → S → Cfg P X S → Prop} {er er' : Val X → Env X → S → Cfg P X S}
    (h : SimM f n r c ok er)
    (ho : ∀ a L s c', r = some (.ok a, L, s) → ok a L s c' → ∃ c2, Star f c' c2 ∧ ok' a L s c2)
    (he : ∀ e L s, er e L s = er' e L s) : SimM f n r c ok' er' := by
  match r, h with
  | none, h => exact h
  | some (.ok a, L, s), ⟨c2, h2, h3⟩ =>
    obtain ⟨c3, h4, h5⟩ := ho a L s c2 rfl h3
    exact ⟨c3, h2.trans h4, h5⟩
  | some (.error e, L, s), h => show Star f c _; rw [← he]; exact h

theorem SimM.imp {r : Option (Except (Val X) A × Env X × S)} {c : Cfg P X S}
    {ok ok' : A → Env X → S → Cfg P X S → Prop} {er er' : Val X → Env X → S → Cfg P X S}
    (h : SimM f n r c ok er) (ho : ∀ a L s c', r = some (.ok a, L, s) → ok a L s c' → ok' a L s c')
    (he : ∀ e L s, er e L s = er' e L s) : SimM f n r c ok' er' := by
  match r, h with
  | none, h => exact h
  | some (.ok a, L, s), ⟨c2, h2, h3⟩ => exact ⟨c2, h2, ho a L s c2 rfl h3⟩
  | some (.error e, L, s), h => show Star f c _; rw [← he]; exact h

end
end PyBC
