import HostSource

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Rules for reasoning about every outcome of a translated method. Post covers a
returned result, the other predicate covers an exception and a lost process.
No assumption is made about the faults, samples, tokens or open choices.
-/

def Sat {α : Type} (m : M α) (w : World) (Q : α → World → Prop) (E : World → Prop) : Prop :=
  ∀ e, match m e w with
    | (.ok a,_,v) => Q a v
    | (.raised,_,v) => E v
    | (.died,_,v) => E v

/-- Only completed runs matter. -/
def Any : World → Prop := fun _ => True

variable {α β : Type} {w : World} {Q : α → World → Prop} {E : World → Prop}

theorem Sat.mono {m : M α} {P : α → World → Prop} {F : World → Prop} (h : Sat m w P F)
    (q : ∀ a v, P a v → Q a v) (x : ∀ v, F v → E v) : Sat m w Q E := by
  intro e
  have := h e
  revert this
  rcases m e w with ⟨r,e',v⟩
  cases r <;> simp only
  · exact q _ _
  · exact x _
  · exact x _

theorem Sat.both {m : M α} {P : α → World → Prop} {F : World → Prop} (h : Sat m w P F)
    (g : Sat m w Q E) : Sat m w (fun a v => P a v ∧ Q a v) (fun v => F v ∧ E v) := by
  intro e
  have a := h e
  have b := g e
  revert a b
  rcases m e w with ⟨r,e',v⟩
  cases r <;> simp only <;> exact fun x y => ⟨x,y⟩

theorem sat_pure (a : α) (h : Q a w) : Sat (pure a) w Q E := fun _ => h
theorem sat_raise (h : E w) : Sat (raise : M α) w Q E := fun _ => h

theorem sat_bind {m : M β} {f : β → M α}
    (h : Sat m w (fun b v => Sat (f b) v Q E) E) : Sat (m >>= f) w Q E := by
  intro e
  have := h e
  revert this
  show (match m e w with | (.ok a,_,v) => _ | (.raised,_,v) => _ | (.died,_,v) => _) →
    (match (match m e w with
      | (.ok a,e,w) => f a e w | (.raised,e,w) => (.raised,e,w) | (.died,e,w) => (.died,e,w))
      with | (.ok a,_,v) => _ | (.raised,_,v) => _ | (.died,_,v) => _)
  rcases m e w with ⟨r,e',v⟩
  cases r <;> simp only
  · exact fun k => k e'
  · exact id
  · exact id

theorem sat_memory (f : World → α × World) (h : Q (f w).1 (f w).2) : Sat (memory f) w Q E :=
  fun _ => h

theorem sat_access (f : World → Option (α × World))
    (h : ∀ a v, f w = some (a,v) → Q a v) (x : E w) : Sat (access f) w Q E := by
  intro e
  unfold access
  rcases e.fault with ⟨k,e'⟩
  cases k <;> simp only <;> try exact x
  cases hf : f w with
  | none => exact x
  | some z => exact h _ _ hf

theorem sat_look (f : World → α) (h : Q (f w) w) (x : E w) : Sat (look f) w Q E := by
  refine sat_access _ ?_ x
  intro a v eq
  simp only [Option.some.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h

theorem sat_find (f : World → Option α) (h : ∀ a, f w = some a → Q a w) (x : E w) :
    Sat (find f) w Q E := by
  refine sat_access _ ?_ x
  intro a v eq
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at eq
  obtain ⟨b,hb,rfl,rfl⟩ := eq
  exact h _ hb

theorem sat_mayRefuse {Q : Unit → World → Prop} (h : Q () w) (x : E w) : Sat mayRefuse w Q E :=
  sat_look _ h x

theorem sat_durable {Q : Unit → World → Prop} (f : World → World) (h : Q () (f w)) (x : E w)
    (y : E (f w)) : Sat (durable f) w Q E := by
  intro e
  unfold durable
  rcases e.fault with ⟨k,e'⟩
  cases k <;> simp only <;> assumption

theorem sat_replace {Q : Unit → World → Prop} (f : World → World) (h : Q () (f w)) (x : E w)
    (y : E (f w).lost) : Sat (replace f) w Q E := by
  intro e
  unfold replace
  rcases e.fault with ⟨k,e'⟩
  cases k <;> simp only <;> assumption

theorem sat_coin {Q : Bytes → World → Prop} (h : ∀ c, Q c w) (x : E w) : Sat coin w Q E := by
  intro e
  unfold coin
  cases e.coins <;> simp only
  · exact x
  · exact h _

theorem sat_token {Q : Nat → World → Prop} (h : ∀ t, Q (t+1) w) (x : E w) : Sat token w Q E := by
  intro e
  unfold token
  cases e.tokens <;> simp only
  · exact x
  · exact h _

theorem sat_choice {Q : Bool → World → Prop} (h : ∀ b, Q b w) : Sat choice w Q E := fun _ => h _

theorem sat_ticketTest {Q : Bool → World → Prop} (me other : Role) (old new count : Nat) (names : List Nat)
    (text : Bytes) (h : ∀ b, Q b w) (x : E w) :
    Sat (ticketTest me other old new count names text) w Q E := by
  rcases ticketTest_pure me other old new count names text with ⟨b,e⟩ | e <;> rw [e]
  · exact sat_pure _ (h b)
  · exact sat_raise x

theorem sat_ite {c : Prop} [Decidable c] {m n : M α} (t : c → Sat m w Q E) (f : ¬c → Sat n w Q E) :
    Sat (if c then m else n) w Q E := by
  by_cases h : c
  · rw [ite_eq_left h]; exact t h
  · rw [ite_eq_right h]; exact f h

theorem sat_transaction (p : Part) (body : M α)
    (h : Sat body w (fun a v => Q a v ∧ E v ∧ E (p.restore w v)) (fun v => E (p.restore w v)))
    (x : E w) : Sat (transaction p body) w Q E := by
  intro e
  unfold transaction
  rcases e.fault with ⟨k,e1⟩
  cases k <;> simp only <;> try exact x
  have := h e1
  revert this
  rcases body e1 w with ⟨r,e2,v⟩
  cases r <;> simp only
  · intro k
    rcases e2.fault with ⟨l,e3⟩
    cases l <;> simp only
    · exact k.1
    · exact k.2.2
    · exact k.2.1
    · exact k.2.2
    · exact k.2.1
  · exact id
  · exact id

theorem sat_cleanup (body : M α) (handler : M Unit)
    (h : Sat body w Q (fun v => E v ∧ Sat handler v (fun _ => E) E)) :
    Sat (cleanup body handler) w Q E := by
  intro e
  have := h e
  revert this
  unfold cleanup
  rcases body e w with ⟨r,e1,v⟩
  cases r <;> simp only
  · exact id
  · intro k
    have := k.2 e1
    revert this
    rcases handler e1 v with ⟨s,e2,u⟩
    cases s <;> simp only <;> exact id
  · exact fun k => k.1

theorem sat_attempt {Q : Bool → World → Prop} (body : M Unit)
    (h : Sat body w (fun _ v => Q true v) (fun v => Q false v ∧ E v)) :
    Sat (attempt body) w Q E := by
  intro e
  have := h e
  revert this
  unfold attempt
  rcases body e w with ⟨r,e1,v⟩
  cases r <;> simp only
  · exact id
  · exact fun k => k.1
  · exact fun k => k.2

theorem sat_each {σ : Type} {Q : σ → World → Prop} (f : σ → β → M σ) (I : List β → σ → World → Prop)
    (xs : List β) (s : σ) (start : I xs s w)
    (next : ∀ x xs s w, I (x::xs) s w → Sat (f s x) w (I xs) E)
    (stop : ∀ s w, I [] s w → Q s w) : Sat (each f s xs) w Q E := by
  induction xs generalizing s w with
  | nil => exact sat_pure _ (stop _ _ start)
  | cons x xs ih => exact sat_bind ((next _ _ _ _ start).mono (fun a v h => ih a h) fun _ h => h)

theorem sat_mapEach {Q : List β → World → Prop} (f : α → M β) (I : List α → List β → World → Prop)
    (xs : List α) (start : I [] [] w)
    (next : ∀ xs x ys w, I xs ys w → Sat (f x) w (fun y => I (xs ++ [x]) (ys ++ [y])) E)
    (stop : ∀ ys w, I xs ys w → Q ys w) : Sat (mapEach f xs) w Q E := by
  have go : ∀ (ys : List α) (pre : List α) (out : List β) (w : World), I pre out w →
      Sat (mapEach f ys) w (fun zs v => I (pre ++ ys) (out ++ zs) v) E := by
    intro ys
    induction ys with
    | nil => intro pre out w h; exact sat_pure _ (by simpa using h)
    | cons y ys ih =>
      intro pre out w h
      refine sat_bind ((next _ y _ _ h).mono (fun a v k => ?_) fun _ h => h)
      refine sat_bind ((ih _ _ v k).mono (fun b u l => ?_) fun _ h => h)
      exact sat_pure _ (by simpa using l)
  exact (go xs [] [] w start).mono (fun ys v h => stop _ _ (by simpa using h)) fun _ h => h

theorem sat_need {Q : α → World → Prop} (x : Option α) (h : ∀ a, x = some a → Q a w) (y : E w) :
    Sat (need x) w Q E := by
  cases x with
  | none => exact sat_raise y
  | some a => exact sat_pure _ (h a rfl)

theorem sat_xorB {Q : Bytes → World → Prop} (x y : Bytes) (h : x.length = y.length → Q (xorBytes x y) w)
    (z : E w) : Sat (xorB x y) w Q E := by
  unfold xorB
  exact sat_ite (fun k => sat_pure _ (h k)) fun _ => sat_raise z

-- Leaves
theorem sat_attr {β : Type} {Q : β → World → Prop} (r : Ref) (f : Handle → β)
    (h : Q (f (w.handle r)) w) : Sat (attr r f) w Q E := sat_memory _ h

theorem sat_setAttr {Q : Unit → World → Prop} (r : Ref) (f : Handle → Handle)
    (h : Q () {w with handle := put w.handle r (f (w.handle r))}) : Sat (setAttr r f) w Q E :=
  sat_memory _ h

theorem sat_self {β : Type} {Q : β → World → Prop} (f : Control → β) (h : Q (f w.ctl) w) :
    Sat (self? f) w Q E := sat_memory _ h

theorem sat_setSelf {Q : Unit → World → Prop} (f : Control → Control)
    (h : Q () {w with ctl := f w.ctl}) : Sat (setSelf f) w Q E := sat_memory _ h

theorem sat_row {Q : Store → World → Prop} (r : Ref) (h : ∀ s, w.store r = some s → Q s w) (x : E w) :
    Sat (Sql.row r) w Q E := sat_find _ h x

theorem sat_ask {β : Type} {Q : β → World → Prop} (r : Ref) (f : Device → β)
    (h : ∀ s, w.store r = some s → Q (f s.dev) w) (x : E w) : Sat (Sql.ask r f) w Q E :=
  sat_bind (sat_row r (fun s k => sat_pure _ (h s k)) x)

theorem sat_exec {β : Type} {Q : β → World → Prop} (r : Ref) (f : Store → Option (β × Store))
    (h : ∀ s a t, w.store r = some s → f s = some (a,t) →
      Q a {w with store := put w.store r (some t)}) (x : E w) : Sat (Sql.exec r f) w Q E := by
  refine sat_access _ ?_ x
  intro a v eq
  cases hs : w.store r with
  | none => simp [hs] at eq
  | some s =>
    simp only [hs,Option.map_eq_some_iff,Prod.mk.injEq] at eq
    obtain ⟨⟨b,t⟩,hf,rfl,rfl⟩ := eq
    exact h s b t hs hf

theorem sat_dev {β : Type} {Q : β → World → Prop} (r : Ref) (f : Device → Option (β × Device))
    (h : ∀ s a d, w.store r = some s → f s.dev = some (a,d) →
      Q a {w with store := put w.store r (some {s with dev := d})}) (x : E w) :
    Sat (Sql.dev r f) w Q E := by
  refine sat_exec r _ ?_ x
  intro s a t hs eq
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at eq
  obtain ⟨⟨b,d⟩,hf,rfl,rfl⟩ := eq
  exact h s b d hs hf

theorem sat_setDev {Q : Unit → World → Prop} (r : Ref) (f : Device → Device)
    (h : ∀ s, w.store r = some s → Q () {w with store := put w.store r (some {s with dev := f s.dev})})
    (x : E w) : Sat (Sql.setDev r f) w Q E := by
  refine sat_dev r _ ?_ x
  intro s a d hs eq
  cases eq
  exact h s hs

theorem sat_guarded {Q : Nat → World → Prop} (r : Ref) (p : Device → Bool) (f : Device → Device)
    (yes : ∀ s, w.store r = some s → p s.dev = true →
      Q 1 {w with store := put w.store r (some {s with dev := f s.dev})})
    (no : ∀ s, w.store r = some s → p s.dev = false →
      Q 0 {w with store := put w.store r (some s)})
    (x : E w) : Sat (Sql.guarded r p f) w Q E := by
  refine sat_dev r _ ?_ x
  intro s a d hs eq
  cases hp : p s.dev <;> simp only [hp,Bool.false_eq_true,ite_false,ite_true,Option.some.injEq,
    Prod.mk.injEq] at eq <;> obtain ⟨rfl,rfl⟩ := eq
  · exact no s hs hp
  · exact yes s hs hp

-- One store at a time
/-- v differs from w in the store r only. -/
def Only (r : Ref) (w v : World) : Prop := v = {w with store := put w.store r (v.store r)}

theorem Only.refl (r : Ref) (w : World) : Only r w w := by simp [Only]

theorem Only.trans {r : Ref} {u v w : World} (a : Only r u v) (b : Only r v w) : Only r u w := by
  unfold Only at *
  rw [b,a]
  simp

theorem Only.restore {r : Ref} {w v : World} (h : Only r w v) : (Part.store r).restore w v = w := by
  rw [h]; simp [Part.restore]

def Local {β : Type} (r : Ref) (m : M β) : Prop := ∀ w, Sat m w (fun _ v => Only r w v) (Only r w)

theorem Local.pure {β : Type} (r : Ref) (a : β) : Local r (pure a) := fun _ => sat_pure _ (Only.refl _ _)
theorem Local.raise {β : Type} (r : Ref) : Local r (raise : M β) := fun _ => sat_raise (Only.refl _ _)
theorem Local.bind {β γ : Type} {r : Ref} {m : M β} {f : β → M γ} (h : Local r m)
    (k : ∀ a, Local r (f a)) : Local r (m >>= f) := fun w =>
  sat_bind ((h w).mono (fun a v x => (k a v).mono (fun _ _ y => x.trans y) fun _ y => x.trans y)
    fun _ x => x)
theorem Local.ite {β : Type} {r : Ref} {c : Prop} [Decidable c] {m n : M β} (h : Local r m)
    (k : Local r n) : Local r (if c then m else n) := fun w => sat_ite (fun _ => h w) fun _ => k w
theorem Local.attr {β : Type} (r q : Ref) (f : Handle → β) : Local r (attr q f) :=
  fun _ => sat_attr _ _ (Only.refl _ _)
theorem Local.self {β : Type} (r : Ref) (f : Control → β) : Local r (self? f) :=
  fun _ => sat_self _ (Only.refl _ _)
theorem Local.look {β : Type} (r : Ref) (f : World → β) : Local r (look f) :=
  fun _ => sat_look _ (Only.refl _ _) (Only.refl _ _)
theorem Local.find {β : Type} (r : Ref) (f : World → Option β) : Local r (find f) :=
  fun _ => sat_find _ (fun _ _ => Only.refl _ _) (Only.refl _ _)
theorem Local.mayRefuse (r : Ref) : Local r mayRefuse := Local.look _ _
theorem Local.coin (r : Ref) : Local r coin := fun _ => sat_coin (fun _ => Only.refl _ _) (Only.refl _ _)
theorem Local.token (r : Ref) : Local r token := fun _ => sat_token (fun _ => Only.refl _ _) (Only.refl _ _)
theorem Local.choice (r : Ref) : Local r choice := fun _ => sat_choice fun _ => Only.refl _ _
theorem Local.ticketTest (r : Ref) (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    Local r (ticketTest me other old new count names text) := fun _ =>
  sat_ticketTest _ _ _ _ _ _ _ (fun _ => Only.refl _ _) (Only.refl _ _)
theorem Local.need {β : Type} (r : Ref) (x : Option β) : Local r (need x) := fun _ =>
  sat_need _ (fun _ _ => Only.refl _ _) (Only.refl _ _)
theorem Local.xorB (r : Ref) (x y : Bytes) : Local r (xorB x y) := fun _ =>
  sat_xorB _ _ (fun _ => Only.refl _ _) (Only.refl _ _)
theorem Local.exec {β : Type} (r : Ref) (f : Store → Option (β × Store)) : Local r (Sql.exec r f) :=
  fun _ => sat_exec _ _ (fun _ _ _ _ _ => by simp [Only]) (Only.refl _ _)
theorem Local.each {β σ : Type} {r : Ref} (f : σ → β → M σ) (h : ∀ s x, Local r (f s x))
    (xs : List β) : ∀ s, Local r (each f s xs) := by
  induction xs with
  | nil => exact fun s => Local.pure _ _
  | cons x xs ih => exact fun s => Local.bind (h s x) ih
theorem Local.mapEach {β γ : Type} {r : Ref} (f : β → M γ) (h : ∀ x, Local r (f x)) (xs : List β) :
    Local r (mapEach f xs) := by
  induction xs with
  | nil => exact Local.pure _ _
  | cons x xs ih => exact Local.bind (h x) fun _ => Local.bind ih fun _ => Local.pure _ _

theorem Local.addMasks (r : Ref) (xs : List (Nat × Bytes)) : Local r (Sql.addMasks r xs) := by
  induction xs with
  | nil => exact Local.pure _ _
  | cons x xs ih => exact Local.bind ih fun _ => Local.exec _ _

theorem Local.at {β : Type} {r : Ref} {m : M β} (h : Local r m) (w : World) :
    Sat m w (fun _ v => Only r w v) (Only r w) := h w

attribute [irreducible] Local

macro "local_step" : tactic => `(tactic| first
  | exact Local.pure _ _ | exact Local.raise _ | exact Local.attr _ _ _ | exact Local.self _ _
  | exact Local.mayRefuse _
  | exact Local.coin _ | exact Local.token _ | exact Local.choice _ | exact Local.need _ _
  | exact Local.ticketTest _ _ _ _ _ _ _ _
  | exact Local.xorB _ _ _ | exact Local.addMasks _ _ | exact Local.exec _ _ | exact Local.look _ _
  | exact Local.find _ _ | assumption
  | refine Local.bind ?_ ?_ | refine Local.ite ?_ ?_ | refine Local.each _ ?_ _ _
  | refine Local.mapEach _ ?_ _ | intro _ | split)

macro "locally" : tactic => `(tactic| (repeat' local_step))

-- The transaction wrapper of every device method
/-- The handle is the current owner of its store and anchor. -/
structure Fresh (w : World) (r : Ref) (s : Store) : Prop where
  here : w.store r = some s
  generation : s.generation = (w.handle r).generation
  mark : s.mark = (w.handle r).mark
  anchor : w.anchor r = some ((w.handle r).identity,(w.handle r).mark)

def commit1 (w : World) (r : Ref) (t : Store) : World :=
  {w with store := put w.store r (some {t with mark := (w.handle r).mark + 1})}
def commit2 (w : World) (r : Ref) (t : Store) : World :=
  {commit1 w r t with
    handle := put w.handle r {w.handle r with mark := (w.handle r).mark + 1}}
def commit3 (w : World) (r : Ref) (t : Store) : World :=
  {commit2 w r t with
    anchor := put w.anchor r (some ((w.handle r).identity,(w.handle r).mark + 1))}

/-- The files of w with the process memory h. -/
def World.hands (w : World) (h : Ref → Handle) : World := {w with handle := h}

@[simp] theorem hands_self (w : World) : w.hands w.handle = w := rfl

/-- v differs from w in the store r and in process memory only. -/
def OnlyH (r : Ref) (w v : World) : Prop :=
  v = {w.hands v.handle with store := put w.store r (v.store r)}

theorem OnlyH.restore {r : Ref} {w v : World} (h : OnlyH r w v) :
    (Part.store r).restore w v = w.hands v.handle := by
  rw [h]; simp [Part.restore,World.hands]

/-- A device method returns a result only after its transaction, its new mark and
its anchor are durable. With unchanged contents the mark may stay. The worlds
commit1 and commit2 are left by an error between these writes. A failed
transaction restores the store and leaves every other change of the body. -/
theorem sat_endpointG {r : Ref} {body : M α} (x : E w)
    (run : ∀ s, Fresh w r s → Sat body w (fun a v =>
      E ((Part.store r).restore w v) ∧ ∀ t, v.store r = some t →
      let u := (Part.store r).restore w v;
      (t = s → Q a u) ∧ E (commit1 u r t) ∧ E (commit2 u r t) ∧ E (commit3 u r t).lost ∧
        Q a (commit3 u r t)) (fun v => E ((Part.store r).restore w v))) :
    Sat (Endpoint.step r body) w Q E := by
  unfold Endpoint.step
  dsimp only
  refine sat_bind (sat_transaction _ _ ?_ x)
  have here : E ((Part.store r).restore w w) := by simpa [Part.restore] using x
  unfold Sql.generation
  refine sat_bind (sat_bind (sat_row _ ?_ here))
  intro s hs
  refine sat_pure _ (sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_raise here) fun hg => ?_)))
  unfold Sql.mark
  refine sat_bind (sat_bind (sat_row _ ?_ here))
  intro s' hs'
  cases hs.symm.trans hs'
  refine sat_pure _ (sat_bind (sat_attr _ _ ?_))
  have go : Fresh w r s → Sat (do
      let before ← Sql.row r
      let out ← body
      let changed ← Sql.changed r before
      let () ← (if changed then do
          let t ← attr r Handle.mark
          let _ ← Sql.setMark r (t + 1)
          pure ()
        else do pure ())
      pure (changed,out)) w (fun a v => Sat (do
        let () ← (if a.1 then do
            setAttr r fun h => {h with mark := h.mark + 1}
            let _ ← Endpoint.writeAnchor r
            pure ()
          else do pure ())
        pure a.2) v Q E ∧ E v ∧ E ((Part.store r).restore w v))
      (fun v => E ((Part.store r).restore w v)) := by
    intro fr
    refine sat_bind (sat_row _ ?_ here)
    intro b hb
    cases hs.symm.trans hb
    refine sat_bind ((run s fr).mono ?_ fun _ h => h)
    rintro a v ⟨back,hq⟩
    unfold Sql.changed
    refine sat_bind (sat_bind (sat_row _ ?_ back))
    intro t ht
    have q := hq t ht
    dsimp only at q
    have uh : ((Part.store r).restore w v).handle = v.handle := rfl
    have ustore : ((Part.store r).restore w v).store = put v.store r (w.store r) := rfl
    have vt : v = {(Part.store r).restore w v with
        store := put ((Part.store r).restore w v).store r (some t)} := by
      rw [ustore,put_put,← ht,put_self]; rfl
    have same (e : t = s) : v = (Part.store r).restore w v := by
      have k : put v.store r (w.store r) = v.store := by rw [hs,← e,← ht,put_self]
      show v = {v with store := put v.store r (w.store r)}
      rw [k]
    have again : (Part.store r).restore w (commit1 ((Part.store r).restore w v) r t) =
        (Part.store r).restore w v := by simp [Part.restore,commit1]
    have back0 := back
    generalize (Part.store r).restore w v = u at q uh ustore vt same again back
    have quiet (e : t = s) : Sat (do
        let () ← (if false then do
            let t ← attr r Handle.mark
            let _ ← Sql.setMark r (t + 1)
            pure ()
          else do pure ())
        pure (false,a)) v (fun a v => Sat (do
          let () ← (if a.1 then do
              setAttr r fun h => {h with mark := h.mark + 1}
              let _ ← Endpoint.writeAnchor r
              pure ()
            else do pure ())
          pure a.2) v Q E ∧ E v ∧ E ((Part.store r).restore w v))
        (fun v => E ((Part.store r).restore w v)) := by
      refine sat_bind (sat_ite (fun h => by cases h) fun _ => sat_pure _ (sat_pure _ ⟨?_,?_,back0⟩))
      · rw [same e]
        exact sat_bind (sat_ite (fun h => by cases h) fun _ => sat_pure _ (sat_pure _ (q.1 e)))
      · rw [same e]; exact back
    have loud : Sat (do
        let () ← (if true then do
            let t ← attr r Handle.mark
            let _ ← Sql.setMark r (t + 1)
            pure ()
          else do pure ())
        pure (true,a)) v (fun a v => Sat (do
          let () ← (if a.1 then do
              setAttr r fun h => {h with mark := h.mark + 1}
              let _ ← Endpoint.writeAnchor r
              pure ()
            else do pure ())
          pure a.2) v Q E ∧ E v ∧ E ((Part.store r).restore w v))
        (fun v => E ((Part.store r).restore w v)) := by
      refine sat_bind (sat_ite (fun _ => ?_) fun h => absurd rfl h)
      refine sat_bind (sat_attr _ _ ?_)
      unfold Sql.setMark
      refine sat_bind (sat_exec _ _ ?_ back0)
      intro t0 _ t' ht0 eq
      cases ht.symm.trans ht0
      cases eq
      have eq1 : ({v with store := put v.store r (some {t with mark := (v.handle r).mark + 1})} : World)
          = commit1 u r t := by
        rw [← uh]
        conv => lhs; rw [vt]
        simp [commit1]
      rw [eq1]
      refine sat_pure _ (sat_pure _ ⟨?_,q.2.1,?_⟩)
      · refine sat_bind (sat_ite (fun _ => ?_) fun h => absurd rfl h)
        refine sat_bind (sat_setAttr _ _ ?_)
        show Sat _ (commit2 u r t) _ _
        unfold Endpoint.writeAnchor
        let wr : World → World := fun w =>
          {w with anchor := put w.anchor r (some ((w.handle r).identity,(w.handle r).mark))}
        have eq3 : wr (commit2 u r t) = commit3 u r t := by simp [wr,commit2,commit3,commit1]
        refine sat_bind (sat_bind (sat_replace wr ?_ q.2.2.1 ?_))
        · rw [eq3]; exact sat_pure _ (sat_pure _ (sat_pure _ q.2.2.2.2))
        · rw [eq3]; exact q.2.2.2.1
      · rw [again]; exact back
    by_cases e : t = s
    · rw [e]
      refine sat_ite (fun _ => sat_choice fun b => ?_) fun h => absurd rfl h
      cases b
      · exact quiet e
      · exact loud
    · exact sat_ite (fun h => absurd h e) fun _ => sat_pure _ loud
  have gen : s.generation = (w.handle r).generation := by simpa using hg
  refine sat_bind (sat_ite (fun _ => sat_pure _ ?_) fun hm => ?_)
  · exact sat_ite (fun _ => sat_raise here) fun h => absurd rfl h
  have mk : s.mark = (w.handle r).mark := by simpa using hm
  unfold Endpoint.anchored readMark
  refine sat_bind (sat_find _ ?_ here)
  intro n hn
  refine sat_bind (sat_attr _ _ (sat_pure _ (sat_ite (fun _ => sat_raise here) fun h => ?_)))
  have eq : n = (w.handle r).mark := by simpa using h
  refine go ⟨hs,gen,mk,?_⟩
  cases ha : w.anchor r with
  | none => simp [ha] at hn
  | some p =>
    obtain ⟨i,k⟩ := p
    simp only [ha] at hn
    by_cases hi : i = (w.handle r).identity
    · simp only [hi,ite_true,Option.some.injEq] at hn
      rw [hi,hn,eq]
    · simp [hi] at hn

/-- The same for a body that also changes process memory. -/
theorem sat_endpointH {r : Ref} {body : M α} (x : E w)
    (run : ∀ s, Fresh w r s → Sat body w (fun a v => OnlyH r w v ∧
      E (w.hands v.handle) ∧ ∀ t, v.store r = some t → let u := w.hands v.handle;
      (t = s → Q a u) ∧ E (commit1 u r t) ∧ E (commit2 u r t) ∧ E (commit3 u r t).lost ∧
        Q a (commit3 u r t)) (fun v => OnlyH r w v ∧ E (w.hands v.handle))) :
    Sat (Endpoint.step r body) w Q E := by
  refine sat_endpointG x fun s fr => (run s fr).mono ?_ fun v h => by rw [h.1.restore]; exact h.2
  rintro a v ⟨o,e,k⟩
  rw [o.restore]
  exact ⟨e,k⟩

/-- The same for a body that touches the store only. -/
theorem sat_endpoint {r : Ref} {body : M α} (loc : Local r body) (x : E w)
    (run : ∀ s, Fresh w r s → Sat body w (fun a v => ∀ t, v.store r = some t →
      (t = s → Q a w) ∧ E (commit1 w r t) ∧ E (commit2 w r t) ∧ E (commit3 w r t).lost ∧
        Q a (commit3 w r t)) Any) :
    Sat (Endpoint.step r body) w Q E := by
  have cast {v} (h : Only r w v) : v.handle = w.handle := by rw [h]
  have to {v} (h : Only r w v) : OnlyH r w v := by
    unfold OnlyH; rw [cast h]; exact h
  refine sat_endpointH x fun s fr => (Sat.both (loc.at w) (run s fr)).mono ?_ fun v h => ?_
  · rintro a v ⟨ho,h⟩
    rw [cast ho]
    exact ⟨to ho,x,h⟩
  · rw [cast h.1]
    exact ⟨to h.1,x⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
