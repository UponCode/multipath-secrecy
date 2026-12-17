import HostBase
import StreamMachine

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! Consequences for what the registered controller shows. -/

variable {C : Crypto} {s t : State}

def batchesOf (xs : List Shown) : List Batch := xs.filterMap fun | .batch b => some b | _ => none

/-- The ledger keys of one batch, given the low end of the reservation. -/
def cells (low : Nat) (b : Batch) : List Commit.Block := b.names.map fun n => (b.label - low,n)

theorem sublist_flatMap {α β : Type} (f : α → List β) {a b : List α} (h : a.Sublist b) :
    (a.flatMap f).Sublist (b.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons x _ ih => rw [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons x _ ih => rw [List.flatMap_cons,List.flatMap_cons]; exact (List.Sublist.refl _).append ih

theorem apply_facts {x y : SiteRow} {q : Commit.Request} (good : x.spent.Nodup)
    (h : siteApply x q = some y) : y.low = x.low ∧ y.high = x.high ∧
      (q.kind = 2 → y.spent = Commit.blocks q ++ x.spent ∧ (Commit.blocks q ++ x.spent).Nodup) ∧
      (q.kind ≠ 2 → y.spent = x.spent) := by
  unfold siteApply at h
  rw [Commit.transaction_exact _ _ (show (ledgerOf x).spent.Nodup from good)] at h
  by_cases p : Commit.permits (ledgerOf x) q = true
  · simp only [p,ite_true,Option.map_some,Option.some.injEq] at h
    subst h
    have c : Commit.commit (ledgerOf x) q = Commit.written (ledgerOf x) q := by simp [Commit.commit,p]
    refine ⟨rfl,rfl,fun k => ⟨?_,Commit.publish_unique _ _ k p⟩,fun k => ?_⟩
    · have := (Commit.committed _ _ k p).2
      rw [c] at this; exact this
    · have := Commit.unchanged (ledgerOf x) q k
      rw [c] at this; exact this
  · simp [p] at h

/-- A step that neither touches the site nor prepares a batch. -/
def Plain (s t : State) : Prop := t.site = s.site ∧
  (t.box = s.box ∨ ∀ b, t.box ≠ some (.batch b)) ∧
  ∀ b k, t.hold = some (b,k) → (∃ k', s.hold = some (b,k')) ∨ b.identifiers = keyIds b.label b.names

theorem step_kinds (h : Step C s t) : Plain s t ∨
    (∃ q x y, s.site = some x ∧ q.names = [] ∧ siteApply x q = some y ∧ t = {s with site := some y}) ∨
    (∃ q x y b, s.site = some x ∧ q.kind = 2 ∧ s.hold = some (b,true) ∧ q.names = b.names ∧
      q.point.epoch = s.epoch ∧ b.label = x.low + s.epoch ∧ b.label ≤ x.high ∧
      siteApply x q = some y ∧ t = {s with site := some y, hold := none, box := some (.batch b)}) := by
  cases h with
  | site q a b c => exact .inr (.inl ⟨q,_,_,a,b,c,rfl⟩)
  | spend q on a b c d e f g h => exact .inr (.inr ⟨q,_,_,_,a,b,c,d,e,f,g,h,rfl⟩)
  | issue on a u i o m k =>
    refine .inl ⟨rfl,.inl rfl,fun b k' e => .inr ?_⟩
    cases e; rfl
  | fetch on a u p held k =>
    refine .inl ⟨rfl,.inl rfl,fun b k' e => .inr ?_⟩
    cases e; rfl
  | mismatch => exact .inl ⟨rfl,.inl rfl,fun b k e => by cases e⟩
  | advance => exact .inl ⟨rfl,.inr (by simp),fun b k e => by cases e⟩
  | drop => exact .inl ⟨rfl,.inr (by simp),fun b k e => by cases e⟩
  | _ => first
    | exact .inl ⟨rfl,.inl rfl,fun b k e => .inl ⟨k,e⟩⟩
    | exact .inl ⟨rfl,.inr (by simp),fun b k e => .inl ⟨k,e⟩⟩

/-- The books of one pair: every batch that was shown or is ready to be shown has
its own spent rows at the site. -/
structure Books (label last : Nat) (xs : List Shown) (t : State) : Prop where
  site : ∀ x, t.site = some x → x.low = label ∧ x.high = last ∧ x.spent.Nodup
  hold : ∀ b k, t.hold = some (b,k) → b.identifiers = keyIds b.label b.names
  ids : ∀ b ∈ batchesOf (xs ++ t.box.toList), b.identifiers = keyIds b.label b.names ∧
    label ≤ b.label ∧ b.label ≤ last
  once : ((batchesOf (xs ++ t.box.toList)).flatMap (cells label)).Nodup
  rows : ∀ c ∈ (batchesOf (xs ++ t.box.toList)).flatMap (cells label),
    ∃ x, t.site = some x ∧ c ∈ x.spent

variable {label last : Nat} {xs : List Shown}

theorem batches_box (xs : List Shown) (b : Option Shown) (h : ∀ c, b ≠ some (.batch c)) :
    batchesOf (xs ++ b.toList) = batchesOf xs := by
  cases b with
  | none => simp
  | some y =>
    cases y with
    | batch c => exact absurd rfl (h c)
    | _ => simp [batchesOf]

theorem batches_sub (xs : List Shown) (b : Option Shown) :
    (batchesOf xs).Sublist (batchesOf (xs ++ b.toList)) := by
  unfold batchesOf; rw [List.filterMap_append]; exact List.sublist_append_left _ _

theorem Books.step (h : Books label last xs s) (k : Step C s t) : Books label last xs t := by
  have shrink : ∀ (l : List Batch), l.Sublist (batchesOf (xs ++ s.box.toList)) →
      (l.flatMap (cells label)).Nodup ∧ ∀ c ∈ l.flatMap (cells label), ∃ x, s.site = some x ∧ c ∈ x.spent := by
    intro l sub
    exact ⟨(sublist_flatMap _ sub).nodup h.once,fun c hc => h.rows c ((sublist_flatMap _ sub).subset hc)⟩
  rcases step_kinds k with ⟨e1,e2,e3⟩|⟨q,x,y,hx,nn,ap,rfl⟩|⟨q,x,y,b,hx,kind,held,names,epoch,lab,range,ap,rfl⟩
  · have hold' : ∀ b k, t.hold = some (b,k) → b.identifiers = keyIds b.label b.names := fun b k e =>
      (e3 b k e).elim (fun ⟨k',e'⟩ => h.hold b k' e') id
    rcases e2 with e2|e2
    · exact ⟨by rw [e1]; exact h.site,hold',by rw [e2]; exact h.ids,by rw [e2]; exact h.once,
        by rw [e1,e2]; exact h.rows⟩
    · have be := batches_box xs t.box e2
      have sh := shrink (batchesOf xs) (batches_sub xs s.box)
      refine ⟨by rw [e1]; exact h.site,hold',?_,by rw [be]; exact sh.1,by rw [be,e1]; exact sh.2⟩
      rw [be]
      exact fun b hb => h.ids b ((batches_sub xs s.box).subset hb)
  · obtain ⟨a1,a2,a3⟩ := h.site x hx
    obtain ⟨b1,b2,b3,b4⟩ := apply_facts a3 ap
    have spent : y.spent = x.spent := by
      by_cases c : q.kind = 2
      · rw [(b3 c).1]; simp [Commit.blocks,nn]
      · exact b4 c
    refine ⟨fun z hz => ?_,h.hold,h.ids,h.once,fun c hc => ?_⟩
    · cases hz; exact ⟨b1.trans a1,b2.trans a2,by rw [spent]; exact a3⟩
    · obtain ⟨z,hz,m⟩ := h.rows c hc
      cases hx.symm.trans hz
      exact ⟨y,rfl,by rw [spent]; exact m⟩
  · obtain ⟨a1,a2,a3⟩ := h.site x hx
    obtain ⟨b1,b2,b3,_⟩ := apply_facts a3 ap
    obtain ⟨c1,c2⟩ := b3 kind
    have sh := shrink (batchesOf xs) (batches_sub xs s.box)
    have all : batchesOf (xs ++ (some (Shown.batch b)).toList) = batchesOf xs ++ [b] := by
      simp [batchesOf]
    have cell : cells label b = Commit.blocks q := by
      unfold cells Commit.blocks
      rw [names,epoch,lab,a1,Nat.add_sub_cancel_left]
    have parts := List.nodup_append.mp c2
    refine ⟨fun z hz => ?_,(fun _ _ e => by cases e),?_,?_,?_⟩
    · cases hz; exact ⟨b1.trans a1,b2.trans a2,by rw [c1]; exact c2⟩
    · show ∀ c ∈ batchesOf (xs ++ (some (Shown.batch b)).toList), _
      rw [all]
      intro c hc
      rcases List.mem_append.mp hc with hc|hc
      · exact h.ids c ((batches_sub xs s.box).subset hc)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        subst hc
        exact ⟨h.hold c true held,by omega,by omega⟩
    · show ((batchesOf (xs ++ (some (Shown.batch b)).toList)).flatMap (cells label)).Nodup
      rw [all,List.flatMap_append,List.nodup_append]
      refine ⟨sh.1,by simpa [cell] using parts.1,fun c hc d hd e => ?_⟩
      subst e
      obtain ⟨z,hz,m⟩ := sh.2 c hc
      cases hx.symm.trans hz
      exact parts.2.2 c (by simpa [cell] using hd) c m rfl
    · show ∀ c ∈ (batchesOf (xs ++ (some (Shown.batch b)).toList)).flatMap (cells label), _
      rw [all,List.flatMap_append]
      intro c hc
      refine ⟨y,rfl,?_⟩
      rw [c1]
      rcases List.mem_append.mp hc with hc|hc
      · obtain ⟨z,hz,m⟩ := sh.2 c hc
        cases hx.symm.trans hz
        exact List.mem_append_right _ m
      · exact List.mem_append_left _ (by simpa [cell] using hc)

theorem Books.history (h : Books label last [] s) (k : History C s xs t) : Books label last xs t := by
  induction k with
  | refl => exact h
  | step _ k ih => exact ih.step k
  | @show_ xs t x _ k ih =>
    have e : xs ++ [x] ++ (none : Option Shown).toList = xs ++ t.box.toList := by rw [k]; simp
    exact ⟨ih.site,ih.hold,by show ∀ b ∈ batchesOf (xs ++ [x] ++ (none : Option Shown).toList), _; rw [e]; exact ih.ids,
      by show ((batchesOf (xs ++ [x] ++ (none : Option Shown).toList)).flatMap _).Nodup; rw [e]; exact ih.once,
      by show ∀ c ∈ (batchesOf (xs ++ [x] ++ (none : Option Shown).toList)).flatMap _, _; rw [e]; exact ih.rows⟩

/-- All identifiers that applications ever received are different, across
epochs, restarts, lost processes and refused or repeated commands. Each label
lies in the reserved interval. -/
theorem shown_once {limit starts sessions : Nat} {s0 : State}
    (init : Initial label limit starts sessions s0) (h : History C s0 xs t) :
    ((batchesOf xs).flatMap (·.identifiers)).Nodup ∧
    ∀ b ∈ batchesOf xs, label ≤ b.label ∧ b.label ≤ label + sessions - 1 := by
  have b0 : Books label (label + sessions - 1) [] s0 := by
    refine ⟨fun x hx => ?_,fun b k e => ?_,?_,?_,?_⟩
    · obtain ⟨a,b,c,_⟩ := init.site x hx; exact ⟨a,b,by rw [c]; exact List.nodup_nil⟩
    · rw [init.hold] at e; cases e
    all_goals rw [init.box]; simp [batchesOf]
  have k := b0.history h
  have sub := batches_sub xs t.box
  have ids : ∀ l : List Batch, (∀ b ∈ l, b.identifiers = keyIds b.label b.names ∧ label ≤ b.label ∧
      b.label ≤ label + sessions - 1) →
      l.flatMap (·.identifiers) = Returns.ids label 32 (l.flatMap (cells label)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro hb
      obtain ⟨e,lo,_⟩ := hb b (by simp)
      rw [List.flatMap_cons,List.flatMap_cons,ih fun c hc => hb c (by simp [hc]),e]
      unfold Returns.ids
      rw [List.flatMap_append]
      congr 1
      unfold keyIds cells Returns.slots
      rw [List.flatMap_map]
      simp only [Nat.add_sub_cancel' lo]
  refine ⟨?_,fun b hb => (k.ids b (sub.subset hb)).2⟩
  rw [ids _ fun b hb => k.ids b (sub.subset hb)]
  exact Returns.ids_unique _ _ _ ((sublist_flatMap _ sub).nodup k.once)

/-- The same for the running program. -/
theorem program_shows_once (client purpose label limit starts sessions : Nat) (e : Env)
    (cs : List (Command × Env)) :
    let shown := ((provisioned client purpose label limit starts sessions e).history C cs).2
    ((batchesOf shown).flatMap (·.identifiers)).Nodup := by
  obtain ⟨s0,t,a,b,_⟩ := every_history C client purpose label limit starts sessions e cs
  exact (shown_once a b).1

-- Stop
/-- After a durable local stop only the acknowledgement of a retirement is shown. -/
theorem stopped_step (off : s.off = true) (h : Step C s t) : t.off = true ∧
    (t.box = s.box ∨ t.box = none ∨ t.box = some (.settled true)) := by
  cases h with
  | stop => exact ⟨rfl,.inl rfl⟩
  | retired => exact ⟨off,.inr (.inr rfl)⟩
  | site => exact ⟨off,.inl rfl⟩
  | drop => exact ⟨off,.inr (.inl rfl)⟩
  | _ => simp_all

theorem stopped_history (off : s.off = true) (clear : s.box = none) (h : History C s xs t) :
    (∀ x ∈ xs, x = .settled true) ∧ t.off = true ∧ (t.box = none ∨ t.box = some (.settled true)) := by
  induction h with
  | refl => exact ⟨by simp,off,.inl clear⟩
  | step _ k ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨d,e⟩ := stopped_step b k
    exact ⟨a,d,by rcases e with e|e|e <;> simp_all⟩
  | show_ _ k ih =>
    obtain ⟨a,b,c⟩ := ih
    refine ⟨fun x hx => ?_,b,.inl rfl⟩
    rcases List.mem_append.mp hx with hx|hx
    · exact a x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      subst hx
      rcases c with c|c
      · rw [k] at c; cases c
      · rw [k] at c; exact Option.some.inj c

/-- Once the policy file records the stop, no later history of commands, restarts
and failures shows frames, confirmations, documents, epochs or keys. -/
theorem program_stays_stopped (m : Process) {st : State} (h : Represents m st) {p : Policy}
    (hp : m.world.policy = some p) (off : p.revoked = true) (cs : List (Command × Env)) :
    ∀ x ∈ (m.history C cs).2, x = .settled true := by
  let s0 : State := {st with box := none}
  have r0 : Represents m s0 :=
    ⟨h.1.outer rfl rfl rfl rfl rfl rfl rfl h.1.site h.1.policy,h.2⟩
  obtain ⟨t,a,_⟩ := history_exact (C := C) m r0 cs
  exact (stopped_history (by rw [(r0.1.policy p hp).2]; exact off) rfl a).1

-- Values
/-- The batch with these keys stood whole in both devices of its epoch. -/
def Served (C : Crypto) (s0 : State) (b : Batch) : Prop :=
  ∃ ys zs u v a d, History C s0 ys u ∧ History C s0 zs v ∧
    u.dev u.alice = some a ∧ v.dev v.bob = some d ∧
    b = Spec.batch a b.names b.keys ∧ Spec.Keys a b.names b.keys ∧ Spec.Keys d b.names b.keys

def Offered (C : Crypto) (s0 : State) (b : Batch) : Prop :=
  ∃ ys u a, History C s0 ys u ∧ u.dev u.alice = some a ∧ b = Spec.batch a b.names b.keys ∧
    Spec.Keys a b.names b.keys

structure Sound (C : Crypto) (s0 : State) (xs : List Shown) (t : State) : Prop where
  half : ∀ b, t.hold = some (b,false) → Offered C s0 b
  full : ∀ b, t.hold = some (b,true) → Served C s0 b
  shown : ∀ b ∈ batchesOf (xs ++ t.box.toList), Served C s0 b

theorem Sound.step {s0 : State} (h : Sound C s0 xs s) (past : History C s0 xs s) (k : Step C s t) :
    Sound C s0 xs t := by
  have old : ∀ b ∈ batchesOf xs, Served C s0 b := fun b hb => h.shown b ((batches_sub xs s.box).subset hb)
  have other : ∀ o : Option Shown, (∀ b, o ≠ some (.batch b)) →
      ∀ b ∈ batchesOf (xs ++ o.toList), Served C s0 b := fun o ho => by
    rw [batches_box xs o ho]; exact old
  cases k with
  | @issue d ns keys on a u i o m k =>
    refine ⟨fun b e => ?_,(fun b e => by cases e),h.shown⟩
    cases e
    exact ⟨xs,_,d,past,a,rfl,k⟩
  | @fetch d ns keys on a u p held k =>
    refine ⟨(fun b e => by cases e),fun b e => ?_,h.shown⟩
    cases e
    obtain ⟨ys,v,c,h1,h2,h3,h4⟩ := h.half _ held
    exact ⟨ys,xs,v,_,c,d,h1,past,h2,a,h3,h4,k⟩
  | mismatch => exact ⟨(fun b e => by cases e),(fun b e => by cases e),h.shown⟩
  | spend q on a kind held n e l r c =>
    refine ⟨(fun b e => by cases e),(fun b e => by cases e),fun b hb => ?_⟩
    unfold batchesOf at hb
    rw [List.filterMap_append] at hb
    rcases List.mem_append.mp hb with hb|hb
    · exact old b hb
    · simp only [Option.toList,List.filterMap_cons,List.filterMap_nil,List.mem_cons,
        List.not_mem_nil,or_false] at hb
      subst hb
      exact h.full _ held
  | advance => exact ⟨(fun b e => by cases e),(fun b e => by cases e),other _ (by simp)⟩
  | drop => exact ⟨(fun b e => by cases e),(fun b e => by cases e),other _ (by simp)⟩
  | _ => first
    | exact ⟨h.half,h.full,h.shown⟩
    | exact ⟨h.half,h.full,other _ (by simp)⟩

theorem shown_served {limit starts sessions : Nat} {s0 : State}
    (init : Initial label limit starts sessions s0) (h : History C s0 xs t) : Sound C s0 xs t := by
  induction h with
  | refl =>
    refine ⟨fun b e => ?_,fun b e => ?_,?_⟩
    · rw [init.hold] at e; cases e
    · rw [init.hold] at e; cases e
    · rw [init.box]; simp [batchesOf]
  | step past k ih => exact ih.step past k
  | @show_ xs t x past k ih =>
    refine ⟨ih.half,ih.full,?_⟩
    have e : xs ++ [x] ++ (none : Option Shown).toList = xs ++ t.box.toList := by rw [k]; simp
    show ∀ b ∈ batchesOf (xs ++ [x] ++ (none : Option Shown).toList), _
    rw [e]; exact ih.shown

/-- Every batch an application ever received consists of the named blocks of
both devices, 32 keys of 32 bytes per block, in order and with equal bytes. -/
theorem program_keys (client purpose label limit starts sessions : Nat) (e : Env)
    (cs : List (Command × Env)) :
    ∃ s0, Initial label limit starts sessions s0 ∧
      ∀ b ∈ batchesOf ((provisioned client purpose label limit starts sessions e).history C cs).2,
        Served C s0 b := by
  obtain ⟨s0,t,a,b,_⟩ := every_history C client purpose label limit starts sessions e cs
  refine ⟨s0,a,fun c hc => (shown_served a b).shown c ?_⟩
  exact (batches_sub _ _).subset hc

/-- Equal blocks 8 to 10 give both successors the same label, keys and root masks. -/
theorem heirs_agree (a d : Device) (x y z : Bytes) (la : a.label = d.label) (de : a.depth = d.depth) :
    let p := Spec.heir C a x y z .alice
    let q := Spec.heir C d x y z .bob
    p.label = q.label ∧ p.depth = q.depth ∧ p.roundKey = q.roundKey ∧ p.dataKey = q.dataKey ∧
      p.masks = q.masks := by
  simp [Spec.heir,freshDevice,la,de]

-- The earlier automaton
/-- Names and remaining budgets of one epoch, as StreamMachine records them. -/
def oldPair (a b : Device) (live : Nat) : Machine.Pair where
  alice := ⟨a.startCap - a.starts,a.answerCap - a.answers,a.outstanding,live,
    ⟨Sql.names a.masks,Sql.names a.chunks⟩⟩
  bob := ⟨⟨b.floor,b.checkCap - b.checks⟩,⟨Sql.names b.masks,Sql.names b.chunks⟩⟩
  startCap := a.startCap
  managed := true

theorem names_without (t : Table) (i : Nat) (nd : (Sql.names t).Nodup) :
    Sql.names (Sql.without t i) = (Sql.names t).erase i := by
  rw [nd.erase_eq_filter]
  unfold Sql.names Sql.without dictPop
  rw [List.filter_map]
  congr 1

theorem value_mem (t : Table) (i : Nat) : (Sql.names t).contains i = (Sql.value t i).isSome := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    unfold Sql.names Sql.value dictGet at ih ⊢
    by_cases e : x.1 = i
    · simp [e]
    · simp only [List.map_cons,List.contains_cons,List.find?_cons,e,decide_false]
      rw [← ih]
      simp [Ne.symm e]

/-- One charged set at the receiver is one receiver command of the earlier
automaton, with its tag flag computed from the bytes. -/
theorem old_receive (a b : Device) (live i : Nat) (raw claimed : Bytes) (nd : (Sql.names b.masks).Nodup)
    (budget : b.checks < b.checkCap) :
    ∃ ok : Bool, oldPair a (Spec.receive C b i raw claimed).2 live =
      Machine.abstractStep (oldPair a b live) (.receive (.check i ok)) := by
  refine ⟨match Sql.value b.masks i with
    | none => false
    | some pad => decide (C.roundTag b.roundKey pad raw = claimed),?_⟩
  have left : b.checkCap - b.checks ≠ 0 := by omega
  have less : b.checkCap - (b.checks + 1) = b.checkCap - b.checks - 1 := by omega
  simp only [Machine.abstractStep,Machine.spec,Machine.masked,oldPair,value_mem]
  by_cases old : i ≤ b.floor
  · simp [Spec.receive,old,stepGate,left,Nat.not_lt_of_le old,less]
  have fresh : b.floor < i := Nat.lt_of_not_le old
  cases hm : Sql.value b.masks i with
  | none => simp [Spec.receive,old,hm,stepGate,left,less]
  | some pad =>
    by_cases ok : C.roundTag b.roundKey pad raw = claimed
    · simp [Spec.receive,old,hm,stepGate,left,less,ok,fresh,Machine.consume,Machine.grant,Spec.grant,
        Sql.names]
      exact names_without b.masks i nd
    · simp [Spec.receive,old,hm,stepGate,left,less,ok,fresh,Machine.consume,
        names_without b.masks i nd]

/-- One start is one start command of the earlier automaton. -/
theorem old_start (a b : Device) (live i : Nat) (pad sample : Bytes) (nd : (Sql.names a.masks).Nodup)
    (least : Spec.first a = some i) (hi : i < parentLimit) (cap : a.starts < a.startCap)
    (idle : a.outstanding = 0) (kept : min 4 a.starts ≤ Spec.reserved a) (budget : a.answers < a.answerCap) :
    oldPair (Spec.start C a i pad sample) b i = Machine.abstractStep (oldPair a b live) .start := by
  have low : (Sql.names a.masks).min? = some i := by
    unfold Spec.first at least
    rw [List.min?_eq_some_iff] at least ⊢
    obtain ⟨m,k⟩ := least
    rw [List.mem_filter] at m
    refine ⟨m.1,fun x hx => ?_⟩
    by_cases c : x < parentLimit
    · exact k x (List.mem_filter.mpr ⟨hx,by simpa using c⟩)
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt c))
  have due : a.startCap - (a.startCap - a.starts) = a.starts := by omega
  have res : (List.filter (fun i => decide (8 ≤ i) && decide (i < 12)) (Sql.names a.chunks)).length =
      Spec.reserved a := by
    unfold Spec.reserved
    congr 1
  have s0 : a.startCap - a.starts ≠ 0 := by omega
  have a0 : a.answerCap - a.answers ≠ 0 := by omega
  have pass : ¬ (a.outstanding ≠ 0 ∨ a.startCap - a.starts = 0 ∨ a.answerCap - a.answers = 0 ∨
      Spec.reserved a < min 4 a.starts) := by omega
  simp only [Machine.abstractStep,Machine.transition,Machine.beginSend,oldPair,due,res]
  rw [ite_eq_right pass,low]
  simp only [show i < 2^31 from hi,ite_true,Spec.start,Machine.consume,names_without a.masks i nd]
  rfl

/-- One confirmation is one answer of the earlier automaton. With a live send the
flag is computed from the bytes. Without one the answer only costs budget. -/
theorem old_finish (a b : Device) (live : Option Material) (i n : Nat) (echo : Bytes) (pos : i ≠ 0)
    (link : live.isSome = true ↔ n = i) (budget : a.answers < a.answerCap) :
    ∃ ok : Bool, oldPair (Spec.finish a live i echo).2 b (if live.isSome then 0 else n) =
      Machine.abstractStep (oldPair a b n) (.finish i ok) := by
  refine ⟨live.any fun m => decide (echo = m.ack),?_⟩
  have left : a.answerCap - a.answers ≠ 0 := by omega
  have less : a.answerCap - (a.answers + 1) = a.answerCap - a.answers - 1 := by omega
  simp only [Machine.abstractStep,Machine.answerSpec,oldPair]
  cases live with
  | none =>
    have ne : n ≠ i := fun e => by have := link.mpr e; cases this
    simp [Spec.finish,left,less,ne]
  | some m =>
    have e : n = i := link.mp rfl
    subst e
    by_cases ok : echo = m.ack
    · simp [Spec.finish,left,less,ok,pos,Spec.grant,Machine.grant,Sql.names]
    · simp [Spec.finish,left,less,ok,pos]

theorem old_fence (a b : Device) (live i : Nat) :
    oldPair a {b with floor := max b.floor i} live =
      Machine.abstractStep (oldPair a b live) (.receive (.fence i)) := by
  simp [Machine.abstractStep,Machine.spec,Machine.masked,stepGate,oldPair]

theorem old_settle (a b : Device) (live : Nat) :
    oldPair {a with outstanding := 0} b 0 = Machine.abstractStep (oldPair a b live) .settled := rfl

/-- Taking a block for an application has no counterpart in the earlier command
alphabet: it keeps every credited name for ever. This is why the specification
extends that automaton instead of mapping onto it. -/
theorem old_keeps_credit (p : Machine.Pair) (cs : List Machine.Command) (i : Nat)
    (h : i ∈ p.alice.pool.credits) : i ∈ (cs.foldl Machine.abstractStep p).alice.pool.credits := by
  induction cs generalizing p with
  | nil => exact h
  | cons c cs ih =>
    refine ih _ ?_
    cases c with
    | start =>
      simp only [Machine.abstractStep,Machine.transition,Machine.beginSend]
      repeat' split
      all_goals exact h
    | finish j ok =>
      simp only [Machine.abstractStep,Machine.answerSpec]
      repeat' split
      all_goals first | exact h | exact List.mem_cons_of_mem _ h
    | restartAlice =>
      simp only [Machine.abstractStep,Machine.transition,Machine.reopen]
      split <;> exact h
    | _ => exact h

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
