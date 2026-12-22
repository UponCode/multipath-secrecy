import HostSizes
import Python.SourceRun
import Fixture.NStep0
set_option autoImplicit false

/-!
What the widths of `HostSizes.lean` give at the places where CPython looks at a width and the
translation does not, and where a hand-written leaf reads with a default (`getD`).

* `Sized.*_len`: the widths of one row of a world with `Sized`.
* `takeChunk_run`, `whole_run`, `named_chunks`: the blocks that `take_over`, `hand_over` and
  `_local_batch` (`release`) read have 1040 bytes; the blocks 8, 9 and 10 exist after the test of
  `take_over`, so the default of `x.getD []` is never read.
* `two_routes`: after the test of `receive_round` on the number of frames there are two routes, so the
  default of `routes.getD` is never read.
* `history_opening`: the opening row has the parts that `receipt_tags` needs, and 1 to 8 checks left.
* `history_fresh_keys`: an opened handle that still matches its store holds the keys of that store.
* `source_history_sized`, `online_sized`: the same widths at the end of every history of the source
  program (`Python.SourceRun`).
* `fixture_sized`, `fixture_running`: worlds in which the statements speak about rows that are there.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! One row of a world. -/
namespace Sized
variable {C : Crypto} {w : World} {r : Ref} {s : Store}

theorem chunk_len (h : Sized C w) (hs : w.store r = some s) {i : Nat} {x : Bytes}
    (e : Sql.value s.dev.chunks i = some x) : x.length = 1040 := value_sized (h.store r s hs).dev.chunks e

theorem mask_len (h : Sized C w) (hs : w.store r = some s) {i : Nat} {x : Bytes}
    (e : Sql.value s.dev.masks i = some x) : x.length = 16 := value_sized (h.store r s hs).dev.masks e

/-- The keys in the store: `Endpoint.__init__` refuses other widths. -/
theorem keys_len (h : Sized C w) (hs : w.store r = some s) :
    s.dev.roundKey.length = 1104 ∧ s.dev.dataKey.length = 1040 :=
  ⟨(h.store r s hs).dev.roundKey,(h.store r s hs).dev.dataKey⟩

/-- The keys in an opened handle: `ToeplitzHash` was built from them. -/
theorem handle_len (h : Sized C w) (k : (w.handle r).identity ≠ 0) :
    (w.handle r).roundKey.length = 1104 ∧ (w.handle r).dataKey.length = 1040 :=
  (h.handle r).keys.elim id fun x => absurd x.1 k

/-- The recovery row `i` of Alice: two frames of 1108 bytes that begin with the name of the row, as
`Endpoint.__init__` tests, and `8 ≤ i ≤ 11`. -/
theorem frames_len (h : Sized C w) (hs : w.store r = some s) (al : r.role = .alice) {i : Nat}
    {x y : Bytes} (e : (i,x,y) ∈ s.dev.recovery) : 8 ≤ i ∧ i < 12 ∧ x.length = 1108 ∧ y.length = 1108 ∧
      x.take 4 = word i ∧ y.take 4 = word i := by
  have k := (h.store r s hs).dev.recovery _ e
  rw [al] at k
  exact ⟨k.1,k.2.1,k.2.2.2.1,k.2.2.2.2.1,k.2.2.1,k.2.2.2.2.2⟩

/-- The recovery row `i` of Bob: his answer of 20 bytes, and an empty second field. -/
theorem answer_len (h : Sized C w) (hs : w.store r = some s) (bo : r.role = .bob) {i : Nat}
    {x y : Bytes} (e : (i,x,y) ∈ s.dev.recovery) :
    8 ≤ i ∧ i < 12 ∧ x.length = 20 ∧ x.take 4 = word i ∧ y = [] := by
  have k := (h.store r s hs).dev.recovery _ e
  rw [bo] at k
  exact ⟨k.1,k.2.1,k.2.2.2.1,k.2.2.1,k.2.2.2.2⟩

/-- A pending send of a handle. -/
theorem pending_len (h : Sized C w) {i : Nat} {m : Material}
    (e : dictGet (w.handle r).pending i = some m) : MaterialSized m := (h.handle r).pending _ (dictGet_mem e)

/-- The opening row: a Toeplitz key for parts of 720 bytes, four masks of 16 bytes, at most 8 checks. -/
theorem opening_len (h : Sized C w) (sh : Shapes C) (hs : w.store r = some s) {o : Opening}
    (e : s.dev.opening = some o) : o.key.length = 736 ∧ o.masks.length = 64 ∧ o.left ≤ 8 :=
  have k := (h.store r s hs).dev
  ⟨(k.opening sh o e).1,(k.opening sh o e).2,k.tries o e⟩

/-- The recorded document: a ticket of 1044 bytes for the issuer, a receipt of 64 for the taker. -/
theorem document_len (h : Sized C w) (sh : Shapes C) (hs : w.store r = some s) {k : Handover}
    (e : s.dev.record = some k) : k.document.length = if k.issuer then 1044 else 64 :=
  (h.store r s hs).dev.record sh k e

/-- The secret that `_held_secret` puts together: `receipt_parts` asks for 2272 bytes. -/
theorem secret_len (h : Sized C w) (hs : w.store r = some s) {x : Bytes}
    (e : Spec.secretOf s.dev = some x) : x.length = 2272 := by
  have k := (h.store r s hs).dev
  unfold Spec.secretOf at e
  split at e
  · rename_i eight
    cases e
    have wide : ∀ y ∈ Spec.roots s.dev, y.length = 16 := by
      intro y hy
      obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hy
      exact value_sized k.masks hi
    have all : ∀ ys : List Bytes, (∀ y ∈ ys, y.length = 16) → ys.flatten.length = 16 * ys.length := by
      intro ys
      induction ys with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro g
        have a := g y (List.mem_cons_self ..)
        have b := ih fun z hz => g z (List.mem_cons_of_mem _ hz)
        simp only [List.flatten_cons,List.length_append,a,b,List.length_cons]
        omega
    have f := all _ wide
    rw [eight] at f
    simp only [List.length_append,k.dataKey,k.roundKey,f]
  · cases e

/-- A run from a world with `Sized` ends in one, whatever its outcome is. -/
theorem run (h : Sized C w) {α : Type} {m : M α} (k : Keeps C none m) (e : Env) : Sized C (m e w).2.2 := by
  have z := k.at_ h (fun _ e => by cases e) e
  revert z
  rcases m e w with ⟨a,e',v⟩
  cases a <;> intro z
  · exact z.1
  · exact z
  · exact z

/-- What a completed run returns. -/
theorem value (h : Sized C w) {α : Type} {P : α → Prop} {m : M α} (k : Yields C none m P)
    {e e' : Env} {v : World} {a : α} (hr : m e w = (.ok a,e',v)) : Sized C v ∧ P a := by
  have z := k.at_ h (fun _ e => by cases e) e
  rw [hr] at z
  exact ⟨z.1,z.2.2⟩

end Sized

section Reads
variable {C : Crypto} {w v : World} {e e' : Env}

/-- The block that `take_over` takes to check a ticket and that `_local_batch` (`release`) cuts into
keys has 1040 bytes: `_ticket` does not raise, and the test on the width in `_local_batch` passes. -/
theorem takeChunk_run (h : Sized C w) {r : Ref} {i : Nat} {p : Purpose} {x : Bytes}
    (run : Endpoint.takeChunk r i p e w = (.ok (some x),e',v)) : x.length = 1040 :=
  (h.value (Sizes.takeChunk_width r i p) run).2 x rfl

/-- The rows that `hand_over` reads: all blocks have 1040 bytes, the carrying one too, and the pads of the
first three have the 3072 bytes that `receipt_cut` asks for. -/
theorem whole_run (h : Sized C w) {r : Ref} {rows : List (Nat × Bytes)}
    (run : Sql.ask r Sql.whole e w = (.ok rows,e',v)) :
    (∀ x ∈ rows, x.2.length = 1040) ∧ (∀ c key, rows[3]? = some (c,key) → key.length = 1040) ∧
      (3 ≤ rows.length → ((rows.take 3).map fun x => x.2.take 1024).flatten.length = 3072) := by
  have k := (h.value (Yields.ask r Sql.whole (P := fun rows => ∀ x ∈ rows, x.2.length = 1040)
    fun _ d => whole_sized d.chunks) run).2
  refine ⟨k,fun c key x => k _ (List.mem_of_getElem? x),fun many => ?_⟩
  have z := pads_length ((rows.take 3).map (·.2)) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact k y (List.mem_of_mem_take hy))
  rw [List.map_map,List.length_map,List.length_take,Nat.min_eq_left many] at z
  exact z

/-- `take_over` after its test on the rows of the names 8, 9 and 10: all three rows are there with 1040
bytes, and the pads are the same whatever the default `d` for a missing row is. -/
theorem named_chunks (h : Sized C w) {r : Ref} {chunks : List (Option Bytes)}
    (run : mapEach (Sql.chunk r) [8,9,10] e w = (.ok chunks,e',v))
    (all : chunks.any Option.isNone = false) :
    v = w ∧ ∃ s x y z, w.store r = some s ∧ Sql.value s.dev.chunks 8 = some x ∧
      Sql.value s.dev.chunks 9 = some y ∧ Sql.value s.dev.chunks 10 = some z ∧
      chunks = [some x,some y,some z] ∧ x.length = 1040 ∧ y.length = 1040 ∧ z.length = 1040 ∧
      (∀ d : Bytes, (chunks.map fun q => (q.getD d).take 1024).flatten = Spec.pads x y z) ∧
      (Spec.pads x y z).length = 3072 := by
  have k : Sat (mapEach (Sql.chunk r) [8,9,10]) w (fun cs u => u = w ∧ ∃ s, w.store r = some s ∧
      cs = [Sql.value s.dev.chunks 8,Sql.value s.dev.chunks 9,Sql.value s.dev.chunks 10]) Any := by
    unfold mapEach mapEach mapEach mapEach Sql.chunk
    refine sat_bind (sat_ask _ _ (fun s hs => ?_) trivial)
    refine sat_bind (sat_bind (sat_ask _ _ (fun t ht => ?_) trivial))
    cases hs.symm.trans ht
    refine sat_bind (sat_bind (sat_ask _ _ (fun t ht => ?_) trivial))
    cases hs.symm.trans ht
    exact sat_bind (sat_pure _ (sat_pure _ (sat_pure _ (sat_pure _ ⟨rfl,s,hs,rfl⟩))))
  have z := k e
  rw [run] at z
  obtain ⟨same,s,hs,rfl⟩ := z
  refine ⟨same,s,?_⟩
  cases a : Sql.value s.dev.chunks 8 with
  | none => rw [a] at all; cases all
  | some x =>
  cases b : Sql.value s.dev.chunks 9 with
  | none => rw [a,b] at all; cases all
  | some y =>
  cases c : Sql.value s.dev.chunks 10 with
  | none => rw [a,b,c] at all; cases all
  | some z =>
  have la := h.chunk_len hs a
  have lb := h.chunk_len hs b
  have lc := h.chunk_len hs c
  refine ⟨x,y,z,hs,rfl,rfl,rfl,rfl,la,lb,lc,fun d => ?_,?_⟩
  · simp only [List.map_cons,List.map_nil,Option.getD_some,List.flatten_cons,List.flatten_nil,
      List.append_nil,Spec.pads,List.append_assoc]
  · simp only [Spec.pads,List.length_append,List.length_take,la,lb,lc]
    rfl

/-- `receive_round` after its test on the number of frames: there are two routes, each with a payload of
1104 bytes, and neither read of `routes` takes its default, before or after the payloads are cut to the
1088 bytes of the round value. No condition on the world. -/
theorem two_routes {frames : List Bytes} {routes : List (Nat × Bytes)} (two : frames.length = 2)
    (run : mapEach (fun route => parseFrame route 1104) frames e w = (.ok routes,e',v)) :
    v = w ∧ ∃ a b, routes = [a,b] ∧ a.2.length = 1104 ∧ b.2.length = 1104 ∧ 8 ≤ a.1 ∧ 8 ≤ b.1 ∧
      (∀ d, routes.getD 0 d = a ∧ routes.getD 1 d = b) ∧
      (slice a.2 0 1088).length = 1088 ∧ (slice b.2 0 1088).length = 1088 ∧
      ∀ d, (routes.map fun x => (x.1,slice x.2 0 1088)).getD 0 d = (a.1,slice a.2 0 1088) ∧
        (routes.map fun x => (x.1,slice x.2 0 1088)).getD 1 d = (b.1,slice b.2 0 1088) := by
  have one : ∀ (x : Bytes) (Q : Nat × Bytes → World → Prop) (u : World),
      (∀ a : Nat × Bytes, a.2.length = 1104 → 8 ≤ a.1 → Q a u) → Sat (parseFrame x 1104) u Q Any := by
    intro x Q u g
    unfold parseFrame
    refine sat_ite (fun _ => sat_raise trivial) fun len => ?_
    have len : x.length = 4 + 1104 := by simpa using len
    dsimp only
    refine sat_ite (fun _ => sat_raise trivial) fun lo => sat_pure _ (g _ ?_ (by simpa using lo))
    simp only [List.length_drop,len]
  obtain ⟨x,y,rfl⟩ : ∃ x y, frames = [x,y] := by
    match frames, two with
    | [x,y], _ => exact ⟨x,y,rfl⟩
  have k : Sat (mapEach (fun route => parseFrame route 1104) [x,y]) w (fun cs u => u = w ∧ ∃ a b,
      cs = [a,b] ∧ a.2.length = 1104 ∧ b.2.length = 1104 ∧ 8 ≤ a.1 ∧ 8 ≤ b.1) Any := by
    unfold mapEach mapEach mapEach
    refine sat_bind (one x _ w fun a la na => sat_bind (sat_bind (one y _ w fun b lb nb => ?_)))
    exact sat_bind (sat_pure _ (sat_pure _ (sat_pure _ ⟨rfl,a,b,rfl,la,lb,na,nb⟩)))
  have z := k e
  rw [run] at z
  obtain ⟨same,a,b,rfl,la,lb,na,nb⟩ := z
  exact ⟨same,a,b,rfl,la,lb,na,nb,fun _ => ⟨rfl,rfl⟩,slice_length _ _ _ (by omega),
    slice_length _ _ _ (by omega),fun _ => ⟨rfl,rfl⟩⟩

end Reads

/-! Histories. -/

/-- After any list of commands a handle that is opened and matches its store (`Fresh`) holds the two keys
that are in the store. For a handle that no longer matches, `Sized` still gives the widths. -/
theorem history_fresh_keys (C : Crypto) (client purpose label limit starts sessions : Nat) (e : Env)
    (cs : List (Command × Env)) (r : Ref) (s : Store) :
    let w := ((provisioned client purpose label limit starts sessions e).history C cs).1.world
    (w.handle r).identity ≠ 0 → Fresh w r s →
      (w.handle r).roundKey = s.dev.roundKey ∧ (w.handle r).dataKey = s.dev.dataKey := by
  intro w id f
  obtain ⟨_,_,_,_,rep⟩ := every_history C client purpose label limit starts sessions e cs
  exact ⟨(rep.1.cached r s id f).roundKey,(rep.1.cached r s id f).dataKey⟩

/-- After any list of commands an opening row is as `open_with_receipt` and `receipt_tags` need it: a
Toeplitz key of 736 bytes, four masks of 16, and between 1 and 8 checks left. -/
theorem history_opening (client purpose label limit starts sessions : Nat) (e : Env)
    (cs : List (Command × Env)) (r : Ref) (s : Store) (o : Opening) :
    let C := _root_.profile6
    ((provisioned client purpose label limit starts sessions e).history C cs).1.world.store r = some s →
      s.dev.opening = some o → o.key.length = 736 ∧ o.masks.length = 64 ∧ 1 ≤ o.left ∧ o.left ≤ 8 := by
  intro C hs ho
  have a := (history_sized C client purpose label limit starts sessions e cs).opening_len profile6_shapes hs ho
  exact ⟨a.1,a.2.1,((history_world_bounded C client purpose label limit starts sessions e cs).1 r s hs).2.2 o ho,
    a.2.2⟩

/-- The byte functions of the game, written with the matrix form of the hash, have the same widths. -/
theorem mathematical_shapes : Shapes Execution.mathematical := Execution.crypto_eq ▸ profile6_shapes

namespace Py.SourceRun
open Py Py.Program Py.SourceBindings Execution
variable [Stop]
variable (v root registry : Val) (C : Crypto) (n : Nat)

omit [Stop] in
theorem trace_sized (b : Boot) (cs : List Call) : Sized C (trace C b.process cs).1.world := by
  have s := history_sized C b.client b.purpose b.label b.limit b.starts b.sessions b.env cs
  change Sized C (b.process.history C cs).1.world at s
  rw [trace_history C b.process cs] at s
  exact s

/-- The widths at the end of every history of the source program, from the pair that it provisions. -/
theorem source_history_sized (b : Boot) (hr : registry ≠ .none) (hp : 1 ≤ b.label + b.sessions)
    (cs : List Call) {z : Process} {ys : List (Option Shown)}
    (h : history (sourceProgram C (n+7)).1 v root registry
      (boot (sourceProgram C (n+7)).1 root registry b) cs = some (z,ys)) : Sized C z.world := by
  rw [history_eq,boot_eq,Joined.boot_eq C n root registry b hr hp] at h
  have k : Joined.history C n v root registry b.process cs = some (trace C b.process cs) :=
    Joined.history_eq C n v root registry b cs []
  have t := trace_sized C b cs
  rw [Option.some.inj (k.symm.trans h)] at t
  exact t

/-- The same for the run of profile 6 that a caller `p` drives by what was shown so far. -/
theorem online_sized (p : Peer) (b : Boot) (hr : registry ≠ .none) (hp : 1 ≤ b.label + b.sessions)
    (ws : List (List Bytes)) {z : Process} {xs : List (Option Shown)}
    (h : online v root registry n p b ws = some (z,xs)) : Sized _root_.profile6 z.world := by
  rw [online_eq,Joined.online_eq n v root registry p b hr hp] at h
  have k := trace_sized _root_.profile6 b (p.script _root_.profile6 ws b.process [])
  change Sized _root_.profile6 (actual b p ws).1.world at k
  rw [Option.some.inj h] at k
  exact k

end Py.SourceRun

/-! The statements are not empty. -/

/-- A device with a short key does not have the widths. -/
example (C : Crypto) (role : Role) (d : Device) : ¬ DeviceSized C role {d with dataKey := []} :=
  fun h => by cases h.dataKey

/-- Neither does a device that holds a block of 1024 bytes, the length without its last 16. -/
example (C : Crypto) (role : Role) (d : Device) :
    ¬ DeviceSized C role {d with chunks := [(12,List.replicate 1024 0)]} := fun h => by
  have k := h.chunks _ (List.mem_cons_self ..)
  rw [List.length_replicate] at k
  cases k

section Fixture
open Execution Fix

/-- The provisioned pair of the fixture, with any session cap below `2^63` and any seed of 2272 bytes:
both stores are in place, each with its eight root masks, and the world has the widths. -/
theorem fixture_sized (cap : Nat) (seed : Bytes) (len : seed.length = 2272) (h1 : 1 ≤ cap)
    (h2 : cap < 2^63) :
    let p := Boot.process (Dispatch.withSeed (Dispatch.Fixture.bootN cap) seed)
    Sized _root_.profile6 p.world ∧ ∃ a b, p.world.store ⟨.alice,0⟩ = some a ∧
      p.world.store ⟨.bob,0⟩ = some b ∧ a.dev.masks.length = 8 ∧ b.dev.masks.length = 8 := by
  intro p
  refine ⟨provision_sized _ _ _ _ _ _ _ _,?_⟩
  have d := (boot_okN cap seed len h1 h2 2 (Nat.le_refl 2)).1
  exact ⟨_,_,d.2.2.2.2.1,d.2.2.2.2.2.1,rfl,rfl⟩

/-- Two commands later, after construction and one `start` with a sample of 2192 bytes: Alice's handle is
opened, it holds the pending send of the name 8, and her store has the recovery row of that name. -/
theorem fixture_running (cap : Nat) (seed x : Bytes) (len : seed.length = 2272) (lx : x.length = 2192)
    (h1 : 1 ≤ cap) (h2 : cap < 2^63) :
    let p := (Boot.process (Dispatch.withSeed (Dispatch.Fixture.bootN cap) seed)).history _root_.profile6
      [(.construct (.val 1),envAt 1 []),(.start (req 0 1),envAt 2 [x])]
    Sized _root_.profile6 p.1.world ∧ p.1.live = true ∧ (p.1.world.handle ⟨.alice,0⟩).identity ≠ 0 ∧
      (∃ m, dictGet (p.1.world.handle ⟨.alice,0⟩).pending 8 = some m) ∧
      ∃ s f g, p.1.world.store ⟨.alice,0⟩ = some s ∧ s.dev.recovery = [(8,f,g)] := by
  intro p
  refine ⟨process_sized _ (provision_sized _ _ _ _ _ _ _ _),?_⟩
  have fit : (21 * 0 + 23 : Nat) < 2^63 := by decide
  have boot := boot_okN cap seed len h1 h2 2 (Nat.le_refl 2)
  have one := gs0 cap 0 2 2 3 1 4 0 1 [] seed x x x x x x len lx lx lx lx lx lx _ fit (by decide) (by decide)
    (by decide) (by decide) boot.1 boot.2 boot.2
  have two := gs1 cap 0 2 2 3 1 4 0 1 [] seed x x x x x x len lx lx lx lx lx lx _ fit (by decide) (by decide)
    (by decide) one.1.2 one.2.1 one.2.2
  have d := two.1.2
  have live := d.1
  have store := d.2.2.2.2.1
  have handle := d.2.2.2.2.2.2.2.2.1
  refine ⟨live,?_,?_,_,_,_,store,rfl⟩
  · rw [show (p.1.world.handle ⟨.alice,0⟩) = _ from handle]
    exact (by decide : (2 : Nat) ≠ 0)
  · rw [show (p.1.world.handle ⟨.alice,0⟩) = _ from handle]
    exact ⟨_,rfl⟩

end Fixture

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
