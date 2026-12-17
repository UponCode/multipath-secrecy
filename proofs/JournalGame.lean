import HostGame
set_option autoImplicit false
set_option exponentiation.threshold 20000

/-!
# Journals and executions of the translated controller

The Toeplitz tag of the byte model equals the tag of profile 6 (`modelTag_eq`, `crypto_eq`).
A run of the translated controller is a journal of store actions (`Action`, `perform`,
`replay`). `Boot` and `Boot.process` start the controller from a boot record; `actual` and
`full_trace` describe an experiment with a peer that chooses the commands.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution
open HashBridge
open Retry.Receiver (toBytes ofBytes keyBits)
def modelTag (size : Nat) (k p v : Bytes) :=
  if k.length = size + 16 ∧ p.length = 16 ∧ v.length = size then
    octets (toBytes 16 (WC.tag (Toeplitz.hash 128 (keyBits (8*size+127) (unbytes k)))
      (ofBytes 128 (unbytes p)) (ofBytes (8*size) (unbytes v))))
  else _root_.toeplitz size k p v

theorem modelTag_eq (size : Nat) (bound : 8*size ≤ 16384) :
    modelTag size = _root_.toeplitz size := by
  funext k p v
  unfold modelTag
  split
  · rename_i h
    have e := tag_eq size (unbytes k) (unbytes p) (unbytes v)
      (by simpa [unbytes] using h.1) (by simpa [unbytes] using h.2.1)
      (by simpa [unbytes] using h.2.2) bound
    have inv' (b : Bytes) : octets (unbytes b) = b := by simp [unbytes,octets,Function.comp_def]
    rw [inv',inv',inv'] at e
    exact e.symm
  · rfl
def mathematical : Crypto where
  roundTag := modelTag 1088
  ticket := fun role dataKey old new names carrier key =>
    let text := padded 1024 (mark ++ [2,5,6,code role] ++ bigEndian 8 old ++ bigEndian 8 new ++
      [UInt8.ofNat names.length] ++ names.flatMap word)
    let cipher := xorBytes text (key.take 1024)
    word carrier ++ cipher ++ modelTag 1024 dataKey (key.drop 1024) cipher
  secret := fun p => p.take 2272
  receiptKey := fun p => slice p 2272 3008
  receiptMasks := fun p => p.drop 3008
  receipt := fun role key masks old new secret =>
    let text := padded 2880 (mark ++ [2,6,6,code role,code role.other] ++ bigEndian 8 old ++
      bigEndian 8 new ++ secret)
    (List.range 4).flatMap fun i =>
      modelTag 720 key (slice masks (16*i) (16*i+16)) (slice text (720*i) (720*i+720))

theorem crypto_eq : mathematical = _root_.profile6 := by
  unfold mathematical
  simp only [modelTag_eq 1088 (by decide),modelTag_eq 1024 (by decide),modelTag_eq 720 (by decide)]
  rfl

def bodyOf (x : Bytes) : B :=
  (ofBytes 8704 (unbytes (slice x 4 1092)),ofBytes 128 (unbytes (x.drop 1092)))
def routeBodies (x y : Bytes) : WC.Tape B 2 := .cons (bodyOf x) (.cons (bodyOf y) .nil)

theorem encode_back (x : Bytes) (n k : Nat) (h : x.length = k) (hk : n = 8*k) :
    bytes k (ofBytes n (unbytes x)) = x := by
  unfold bytes
  rw [Retry.Receiver.toBytes_ofBytes_of _ (by simpa [unbytes] using h) hk]
  simp [unbytes,octets,Function.comp_def]

theorem same_join {x y raw tag : Bytes} {i : Nat} (hi : i < 2^31)
    (h : Spec.join x y = some (i,raw,tag)) :
    HashBridge.join i (routeBodies x y) = some (i,raw,tag) := by
  unfold Spec.join at h
  split at h
  · rename_i lengths
    have len (z : Bytes) (hz : z.length = 1108) :
        bytes 1088 (bodyOf z).1 = slice z 4 1092 ∧ bytes 16 (bodyOf z).2 = z.drop 1092 := by
      exact ⟨encode_back _ _ _ (by simp [slice,hz]) rfl,
        encode_back _ _ _ (by simp [hz]) rfl⟩
    have a := len x lengths.1
    have b := len y lengths.2.1
    rw [routeBodies,HashBridge.join,frame_eq,frame_eq,Transfer.join_layout _ _ _ _ _
      (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _),
      Transfer.word_number i (by omega),a.1,a.2,b.1,b.2]
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    rw [h.2.1,h.2.2]
  · cases h

variable {s t : State}
def Shape (d : Device) : Prop :=
  d.roundKey.length = 1104 ∧ ∀ p ∈ d.masks, p.2.length = 16

def Bob (dev : Ref → Option Device) : Prop :=
  ∀ r d, r.role = .bob → dev r = some d → Shape d

def SafeSize (s : State) := Bob s.dev ∧ Bob s.ready

theorem fresh_shape (seed : Bytes) (size : seed.length = 2272)
    (a b c d e f : Nat) (role : Role) (o : Option Opening) :
    Shape (freshDevice seed a b c d e f role o) := by
  constructor
  · exact slice_length seed _ _ (by omega)
  · intro p hp
    simp only [freshDevice] at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have small := List.mem_range.mp (List.mem_reverse.mp hi)
    change (slice seed (2144+16*i) (2144+16*i+16)).length = 16
    rw [slice_length _ _ _ (by omega)]
    omega

theorem bob_initial {a b c d : Nat} (init : Initial a b c d s) : SafeSize s := by
  obtain ⟨seed,sz,base⟩ := init.dev
  constructor
  · intro r x _ hx
    rcases base r with nil | ⟨_,eq⟩
    · rw [nil] at hx; cases hx
    rw [hx] at eq
    cases eq
    exact fresh_shape seed sz _ _ _ _ _ _ _ _
  · intro r x _ hx; rw [init.ready] at hx; cases hx

theorem Bob.write {dev : Ref → Option Device} (h : Bob dev) (r : Ref) (d : Device)
    (good : r.role = .bob → Shape d) : Bob (put dev r (some d)) := by
  intro i x eq hx
  by_cases hi : i = r
  · subst i; rw [put_same] at hx; cases hx; exact good eq
  · exact h i x eq (by simpa [put,hi] using hx)

theorem Shape.filter {d : Device} (h : Shape d) (i : Nat) :
    Shape {d with masks := Sql.without d.masks i} :=
  ⟨h.1,fun p hp => h.2 p (List.mem_filter.mp hp).1⟩

theorem Shape.accept {d : Device} (h : Shape d) (i : Nat) (x y : Bytes) (sz : x.length = 1088) :
    Shape (Spec.receive mathematical d i x y).2 := by
  unfold Spec.receive
  split
  · exact h
  split
  · exact h
  split
  · refine ⟨h.1,?_⟩
    intro p hp
    simp only [Spec.grant,List.mem_cons] at hp
    rcases hp with rfl | rfl | rest
    · simp [Spec.cut,slice,sz]
    · simp [Spec.cut,slice,sz]
    · exact (h.filter i).2 p rest
  · exact h.filter i

theorem raw_size {x y raw tag : Bytes} {i : Nat}
    (join : Spec.join x y = some (i,raw,tag)) : raw.length = 1088 := by
  unfold Spec.join at join
  split at join
  · rename_i h
    cases join
    simp [xorBytes,slice,h.1,h.2.1]
  · cases join

theorem sized_step (g : SafeSize s) (k : Step mathematical s t) : SafeSize t := by
  cases k with
  | start | finish | settle | issue =>
    exact ⟨g.1.write _ _ (by intro eq; cases eq),g.2⟩
  | receive joined on at_ =>
    exact ⟨g.1.write _ _ (fun e => (g.1 _ _ e at_).accept _ _ _ (raw_size joined)),g.2⟩
  | fence on at_ | fetch on at_ | mismatch on at_ | freeze on at_ | refuse on at_ | activate on at_ | resume on at_ =>
    exact ⟨g.1.write _ _ (fun e => by have k := g.1 _ _ e at_; exact k),g.2⟩
  | handOver on at_ =>
    exact ⟨g.1.write _ _ (by intro eq; cases eq),g.2.write _ _ (by intro eq; cases eq)⟩
  | takeOver on offer has mine at_ use phase first more a b c d same sz =>
    exact ⟨g.1.write _ _ (fun e => by have k := g.1 _ _ e at_; exact k),
      g.2.write _ _ (fun _ => fresh_shape _ sz _ _ _ _ _ _ _ _)⟩
  | adopt on at_ => exact ⟨g.1.write _ _ (fun e => g.2 _ _ e at_),g.2⟩
  | reject => exact ⟨g.1.write _ _ (by intro eq; cases eq),g.2⟩
  | _ => exact g

theorem sized_history {xs : List Shown} (g : SafeSize s)
    (h : History mathematical s xs t) : SafeSize t := by
  induction h with
  | refl => exact g
  | step _ k ih => exact sized_step ih k
  | show_ _ _ ih => exact ih

def gameCheck (d : Device) (i : Nat) (x y : Bytes) : Option Bytes × Device :=
  if i ≤ d.floor then (none,{d with checks := d.checks+1})
  else result d i (Receiver.decideRound (m := 1) (Post.wideHash (unbytes d.roundKey))
    ⟨some d.checkCap,true⟩ (restore d) i (routeBodies x y))

theorem restored_masks (d : Device) (g : Shape d) : masks (restore d).masks = d.masks := by
  unfold restore masks
  simp only [List.map_map]
  refine Eq.trans (b := d.masks.map id) (List.map_congr_left ?_) (List.map_id _)
  intro z hz
  simp only [Function.comp_apply,encode_back z.2 128 16 (g.2 z hz) rfl,id_eq]

theorem check_eq (d : Device) (g : Shape d) (x y raw claim : Bytes) (i : Nat)
    (h : Spec.join x y = some (i,raw,claim)) (hi : i < 2^31) (cap : d.checks < d.checkCap) :
    gameCheck d i x y = Spec.receive mathematical d i raw claim := by
  rw [crypto_eq]
  unfold gameCheck
  split
  · rename_i low; rw [Spec.receive,ite_eq_left low]
  · rename_i high
    have eq := same_join hi h
    rw [join_eq _ hi] at eq
    obtain ⟨_,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq) |>.imp_right Prod.mk.inj
    exact (receiver_eq (unbytes d.roundKey) (by simp [unbytes,g.1]) d
      (by simp [unbytes,octets,Function.comp_def]) (restore d) (restored_masks d g).symm rfl
      i hi (Nat.lt_of_not_ge high) ⟨some d.checkCap,true⟩ rfl
      (by simp [Receiver.atLimit,restore,Nat.not_le.mpr cap]) (routeBodies x y)).symm

/-- Internal choices at durable boundaries. No output batch or final state is supplied. -/
inductive Action where
  | start (i : Nat) (sample : Bytes)
  | receive (x y : Bytes)
  | finish (i : Nat) (present : Bool) (echo : Bytes)
  | fence (i : Nat)
  | settle
  | recover (pos : Nat)
  | resend (pos : Nat)
  | issue (ns : List Nat)
  | fetch
  | mismatch (ns : List Nat)
  | site (q : Commit.Request)
  | spend (q : Commit.Request)
  | stop
  | retired
  | freeze
  | handOver
  | offered
  | takeOver
  | refuse
  | adopt (r : Ref)
  | activate
  | reject
  | resume
  | advance
  | drop

def readKeys (d : Device) (ns : List Nat) :=
  ((ns.map (Sql.value d.chunks)).filterMap id).flatMap pieces

theorem read_eq {d : Device} {ns : List Nat} {ks : List Bytes} (h : Spec.Keys d ns ks) :
    readKeys d ns = ks := by
  obtain ⟨bs,h,_,rfl⟩ := h
  unfold readKeys
  rw [h]
  have e : (bs.map some).filterMap id = bs := by
    clear h
    induction bs <;> simp_all
  rw [e]

/-- Replay committed effects only. Admission is established by the source history. -/
def perform (s : State) : Action → Option State
  | .start i sample => do
    let d ← s.dev s.alice
    let pad ← Sql.value d.masks i
    let f := Spec.frames mathematical d.roundKey pad i sample
    return {s.withDev s.alice (Spec.start mathematical d i pad sample) with
      sent := put s.sent s.alice (some (i,Spec.cut (slice sample 0 1088)))
      box := some (.frames [f.1,f.2])}
  | .receive x y => do
    let d ← s.dev s.bob
    let (i,_,_) ← Spec.join x y
    let z := gameCheck d i x y
    return {s.withDev s.bob z.2 with box := some (.reply z.1)}
  | .finish i present echo => do
    let d ← s.dev s.alice
    let live := if present then (s.sent s.alice).map Prod.snd else none
    let z := Spec.finish d live i echo
    return {s.withDev s.alice z.2 with
      sent := if present then put s.sent s.alice none else s.sent
      box := some (.verdict z.1)}
  | .fence i => do
    let d ← s.dev s.bob
    return s.withDev s.bob {d with floor := max d.floor i}
  | .settle => do
    let d ← s.dev s.alice
    return {s.withDev s.alice {d with outstanding := 0} with box := some (.settled false)}
  | .recover n => do
    let d ← s.dev s.bob
    let row ← d.recovery[n]?
    return {s with box := some (.recovered (.ack row.2.1))}
  | .resend n => do
    let d ← s.dev s.alice
    let row ← d.recovery[n]?
    return {s with box := some (.recovered (.frames row.2.1 row.2.2))}
  | .issue ns => do
    let d ← s.dev s.alice
    return {s.withDev s.alice (Spec.take d ns) with hold := some (Spec.batch d ns (readKeys d ns),false)}
  | .fetch => do
    let d ← s.dev s.bob
    let (b,false) ← s.hold | none
    let k := readKeys d b.names
    if k = b.keys then
      return {s.withDev s.bob (Spec.take d b.names) with hold := some (b,true)}
    else none
  | .mismatch ns => do
    let d ← s.dev s.bob
    return {s.withDev s.bob (Spec.take d ns) with hold := none}
  | .site q => do
    let row ← s.site
    let y ← siteApply row q
    return {s with site := some y}
  | .spend q => do
    let row ← s.site
    let (b,true) ← s.hold | none
    let y ← siteApply row q
    return {s with site := some y, hold := none, box := some (.batch b)}
  | .stop => some {s with off := true}
  | .retired => some {s with box := some (.settled true)}
  | .freeze => do
    let d ← s.dev s.bob
    return s.withDev s.bob {d with phase := 1}
  | .handOver => do
    let d ← s.dev s.alice
    let [(_,x),(_,y),(_,z),(_,c)] := (Sql.whole d).take 4 | none
    return {s.withDev s.alice (Spec.closing d true (Spec.ticket mathematical d c) s.alice.next) with
      ready := put s.ready s.alice.next (some (Spec.heir mathematical d x y z .alice))}
  | .offered => do
    let d ← s.dev s.alice
    let h ← d.record
    return {s with box := some (.document h.document)}
  | .takeOver => do
    let d ← s.dev s.bob
    let x ← Sql.value d.chunks 8
    let y ← Sql.value d.chunks 9
    let z ← Sql.value d.chunks 10
    return {s.withDev s.bob (Spec.closing d false (Spec.receipt mathematical d x y z) s.bob.next) with
      ready := put s.ready s.bob.next (some (Spec.heir mathematical d x y z .bob))}
  | .refuse => do
    let d ← s.dev s.bob
    return s.withDev s.bob {d with chunks := Sql.without d.chunks 11}
  | .adopt r => do
    let d ← s.ready r
    return s.withDev r d
  | .activate => do
    let d ← s.dev s.alice.next
    return s.withDev s.alice.next {d with opening := none, locked := false}
  | .reject => do
    let d ← s.dev s.alice.next
    let o ← d.opening
    return s.withDev s.alice.next (if o.left ≤ 1 then
        {d with opening := none, abandoned := true, closed := true}
        else {d with opening := some {o with left := o.left - 1}})
  | .resume => do
    let d ← s.dev s.bob.next
    return s.withDev s.bob.next {d with phase := 0}
  | .advance => some {s with epoch := s.epoch + 1, hold := none, box := some (.epoch (s.epoch + 1))}
  | .drop => some {s with box := none, hold := none}



theorem replay_step (g : SafeSize s) (h : Step mathematical s t) : ∃ a, perform s a = some t := by
  cases h with
  | @start d i pad sample on at_ use lo hi mask =>
    exact ⟨.start i sample,by simp [perform,at_,mask]⟩
  | @receive d i x y raw claimed joined on at_ use phase lo hi cap =>
    have eq := check_eq d (g.1 _ _ rfl at_) x y raw claimed i joined hi cap
    exact ⟨.receive x y,by simp [perform,at_,joined,eq]⟩
  | @finish d i echo live on at_ use budget known =>
    cases live with
    | none => exact ⟨.finish i false echo,by simp [perform,at_]⟩
    | some m => exact ⟨.finish i true echo,by simp [perform,at_,known m rfl]⟩
  | @fence d i on at_ => exact ⟨.fence i,by simp [perform,at_]⟩
  | settle on at_ => exact ⟨.settle,by simp [perform,at_]⟩
  | recover on at_ has =>
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp has
    exact ⟨.recover n,by simp [perform,at_,e]⟩
  | resend on at_ has =>
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp has
    exact ⟨.resend n,by simp [perform,at_,e]⟩
  | @issue d ns keys on at_ use idle order many has =>
    exact ⟨.issue ns,by simp [perform,at_,read_eq has]⟩
  | fetch on at_ use phase held has =>
    exact ⟨.fetch,by simp [perform,at_,held,Spec.batch,read_eq has]⟩
  | @mismatch d ns keys on at_ => exact ⟨.mismatch ns,by simp [perform,at_]⟩
  | site q at_ _ commit => exact ⟨.site q,by simp [perform,at_,commit]⟩
  | spend q on at_ kind held names epoch label range commit =>
    exact ⟨.spend q,by simp [perform,at_,held,commit]⟩
  | stop => exact ⟨.stop,rfl⟩
  | retired => exact ⟨.retired,rfl⟩
  | freeze on at_ => exact ⟨.freeze,by simp [perform,at_]⟩
  | handOver on at_ use idle first more has =>
    exact ⟨.handOver,by simp [perform,at_,has]⟩
  | offered on at_ has => exact ⟨.offered,by simp [perform,at_,has]⟩
  | takeOver on offer has mine at_ use phase first more a b c =>
    exact ⟨.takeOver,by simp [perform,at_,a,b,c]⟩
  | refuse on at_ => exact ⟨.refuse,by simp [perform,at_]⟩
  | @adopt r d on at_ => exact ⟨.adopt r,by simp [perform,at_]⟩
  | activate on at_ => exact ⟨.activate,by simp [perform,at_]⟩
  | reject on at_ wait => exact ⟨.reject,by simp [perform,at_,wait]⟩
  | resume on at_ => exact ⟨.resume,by simp [perform,at_]⟩
  | advance => exact ⟨.advance,rfl⟩
  | drop => exact ⟨.drop,rfl⟩

/-- A none event delivers the pending output and empties the outbox. -/
abbrev Journal := List (Option Action)
def event (z : State × List Shown) : Option Action → Option (State × List Shown)
  | some a => (perform z.1 a).map fun u => (u,z.2)
  | none => z.1.box.map fun x => ({z.1 with box := none},z.2 ++ [x])

def replay (z : State × List Shown) (js : Journal) := js.foldlM event z

theorem replay_history {xs : List Shown} (g : SafeSize s) (h : History mathematical s xs t) :
    ∃ js, ∀ pre, replay (s,pre) js = some (t,pre ++ xs) := by
  induction h with
  | refl => exact ⟨[],fun pre => by simp [replay]⟩
  | step h k ih =>
    obtain ⟨js,hj⟩ := ih
    obtain ⟨a,ha⟩ := replay_step (sized_history g h) k
    refine ⟨js ++ [some a],fun pre => ?_⟩
    unfold replay at *
    simp [List.foldlM_append,hj,event,ha]
  | show_ h k ih =>
    obtain ⟨js,hj⟩ := ih
    refine ⟨js ++ [none],fun pre => ?_⟩
    unfold replay at *
    simp [List.foldlM_append,hj,event,k]

abbrev Call := Command × Env
def valid (m : Process) (s : State) (c : Call) (v : State × Journal) :=
  let z := m.next _root_.profile6 c.1 c.2
  History mathematical s z.2.toList v.1 ∧ Represents z.1 v.1 ∧
    ∀ pre, replay (s,pre) v.2 = some (v.1,pre ++ z.2.toList)

theorem exists_call (m : Process) (h : Represents m s ∧ SafeSize s) (c : Call) : ∃ v, valid m s c v := by
  obtain ⟨t,ht,rep⟩ := next_exact (C := _root_.profile6) m h.1 c.1 c.2
  have h' : History mathematical s (m.next _root_.profile6 c.1 c.2).2.toList t := by
    rw [crypto_eq]; exact ht
  obtain ⟨js,hj⟩ := replay_history h.2 h'
  exact ⟨(t,js),h',rep,hj⟩

/-- A fixed witness per current state and command. No suffix of future commands is available. -/
noncomputable def select (m : Process) (s : State) (c : Call) : State × Journal := by
  classical
  exact if h : Represents m s ∧ SafeSize s then Classical.choose (exists_call m h c) else (s,[])

theorem selected (m : Process) (h : Represents m s ∧ SafeSize s) (c : Call) : valid m s c (select m s c) := by
  unfold select
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_call m h c)

noncomputable def record (m : Process) (s : State) : List Call → State × List Journal
  | [] => (s,[])
  | c::cs =>
    let v := select m s c
    let out := record (m.next _root_.profile6 c.1 c.2).1 v.1 cs
    (out.1,v.2::out.2)

theorem complete (m : Process) (h : Represents m s ∧ SafeSize s) (cs : List Call) :
    let z := m.history _root_.profile6 cs
    let v := record m s cs
    History mathematical s z.2 v.1 ∧ Represents z.1 v.1 ∧ v.2.length = cs.length ∧
      ∀ pre, replay (s,pre) v.2.flatten = some (v.1,pre ++ z.2) := by
  induction cs generalizing m s with
  | nil => exact ⟨.refl,h.1,rfl,fun pre => by simp [record,Process.history,replay]⟩
  | cons c cs ih =>
    obtain ⟨a,b,d⟩ := selected m h c
    obtain ⟨u,v,w,y⟩ := ih _ ⟨b,sized_history h.2 a⟩
    refine ⟨a.trans u,v,congrArg Nat.succ w,fun pre => ?_⟩
    simp only [record,Process.history,List.flatten_cons,replay,List.foldlM_append]
    unfold replay at d y
    rw [d]
    simp [y]

theorem record_append (m : Process) (s : State) (cs ds : List Call) :
    let v := record m s cs
    let u := record (m.history _root_.profile6 cs).1 v.1 ds
    record m s (cs ++ ds) = (u.1,v.2 ++ u.2) := by
  induction cs generalizing m s with
  | nil => simp [record,Process.history]
  | cons c cs ih => simp only [List.cons_append,record,Process.history,ih]

theorem setup (client purpose label limit starts sessions : Nat) (e : Env) :
    ∃ s t, Initial label limit starts sessions s ∧ History mathematical s [] t ∧
    Represents (Host.provisioned client purpose label limit starts sessions e) t := by
  simpa only [Process.history] using every_history mathematical client purpose label limit starts sessions e []

/-- A single initialization works for every future, including failures and reopens. -/
theorem all_calls (client purpose label limit starts sessions : Nat) (e : Env) :
    let m := Host.provisioned client purpose label limit starts sessions e
    ∃ s t init, Initial label limit starts sessions s ∧ Represents m t ∧
      replay (s,[]) init = some (t,[]) ∧ ∀ cs : List Call,
        let z := m.history _root_.profile6 cs
        let v := record m t cs
        v.2.length = cs.length ∧
        replay (s,[]) (init ++ v.2.flatten) = some (v.1,z.2) ∧
        History mathematical s z.2 v.1 ∧ Represents z.1 v.1 ∧
        ((batchesOf z.2).flatMap (·.identifiers)).Nodup ∧
        ∀ b ∈ batchesOf z.2, Served mathematical s b := by
  intro m
  obtain ⟨s,t,h,p,r⟩ := setup client purpose label limit starts sessions e
  obtain ⟨init,u⟩ := replay_history (bob_initial h) p
  refine ⟨s,t,init,h,r,u [],fun cs => ?_⟩
  obtain ⟨a,b,c,d⟩ := complete m ⟨r,sized_history (bob_initial h) p⟩ cs
  have hist := p.trans a
  rw [List.nil_append] at hist
  refine ⟨c,?_,hist,b,(shown_once h hist).1,fun B hb =>
    (shown_served h hist).shown B ((batches_sub _ _).subset hb)⟩
  unfold replay at *
  rw [List.foldlM_append,u]
  exact d []

/-- Replay of an adaptive history using the same inputs at each command. -/
noncomputable def journalOutput (m : Process) (s : State) (cs : List Call) : List Shown :=
  ((replay (s,[]) (record m s cs).2.flatten).map Prod.snd).getD []

theorem journal_exact (m : Process) (h : Represents m s ∧ SafeSize s) (cs : List Call) :
    journalOutput m s cs = (m.history _root_.profile6 cs).2 := by
  have out := (complete m h cs).2.2.2 []
  unfold journalOutput
  rw [out]
  rfl

theorem adaptive_mass {A : Type} (draws : List A) (tapes : A → List (List Bytes))
    (m : Process) (h : Represents m s ∧ SafeSize s) (p : Peer) (f : List Shown → Nat) :
    WC.mass draws (fun a => f (journalOutput m s (p.script mathematical (tapes a) m []))) =
    WC.mass draws (fun a => f (m.history _root_.profile6
      (p.script _root_.profile6 (tapes a) m [])).2) := by
  apply Counting.mass_congr
  intro a
  rw [journal_exact m h,crypto_eq]


open Host.Transfer Counting
open WC (mass)
def readFirst : List Shown → Option Bytes
  | .frames [x,y] :: _ => (Spec.join x y).map (fun a => a.2.1)
  | _ => none
def consistent (raw : Bytes) (xs : List Shown) := if some raw = readFirst xs then 1 else 0
theorem uniqueHit {A : Type} [DecidableEq A] (ys : List A) (nd : ys.Nodup) (a : A) :
    mass ys (fun u => if u = a then 1 else 0) ≤ 1 := by
  rw [mass_hit,nd.count]
  split <;> decide

theorem consistent_at_most_one (xs : List Shown) (ys : List Bytes) (nd : ys.Nodup) :
    mass ys (fun u => consistent u xs) ≤ 1 := by
  unfold consistent
  cases readFirst xs with
  | none => simp only [reduceCtorEq,ite_false,mass_const,Nat.mul_zero,Nat.zero_le]
  | some a =>
    simp only [Option.some.injEq]
    exact uniqueHit ys nd a

def sent (v : Issue) (sample : Bytes) : Shown :=
  let z := Spec.frames _root_.profile6 v.k v.p v.name sample
  .frames [z.1,z.2]

theorem honest_count (v : Issue) (suffix : Bytes → List Shown) :
    mass (draws 2192) (fun u => consistent (u.take 1088) (sent v u :: suffix u)) =
      (draws 2192).length := by
  refine Eq.trans (b := mass (draws 2192) (fun _ => 1)) ?_ ?_
  · apply mass_congr_mem
    intro u hu
    simp only [sent,consistent,readFirst,sent_join _ profile_size v u ((support _ _).mp hu),
      Option.map_some,ite_true]
  · rw [mass_const,Nat.mul_one]

def oneView (v : Issue) (s : Bytes) :=
  route v.right (Spec.frames _root_.profile6 v.k v.p v.name s)

theorem projected_count (v : Issue) (f : Bytes → List Shown) :
    mass (draws 2192) (fun u => consistent (u.take 1088) (f (oneView v u))) ≤
      (draws 1104).length := by
  have law := one_route _ profile_size v.k v.p v.hk v.hp v.name v.right
    (fun u x => consistent u (f x))
  unfold oneView
  rw [law,mass_swap (draws 1088)]
  exact Nat.le_trans (mass_mono _ (g := fun _ => 1)
    (fun _ => consistent_at_most_one _ _ (Host.Transfer.nodup 1088))) (by rw [mass_const,Nat.mul_one]; exact Nat.le_refl _)

theorem independent_coins {A : Type} (v : Issue) (coins : List A)
    (f : A → Bytes → List Shown) :
    mass coins (fun c => mass (draws 2192)
      (fun u => consistent (u.take 1088) (f c (oneView v u)))) ≤
    coins.length * (draws 1104).length := by
  rw [← mass_const]
  exact mass_mono _ fun c => projected_count v (f c)

theorem strict_gap {A : Type} (v : Issue) (coins : List A) (nonempty : 0 < coins.length)
    (f : A → Bytes → List Shown) (suffix : Bytes → List Shown) :
    mass coins (fun c => mass (draws 2192)
      (fun u => consistent (u.take 1088) (f c (oneView v u)))) <
    coins.length * mass (draws 2192) (fun u => consistent (u.take 1088) (sent v u :: suffix u)) := by
  apply Nat.lt_of_le_of_lt (independent_coins v coins f)
  rw [honest_count]
  apply Nat.mul_lt_mul_of_pos_left _ nonempty
  simp only [draws,List.length_map,Retry.TargetBound.byte_length]
  exact Nat.pow_lt_pow_right (by decide) (by decide)



/-- A deterministic interpreter with explicit command boundaries, including silent calls. -/
def play (s : State) : List Journal → Option (State × List (Option Shown))
  | [] => some (s,[])
  | js::more => do
    let (u,out) ← replay (s,[]) js
    let (v,later) ← play u more
    return (v,out.head? :: later)

def trace (c : Crypto) (m : Process) : List Call → Process × List (Option Shown)
  | [] => (m,[])
  | (a,e)::cs =>
    let z := m.next c a e
    let r := trace c z.1 cs
    (r.1,z.2::r.2)

theorem trace_history (c : Crypto) (m : Process) (cs : List Call) :
    m.history c cs = ((trace c m cs).1,(trace c m cs).2.filterMap id) := by
  induction cs generalizing m with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨a,e⟩ := p
    simp only [Process.history,trace,ih,List.filterMap_cons,id_eq]
    cases (m.next c a e).2 <;> rfl

theorem every_boundary (m : Process) (h : Represents m s ∧ SafeSize s) (cs : List Call) :
    let v := record m s cs
    play s v.2 = some (v.1,(trace _root_.profile6 m cs).2) ∧
      Represents (trace _root_.profile6 m cs).1 v.1 ∧ SafeSize v.1 := by
  induction cs generalizing m s with
  | nil => exact ⟨rfl,h⟩
  | cons p cs ih =>
    obtain ⟨a,e⟩ := p
    obtain ⟨hist,rep,step⟩ := selected m h (a,e)
    have good := sized_history h.2 hist
    obtain ⟨r,last⟩ := ih _ ⟨rep,good⟩
    refine ⟨?_,last⟩
    have q := step []
    simp only [record,play,trace,q,List.nil_append,Option.bind_eq_bind,Option.bind,r]
    cases (m.next _root_.profile6 a e).2 <;> rfl

/-- The next call is chosen from replayed outputs, not an input list of future returns. -/
noncomputable def adaptive (p : Peer) (m : Process) (s : State)
    (seen : List (Option Shown)) : List (List Bytes) → List Call
  | [] => []
  | w :: ws =>
    match p.act seen with
    | none => []
    | some (a,e) =>
      let f := {e with coins := w}
      let v := select m s (a,f)
      match replay (s,[]) v.2 with
      | none => []
      | some (t,xs) =>
        (a,f) :: adaptive p (m.next mathematical a f).1 t (seen ++ [xs.head?]) ws

theorem causal (p : Peer) (m : Process) (h : Represents m s ∧ SafeSize s)
    (seen : List (Option Shown)) (ws : List (List Bytes)) :
    adaptive p m s seen ws = p.script _root_.profile6 ws m seen := by
  induction ws generalizing m s seen with
  | nil => rfl
  | cons w ws ih =>
    rw [adaptive,Peer.script]
    cases hp : p.act seen with
    | none => rfl
    | some pair =>
      obtain ⟨a,e⟩ := pair
      let f := {e with coins := w}
      obtain ⟨hist,rep,k⟩ := selected m h (a,f)
      have r := k []
      have more := ih _ ⟨rep,sized_history h.2 hist⟩ (seen ++ [(m.next _root_.profile6 a f).2])
      simp only [List.nil_append] at r
      simp only [crypto_eq,show {e with coins := w} = f from rfl,r]
      have head : ∀ x : Option Shown, x.toList.head? = x := by intro x; cases x <;> rfl
      simp only [head,more]


structure Boot where
  client : Nat
  purpose : Nat
  label : Nat
  limit : Nat
  starts : Nat
  sessions : Nat
  env : Env

def Boot.process (b : Boot) := Host.provisioned b.client b.purpose b.label b.limit b.starts b.sessions b.env

theorem ready (b : Boot) : ∃ t, Represents b.process t ∧ SafeSize t := by
  obtain ⟨s,t,h,k,r⟩ := setup b.client b.purpose b.label b.limit b.starts b.sessions b.env
  exact ⟨t,r,sized_history (bob_initial h) k⟩

noncomputable def Boot.state (b : Boot) := Classical.choose (ready b)

def actual (b : Boot) (p : Peer) (ws : List (List Bytes)) :=
  trace _root_.profile6 b.process (p.script _root_.profile6 ws b.process [])

noncomputable def experiment (b : Boot) (p : Peer) (ws : List (List Bytes)) :=
  let calls := adaptive p b.process b.state [] ws
  play b.state (record b.process b.state calls).2

theorem full_trace (b : Boot) (p : Peer) (ws : List (List Bytes)) :
    ∃ t, experiment b p ws = some (t,(actual b p ws).2) ∧
      Represents (actual b p ws).1 t ∧ SafeSize t ∧
      ((batchesOf ((actual b p ws).2.filterMap id)).flatMap (·.identifiers)).Nodup := by
  have h : Represents b.process b.state ∧ SafeSize b.state := Classical.choose_spec (ready b)
  unfold actual experiment
  rw [causal p _ h]
  obtain ⟨a,c,d⟩ := every_boundary _ h (p.script _root_.profile6 ws b.process [])
  refine ⟨_,a,c,d,?_⟩
  have u := program_shows_once (C := _root_.profile6) b.client b.purpose b.label b.limit b.starts
    b.sessions b.env (p.script _root_.profile6 ws b.process [])
  simp only [trace_history] at u
  exact u

/-- The test may also depend on the draw. No assumption of independent faults here. -/
theorem full_law {A : Type} (draws : List A) (boot : A → Boot) (tape : A → List (List Bytes))
    (p : Peer) (test : A → List (Option Shown) → Nat) :
    mass draws (fun a => match experiment (boot a) p (tape a) with
      | none => 0
      | some (_,xs) => test a xs) =
    mass draws (fun a => test a (actual (boot a) p (tape a)).2) := by
  apply Counting.mass_congr
  intro a
  obtain ⟨t,h,_⟩ := full_trace (boot a) p (tape a)
  rw [h]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution
