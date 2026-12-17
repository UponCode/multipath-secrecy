import Online
set_option autoImplicit false

/-!
# Six trips of the fixed client

The journal of one epoch of the fixed client on two devices: the frames of one trip
(`linkFrame`, `trip_ok`), the alignment of the two devices (`Aligned`, `successor`), the six
trips (`all_trips`, `six`), the local release, the transition and the rotation (`rotate_play`,
`handoff`), and the network projection of the trips (`projection`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch.Fixture
open Host.Execution Host.HashBridge Counting
open WC (Tape)

theorem linkFrame (k p : Bytes) (i : Nat) (x : Bytes)
    (hk : k.length = 1104) (hp : p.length = 16) (hi : i < 2^31)
    (hx : x.length = 2192) :
    let f := Spec.frames mathematical k p i x
    Spec.join f.1 f.2 = some (i,x.take 1088,mathematical.roundTag k p (x.take 1088)) := by
  rw [crypto_eq]
  let u := x.take 1088
  let y := (x.drop 1088).take 1088
  let w := (x.drop 1088).drop 1088
  have hu : u.length = 1088 := by simp [u,hx]
  have hy : y.length = 1088 := by simp [y,hx]
  have hw : w.length = 16 := by simp [w,hx]
  have l := Transfer.layout _root_.profile6 k p i u y w hu hy hw
  have b : u ++ (y ++ w) = x := by simp only [u,y,w,List.take_append_drop]
  rw [b] at l
  have ht := Transfer.profile_size k p u hk hp hu
  simp only [l]
  rw [Transfer.join_layout _ _ _ _ _ hy (by simp [xorBytes,hu,hy]) hw (by simp [xorBytes,ht,hw]),
    Transfer.comm u y,Transfer.undo y u (hu.trans hy.symm),Transfer.comm (_root_.profile6.roundTag k p u) w,
    Transfer.undo w _ (ht.trans hw.symm),Transfer.word_number i (by omega)]

def mat (x : Bytes) := Spec.cut (x.take 1088)
def sentA (a : Device) (i : Nat) (p x : Bytes) :=
  Spec.start mathematical a i p x
def doneA (a : Device) (i : Nat) (p x : Bytes) :=
  (Spec.finish (sentA a i p x) (some (mat x)) i (mat x).ack).2
def doneB (b : Device) (i : Nat) (x : Bytes) :=
  let ack := word i ++ (mat x).ack
  {Spec.grant {b with checks := b.checks + 1, masks := Sql.without b.masks i} i (mat x) with
    floor := i, recovery := if i < 12 then (i,ack,[])::b.recovery else b.recovery}

def third (i : Nat) (x : Bytes) : Journal := [some (.finish i true (mat x).ack),none]
def trip (a : Device) (i : Nat) (p x : Bytes) : List Journal :=
  let f := Spec.frames mathematical a.roundKey p i x
  [[some (.start i x),none],[some (.receive f.1 f.2),none],third i x]
def outputs (a : Device) (i : Nat) (p x : Bytes) : List (Option Shown) :=
  let f := Spec.frames mathematical a.roundKey p i x
  [some (.frames [f.1,f.2]),some (.reply (some (word i ++ (mat x).ack))),some (.verdict true)]

theorem trip_ok (s : State) (a b : Device) (i : Nat) (p x : Bytes)
    (da : s.dev s.alice = some a) (db : s.dev s.bob = some b)
    (key : a.roundKey = b.roundKey) (mask : a.masks = b.masks)
    (g : Shape b) (m : Sql.value a.masks i = some p) (hp : p.length = 16)
    (hi : i < 2^31) (hx : x.length = 2192)
    (floor : b.floor < i) (cap : b.checks < b.checkCap) :
    ∃ t, play s (trip a i p x) = some (t,outputs a i p x) ∧
      t.dev t.alice = some (doneA a i p x) ∧ t.dev t.bob = some (doneB b i x) ∧ t.site = s.site ∧ t.epoch = s.epoch := by
  have j := linkFrame a.roundKey p i x (key.symm ▸ g.1) hp hi hx
  dsimp only at j
  have z := check_eq b g _ _ _ _ i j hi cap
  have mb : Sql.value b.masks i = some p := mask ▸ m
  have res : Spec.receive mathematical b i (x.take 1088) (mathematical.roundTag a.roundKey p (x.take 1088)) =
      (some (word i ++ (mat x).ack),doneB b i x) := by
    simp [Spec.receive,Nat.not_le.mpr floor,mb,key,doneB,mat,Spec.grant]
  rw [res] at z
  unfold State.alice at da
  unfold State.bob at db
  simp [trip,third,play,replay,event,perform,State.alice,State.bob,
    State.withDev,da,db,m,j,z,put,mat,slice,outputs,Spec.finish]
  simp [doneA,sentA,Spec.finish,mat]

structure Aligned (a b : Device) (i : Nat) : Prop where
  key : a.roundKey = b.roundKey
  masks : a.masks = b.masks
  chunks : a.chunks = b.chunks
  good : Shape b
  fresh : ∀ j, i ≤ j → j < 14 → ∃ p, Sql.value a.masks j = some p ∧ p.length = 16
  floor : b.floor < i
  budget : b.checks + 14 ≤ b.checkCap + i

theorem successor (a b : Device) (i : Nat) (x p : Bytes) (h : Aligned a b i)
    (lo : 8 ≤ i) (hi : i < 14) (hx : x.length = 2192)
    (m : Sql.value a.masks i = some p) :
    Aligned (doneA a i p x) (doneB b i x) (i+1) := by
  have mb : Sql.value b.masks i = some p := h.masks ▸ m
  constructor
  · simpa [doneA,sentA,Spec.start,Spec.finish,Spec.grant,doneB] using h.key
  · simp [doneA,sentA,Spec.start,Spec.finish,Spec.grant,doneB,h.masks]
  · simp [doneA,sentA,Spec.start,Spec.finish,Spec.grant,doneB,h.chunks]
  · have v := h.good.accept i (x.take 1088) (mathematical.roundTag b.roundKey p (x.take 1088))
      (by simp [hx])
    simpa [Spec.receive,Nat.not_le.mpr h.floor,mb,doneB,mat,Spec.grant] using v
  · intro j hj hj'
    obtain ⟨y,e,sz⟩ := h.fresh j (by omega) hj'
    have t : Sql.value (Sql.without a.masks i) j = some y := by
      rw [erase_value,ite_eq_right (by omega),e]
    refine ⟨y,?_,sz⟩
    have l : 2*i ≠ j := by omega
    have r : 2*i+1 ≠ j := by omega
    simp [doneA,sentA,Spec.start,Spec.finish,Spec.grant,Sql.value,dictGet,l,r] at t ⊢
    exact t
  · exact Nat.lt_succ_self _
  · change b.checks+1+14 ≤ b.checkCap+(i+1)
    have := h.budget
    omega

def rows (i : Nat) : List Bytes → Table → Table
  | [],old => old
  | x::xs,old => rows (i+1) xs ((i,(mat x).chunk)::old)

inductive Exchanges : Device → Nat → List Bytes → List Journal → List (Option Shown) → Prop where
  | empty (a i) : Exchanges a i [] [] []
  | more {a i x xs p js ys}
      (mask : Sql.value a.masks i = some p)
      (tail : Exchanges (doneA a i p x) (i+1) xs js ys) :
      Exchanges a i (x::xs) (trip a i p x ++ js) (outputs a i p x ++ ys)

def settings (d : Device) := (d.label,d.depth,d.dataKey,d.checkCap,d.answerCap,d.startCap,
    d.sessionCap)

theorem all_trips (xs : List Bytes) (s : State) (a b : Device) (i : Nat)
    (da : s.dev s.alice = some a) (db : s.dev s.bob = some b)
    (h : Aligned a b i) (lo : 8 ≤ i) (high : i + xs.length ≤ 14)
    (len : ∀ x ∈ xs, x.length = 2192) :
    ∃ js ys t u v, Exchanges a i xs js ys ∧ play s js = some (t,ys) ∧
      t.dev t.alice = some u ∧ t.dev t.bob = some v ∧
      Aligned u v (i+xs.length) ∧ u.chunks = rows i xs a.chunks ∧
      u.label = a.label ∧ u.dataKey = a.dataKey ∧ t.site = s.site ∧
      settings u = settings a ∧ settings v = settings b ∧ t.epoch = s.epoch := by
  induction xs generalizing s a b i with
  | nil => exact ⟨[],[],s,a,b,.empty _ _,rfl,da,db,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at high
    have hi : i < 14 := by omega
    have hx := len x (by simp)
    obtain ⟨p,m,hp⟩ := h.fresh i (Nat.le_refl _) hi
    have cap : b.checks < b.checkCap := by have := h.budget; omega
    obtain ⟨t,hplay,ta,tb,st,et⟩ := trip_ok s a b i p x da db h.key h.masks h.good m hp
      (by omega) hx h.floor cap
    obtain ⟨js,ys,v,d,e,path',run,vd,ve,next,table,label,data,site,sa,sb,ep⟩ :=
      ih t _ _ (i+1) ta tb (successor a b i x p h lo hi hx m) (by omega) (by omega)
        (fun z hz => len z (by simp [hz]))
    refine ⟨_,_,v,d,e,.more m path',play_append _ _ _ _ _ _ _ hplay run,vd,ve,?_,?_,?_,?_,
        site.trans st,?_,?_,ep.trans et⟩
    · rwa [List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega]
    · rw [table,rows]
      simp [doneA,sentA,Spec.finish,Spec.grant,Spec.start]

    · simpa [doneA,sentA,Spec.finish,Spec.grant,Spec.start] using label
    · simpa [doneA,sentA,Spec.finish,Spec.grant,Spec.start] using data

    · simpa [settings,doneA,sentA,Spec.start,Spec.finish,Spec.grant] using sa
    · exact sb

def newDev (seed : Bytes) (lab depth : Nat) (role : Role) (o : Option Opening) :=
  {freshDevice seed lab depth 24 24 20 4 role o with phase := 0}

theorem init_aligned (seed : Bytes) (len : seed.length = 2272)
    (lab depth : Nat) (oa ob : Option Opening) :
    Aligned (newDev seed lab depth .alice oa) (newDev seed lab depth .bob ob) 8 := by
  refine ⟨rfl,rfl,rfl,fresh_shape seed len lab depth 24 24 20 4 .bob ob,?_,(by decide : 0 < 8),?_⟩
  · intro j low high
    have e : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      refine ⟨_,rfl,?_⟩
      simp [slice,len]
  · exact (by decide : 0+14 ≤ 24+8)

theorem takeBoth (s : State) (a b : Device)
    (da : s.dev s.alice = some a) (db : s.dev s.bob = some b)
    (eq : a.chunks = b.chunks) :
    ∃ t, play s [[some (.issue [12,13]),some .fetch]] = some (t,[none]) ∧
      t.dev t.alice = some (Spec.take a [12,13]) ∧ t.dev t.bob = some (Spec.take b [12,13]) ∧
      t.hold = some (Spec.batch a [12,13] (readKeys a [12,13]),true) ∧ t.site = s.site ∧ t.epoch = s.epoch := by
  unfold State.alice at da
  unfold State.bob at db
  have rk : readKeys b [12,13] = readKeys a [12,13] := by unfold readKeys; rw [eq]
  simp [play,replay,event,perform,State.alice,State.bob,State.withDev,da,db,put,
    Spec.batch,rk]


theorem postTable (a : Device) (x y z w u v : Bytes)
    (h : a.chunks = rows 8 [x,y,z,w,u,v] []) :
    readKeys a [12,13] = pieces (mat u).chunk ++ pieces (mat v).chunk ∧
    Sql.whole (Spec.take a [12,13]) =
      [(8,(mat x).chunk),(9,(mat y).chunk),(10,(mat z).chunk),(11,(mat w).chunk)] := by
  constructor
  · unfold readKeys
    rw [h]
    simp [rows,Sql.value,dictGet]
  · unfold Sql.whole
    have ord : Sql.ordered [11,10,9,8] = [8,9,10,11] := by simp [Sql.ordered,List.mergeSort]
    simp [Spec.take,h,rows,Sql.names,ord,Sql.value,dictGet]

def valBlock (x : Bytes) : Block := Receiver.ofBytes 8320 (unbytes (mat x).chunk)

theorem val_eq (x : Bytes) (h : x.length = 2192) :
    bytes 1040 (valBlock x) = (mat x).chunk :=
  encode_back _ _ _ (by simp [mat,Spec.cut,slice,h]) rfl

def withdrawn : Journal := [some (.issue [12,13]),some .fetch]
def payout (u v : Bytes) := pieces (mat u).chunk ++ pieces (mat v).chunk
def labelPair (lab : Nat) : Labels := ⟨BitVec.ofNat 64 lab,BitVec.ofNat 64 (lab+1)⟩
def dataBytes (seed : Bytes) := unbytes (slice seed 0 1040)

theorem six (seed : Bytes) (len : seed.length = 2272)
    (lab depth : Nat) (oa ob : Option Opening) (fit : lab+1 < 2^64)
    (s : State) (da : s.dev s.alice = some (newDev seed lab depth .alice oa))
    (db : s.dev s.bob = some (newDev seed lab depth .bob ob))
    (x y z w u v : Bytes)
    (sizes : ∀ a ∈ [x,y,z,w,u,v], a.length = 2192) :
    ∃ js ys t batch,
      Exchanges (newDev seed lab depth .alice oa) 8 [x,y,z,w,u,v] js ys ∧
      play s (js ++ [withdrawn]) = some (t,ys ++ [none]) ∧
      t.hold = some (batch,true) ∧ batch.keys = payout u v ∧ batch.keys.length = 64 ∧
      batch.names = [12,13] ∧ t.site = s.site ∧
      t.epoch = s.epoch ∧
      (∃ left right, t.dev t.alice = some left ∧ t.dev t.bob = some right ∧
        settings left = settings (newDev seed lab depth .alice oa) ∧
        settings right = settings (newDev seed lab depth .bob ob) ∧
        left.chunks = [(11,(mat w).chunk),(10,(mat z).chunk),(9,(mat y).chunk),(8,(mat x).chunk)] ∧
        right.chunks = left.chunks) ∧
      Reserved t (labelPair lab) (dataBytes seed)
        (valBlock x) (valBlock y) (valBlock z) (valBlock w) := by
  obtain ⟨js,ys,r,a,b,chain,played,ra,rb,aligned,tab,label,data,site,sa,sb,ep⟩ :=
    all_trips [x,y,z,w,u,v] s _ _ 8 da db (init_aligned seed len lab depth oa ob)
      (by decide) (by simp) sizes
  obtain ⟨t,both,ta,tb,hold,st,et⟩ := takeBoth r a b ra rb aligned.chunks
  obtain ⟨keys,table⟩ := postTable a x y z w u v tab
  refine ⟨js,ys,t,_,chain,play_append _ _ _ _ _ _ _ played both,hold,keys,?_,rfl,
    st.trans site,et.trans ep,⟨_,_,ta,tb,sa,sb,?_,?_⟩,Spec.take a [12,13],ta,?_,?_,?_,?_⟩
  · change (readKeys a [12,13]).length = 64
    rw [keys]
    simp [pieces]
  · change a.chunks = rows 8 [x,y,z,w,u,v] [] at tab
    simp [Spec.take,tab,rows]
  · simp [Spec.take,aligned.chunks]
  · change a.label = lab at label
    simp [Spec.take,labelsFor,label,labelPair]
  · change a.dataKey = slice seed 0 1040 at data
    simp [Spec.take,data,dataBytes,octets,unbytes,Function.comp_def]
  · change a.label = lab at label
    change a.label + 1 < 2^64
    rw [label]; exact fit
  · rw [table,val_eq x (sizes x (by simp)),val_eq y (sizes y (by simp)),
      val_eq z (sizes z (by simp)),val_eq w (sizes w (by simp))]
    rfl


def publish (q : Commit.Request) : Journal := [some (.spend q),none]

theorem paid (t : State) (batch : Batch) (row : SiteRow) (q : Commit.Request)
    (site : t.site = some row) (held : t.hold = some (batch,true))
    (kind : q.kind = 2) (ok : Commit.permits (ledgerOf row) q = true)
    (nd : row.spent.Nodup) :
    ∃ u, play t [publish q] = some (u,[some (.batch batch)]) ∧
      u.dev = t.dev ∧ u.hold = none ∧ u.epoch = t.epoch ∧
      ∃ r, u.site = some r ∧ r.spent = Commit.blocks q ++ row.spent := by
  have success : ∃ r, siteApply row q = some r ∧ r.spent = Commit.blocks q ++ row.spent := by
    unfold siteApply
    rw [Commit.transaction_exact _ _ nd,ok]
    simp [Commit.written,kind,writeBack,ledgerOf]
  obtain ⟨r,z,spent⟩ := success
  simp [publish,play,replay,event,perform,site,held,z,spent]

def changeEpoch (s : State) : Journal :=
  [some .takeOver,some (.adopt s.alice.next),some (.adopt s.bob.next),
    some .activate,some .resume,some .advance,none]

def activeA (a : Device) (x y z : Bytes) :=
  {Spec.heir mathematical a x y z .alice with opening := none, locked := false}
def activeB (b : Device) (x y z : Bytes) :=
  {Spec.heir mathematical b x y z .bob with phase := 0}

def reserve (x y z w : Bytes) : Table := [(11,w),(10,z),(9,y),(8,x)]

theorem rotate_play (s : State) (a b : Device) (x y z w : Bytes)
    (da : s.dev s.alice = some a) (db : s.dev s.bob = some b)
    (al : a.chunks = reserve x y z w) (bo : b.chunks = a.chunks) :
    ∃ t, play s [offer,changeEpoch s] =
      some (t,[some (.document (Spec.ticket mathematical a w)),some (.epoch (s.epoch+1))]) ∧
      t.dev t.alice = some (activeA a x y z) ∧
      t.dev t.bob = some (activeB b x y z) ∧ t.epoch = s.epoch+1 := by
  have blocks : (Sql.whole a).take 4 = [(8,x),(9,y),(10,z),(11,w)] := by
    have ord : Sql.ordered [11,10,9,8] = [8,9,10,11] := by simp [Sql.ordered,List.mergeSort]
    simp [Sql.whole,al,reserve,Sql.names,ord,Sql.value,dictGet]
  unfold State.alice at da
  unfold State.bob at db
  simp [offer,changeEpoch,play,replay,event,perform,State.alice,State.bob,State.withDev,da,db,
    put,Ref.next,blocks,Spec.closing,bo,al,reserve,Sql.value,dictGet,activeA,activeB]

theorem active_next (seed : Bytes) (lab depth : Nat) (oa ob : Option Opening)
    (a b : Device) (x y z : Bytes)
    (sa : settings a = settings (newDev seed lab depth .alice oa))
    (sb : settings b = settings (newDev seed lab depth .bob ob)) :
    let next := mathematical.secret (Spec.pads x y z)
    activeA a x y z = newDev next (lab+1) (depth+1) .alice none ∧
    activeB b x y z = newDev next (lab+1) (depth+1) .bob none := by
  simp only [settings,newDev,freshDevice,Prod.mk.injEq] at sa sb
  obtain ⟨l,d,_,c,f,g,h⟩ := sa
  obtain ⟨l',d',_,c',f',g',h'⟩ := sb
  simp [activeA,activeB,Spec.heir,l,d,c,f,g,h,l',d',c',f',g',h',newDev,freshDevice]

theorem handoff (x y z : Bytes) (hx : x.length = 2192) (hy : y.length = 2192)
    (hz : z.length = 2192) :
    let nv := mathematical.secret (Spec.pads (mat x).chunk (mat y).chunk (mat z).chunk)
    nv.length = 2272 ∧ nv = Transfer.pack (heirKey (valBlock x) (valBlock y) (valBlock z)) := by
  constructor
  · simp [mathematical,Spec.pads,mat,Spec.cut,slice,hx,hy,hz]
  · rw [← val_eq x hx,← val_eq y hy,← val_eq z hz,crypto_eq,packed_bytes,bundle_layout]
    exact (secret_layout _).1

theorem fuse (js : List Journal) (ys : List (Option Shown)) (s t u : State)
    (a b : Journal) (out : Shown)
    (first : play s (js ++ [a]) = some (t,ys ++ [none]))
    (second : play t [b] = some (u,[some out])) :
    play s (js ++ [a ++ b]) = some (u,ys ++ [some out]) := by
  induction js generalizing s ys with
  | nil =>
    simp only [List.nil_append,play] at first
    cases h : replay (s,[]) a with
    | none => simp [h] at first
    | some v =>
      obtain ⟨z,os⟩ := v
      simp [h] at first
      have len := congrArg List.length first.2
      simp at len
      subst ys
      obtain ⟨rfl,eq⟩ := first
      simp at eq
      subst os
      simp only [List.nil_append,play] at second ⊢
      unfold replay at h second ⊢
      rw [List.foldlM_append,h]
      exact second
  | cons j js ih =>
    simp only [List.cons_append,play] at first ⊢
    cases h : replay (s,[]) j with
    | none => simp [h] at first
    | some z =>
      obtain ⟨w,oo⟩ := z
      cases p : play w (js ++ [a]) with
      | none => simp [h,p] at first
      | some v =>
        obtain ⟨m,xs⟩ := v
        simp [h,p] at first
        obtain ⟨rfl,e⟩ := first
        cases ys with
        | nil =>
          have r : xs ≠ [] := by
            intro emp
            subst xs
            cases js <;> simp [play,Option.bind_eq_some_iff] at p
          simp_all
        | cons y ys =>
          simp at e
          obtain ⟨rfl,rfl⟩ := e
          simp [ih ys w p]

def broadcast (i : Nat) (x : Bytes) : Log :=
  [.frame (word i ++ slice x 1088 2176 ++ slice x 2176 2192),
   .answer (word i ++ (mat x).ack)]

def traffic (i : Nat) : List Bytes → Log
  | [] => []
  | x::xs => broadcast i x ++ traffic (i+1) xs

theorem projection {a i xs js ys} (ex : Exchanges a i xs js ys) :
    js.length = 3*xs.length ∧ ys.length = 3*xs.length ∧
    visibleLog false ys = traffic i xs := by
  induction ex with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | @more a i x xs p js ys m tail ih =>
    obtain ⟨j,y,h⟩ := ih
    refine ⟨?_,?_,?_⟩
    · simp [trip,j]; omega
    · simp [outputs,y]; omega
    · rw [vis_append,h,traffic]
      rfl

def StartPair (s : State) (seed : Bytes) (lab depth : Nat) :=
  s.dev s.alice = some (newDev seed lab depth .alice none) ∧
  s.dev s.bob = some (newDev seed lab depth .bob none)

def transferSeed (x y z : Bytes) :=
  Transfer.pack (heirKey (valBlock x) (valBlock y) (valBlock z))

theorem epoch_journal (seed : Bytes) (len : seed.length = 2272)
    (lab depth : Nat) (fit : lab+1 < 2^64)
    (s : State) (ready : StartPair s seed lab depth)
    (x y z w u v : Bytes)
    (sizes : ∀ a ∈ [x,y,z,w,u,v], a.length = 2192)
    (row : SiteRow) (site : s.site = some row) (nd : row.spent.Nodup)
    (q : Commit.Request) (kind : q.kind = 2) (names : q.names = [12,13])
    (depthOk : q.point.epoch = depth) (ok : Commit.permits (ledgerOf row) q = true) :
    ∃ js ys mid batch endState,
      Exchanges (newDev seed lab depth .alice none) 8 [x,y,z,w,u,v] js ys ∧
      js.length = 18 ∧ ys.length = 18 ∧
      play s (js ++ [withdrawn ++ publish q]) = some (mid,ys ++ [some (.batch batch)]) ∧
      batch.keys = payout u v ∧ batch.keys.length = 64 ∧ batch.names = [12,13] ∧
      (∃ r, mid.site = some r ∧ r.spent = [(depth,12),(depth,13)] ++ row.spent) ∧
      (∃ out, play s ((js ++ [withdrawn ++ publish q]) ++ [offer,changeEpoch mid]) =
        some (endState,out) ∧ out.length = 21 ∧
        (∃ ticket, out = ys ++ [some (.batch batch),some (.document ticket),
            some (.epoch (s.epoch+1))]) ∧
        visibleLog false out = traffic 8 [x,y,z,w,u,v] ++
          [document (labelPair lab) (dataBytes seed) (valBlock x) (valBlock y) (valBlock z) (valBlock w)]) ∧
      endState.epoch = s.epoch+1 ∧ (transferSeed x y z).length = 2272 ∧
      StartPair endState (transferSeed x y z) (lab+1) (depth+1) := by
  obtain ⟨js,ys,t,batch,ex,pre,hold,keys,sz,ns,st,et,⟨a,b,ta,tb,sa,sb,al,bo⟩,_⟩ :=
    six seed len lab depth none none fit s ready.1 ready.2 x y z w u v sizes
  obtain ⟨mid,last,dev,_,ep,r,rsite,spent⟩ :=
    paid t batch row q (st.trans site) hold kind ok nd
  have joined := fuse js ys s t mid withdrawn (publish q) (.batch batch) pre last
  have ma : mid.dev mid.alice = some a := by rw [dev,State.alice,ep]; exact ta
  have mb : mid.dev mid.bob = some b := by rw [dev,State.bob,ep]; exact tb
  obtain ⟨endState,rot,ea,eb,increment⟩ := rotate_play mid a b (mat x).chunk
    (mat y).chunk (mat z).chunk (mat w).chunk ma mb al bo
  have hx := sizes x (by simp)
  have hy := sizes y (by simp)
  have hz := sizes z (by simp)
  have hw := sizes w (by simp)
  obtain ⟨hl,hn⟩ := handoff x y z hx hy hz
  obtain ⟨left,right⟩ := active_next seed lab depth none none a b (mat x).chunk
    (mat y).chunk (mat z).chunk sa sb
  obtain ⟨lj,ly,vis⟩ := projection ex
  refine ⟨js,ys,mid,batch,endState,ex,lj,ly,joined,keys,sz,ns,⟨r,rsite,?_⟩,
    ⟨_,play_append _ _ _ _ _ _ _ joined rot,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [spent,Commit.blocks,names,depthOk]; rfl
  · simp at ly
    simp [ly]
  · rw [ep,et,List.append_assoc]; exact ⟨_,rfl⟩
  · have ka : a.dataKey = octets (dataBytes seed) := by
      have e := congrArg (fun t => t.2.2.1) sa
      change a.dataKey = slice seed 0 1040 at e
      simp [e,dataBytes,unbytes,octets,Function.comp_def]
    have la : a.label = lab := congrArg Prod.fst sa
    have dk : (dataBytes seed).length = 1040 := by simp [dataBytes,unbytes,slice,len]
    have ticket := (documents_eq a _ dk ka (by rw [la]; exact fit)
      (valBlock x) (valBlock y) (valBlock z) (valBlock w)).1
    rw [val_eq w hw] at ticket
    have labEq : labelsFor a = labelPair lab := by simp [labelsFor,labelPair,la]
    rw [labEq] at ticket
    rw [vis_append,vis_append,vis,crypto_eq,ticket]
    rfl
  · rw [increment,ep,et]
  · unfold transferSeed; rw [← hn]; exact hl
  · rw [ea,left,hn]; rfl
  · rw [eb,right,hn]; rfl

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch.Fixture
