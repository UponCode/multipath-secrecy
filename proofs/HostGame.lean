import HostChance
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Transfer
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words Tape)
theorem undo (a b : Host.Bytes) (h : b.length = a.length) :
    xorBytes a (xorBytes a b) = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [xorBytes]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have e := ih ys h
      unfold xorBytes at *
      simp only [List.zipWith_cons_cons, ← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor,e]
def wire (bs : Receiver.Bytes) : Host.Bytes := bs.map UInt8.ofBitVec
def draws (n : Nat) := (byteKeys n).map wire
theorem support (n : Nat) (b : Host.Bytes) : b ∈ draws n ↔ b.length = n := by
  rw [draws,List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    simpa [wire] using (byte_support n x).mp h
  · intro h
    refine ⟨b.map UInt8.toBitVec,(byte_support _ _).mpr (by simpa using h),?_⟩
    simp [wire,Function.comp_def]
theorem nodup (n : Nat) : (draws n).Nodup := by
  unfold draws List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (byte_nodup n)
  intro x y h e
  apply h
  simpa [wire,Function.comp_def] using congrArg (List.map UInt8.toBitVec) e
theorem uniform (a : Host.Bytes) (n : Nat) (ha : a.length = n) (f : Host.Bytes → Nat) :
    mass (draws n) (fun b => f (xorBytes a b)) = mass (draws n) f := by
  have inv (b) (hb : b ∈ draws n) := undo a b (((support n b).mp hb).trans ha.symm)
  have mem (b) (hb : b ∈ draws n) : xorBytes a b ∈ draws n := by
    rw [support,xorBytes,List.length_zipWith,ha,(support n b).mp hb,Nat.min_self]
  have nd : ((draws n).map (xorBytes a)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (nodup n)
    intro b c hb hc ne eq
    exact ne ((inv b hb).symm.trans ((congrArg (xorBytes a) eq).trans (inv c hc)))
  have pm : ((draws n).map (xorBytes a)).Perm (draws n) := by
    rw [List.perm_ext_iff_of_nodup nd (nodup n)]
    intro b
    rw [List.mem_map]
    exact ⟨fun ⟨x,h,e⟩ => e ▸ mem x h,fun h => ⟨_,mem b h,inv b h⟩⟩
  rw [← mass_map]
  exact (pm.map f).sum_nat
theorem split (a b : Nat) (f : Host.Bytes → Nat) :
    mass (draws (a+b)) f =
    mass (draws a) (fun u => mass (draws b) (fun v => f (u ++ v))) := by
  simp only [draws,byteKeys,mass_map]
  generalize h : 8 * (a + b) = n
  rw [Nat.mul_add] at h
  subst n
  rw [KeyGrowth.mass_split]
  apply mass_congr; intro x
  apply mass_congr; intro y
  rw [toBytes_split a b _ rfl rfl,KeyGrowth.outOf_joinKey,KeyGrowth.padOf_joinKey]
  simp only [wire,List.map_append]
def route (right : Bool) (pair : Host.Bytes × Host.Bytes) :=
  if right then pair.2 else pair.1
theorem layout (C : Crypto) (key pad : Host.Bytes) (i : Nat) (u v w : Host.Bytes)
    (hu : u.length = 1088) (hv : v.length = 1088) (hw : w.length = 16) :
    Spec.frames C key pad i (u ++ (v ++ w)) =
      (word i ++ v ++ w,word i ++ xorBytes u v ++ xorBytes (C.roundTag key pad u) w) := by
  have d : (u ++ (v ++ w)).drop 1088 = v ++ w := by rw [← hu,List.drop_left]
  have t : (u ++ (v ++ w)).take 1088 = u := by rw [← hu,List.take_left]
  have p : (v ++ w).take 1088 = v := by rw [← hv,List.take_left]
  have q : (u ++ (v ++ w)).drop 2176 = w := by
    rw [show 2176 = 1088 + 1088 from rfl, ← List.drop_drop,d,← hv,List.drop_left]
  simp only [Spec.frames,slice,List.drop_zero,t,d,q,
    show 2176 - 1088 = 1088 from rfl,show 2192 - 2176 = 16 from rfl,p,
    List.take_of_length_le (Nat.le_of_eq hw)]
def Sized (C : Crypto) := ∀ k p u : Host.Bytes, k.length = 1104 → p.length = 16 →
  u.length = 1088 → (C.roundTag k p u).length = 16
theorem one_route (C : Crypto) (sz : Sized C) (k p : Host.Bytes)
    (hk : k.length = 1104) (hp : p.length = 16) (i : Nat) (right : Bool)
    (F : Host.Bytes → Host.Bytes → Nat) :
    mass (draws 2192) (fun s => F (s.take 1088) (route right (Spec.frames C k p i s))) =
    mass (draws 1088) (fun u => mass (draws 1104) (fun v => F u (word i ++ v))) := by
  rw [split 1088 1104]
  apply mass_congr_mem; intro u hu
  have a := (support _ _).mp hu
  rw [split 1088 16,split 1088 16]
  let G := fun v w : Host.Bytes => F u (word i ++ (v ++ w))
  have eq (v w : Host.Bytes) (b : v.length = 1088) (c : w.length = 16) :
      F ((u ++ (v ++ w)).take 1088) (route right (Spec.frames C k p i (u ++ (v ++ w)))) =
        if right then G (xorBytes u v) (xorBytes (C.roundTag k p u) w) else G v w := by
    rw [layout C k p i u v w a b c,show (u ++ (v ++ w)).take 1088 = u by rw [← a,List.take_left]]
    cases right <;> simp [G,route,List.append_assoc]
  refine Eq.trans (b := mass (draws 1088) (fun v => mass (draws 16) (fun w =>
    if right then G (xorBytes u v) (xorBytes (C.roundTag k p u) w) else G v w))) ?_ ?_
  · apply mass_congr_mem; intro v hv
    apply mass_congr_mem; intro w hw
    exact eq v w ((support _ _).mp hv) ((support _ _).mp hw)
  cases right with
  | false => rfl
  | true =>
    simp only [ite_true]
    rw [uniform u 1088 a (fun v => mass (draws 16) (fun w => G v (xorBytes (C.roundTag k p u) w)))]
    apply mass_congr; intro v
    exact uniform _ _ (sz k p u hk hp a) (G v)
def packedPool (ps : Pool 16) : Host.Bytes := ps.flatMap fun v => wire (toBytes 16 v.2)
theorem poolLaw (ns : List Nat) (f : Host.Bytes → Nat) :
    mass (stocks 16 ns) (fun ps => f (packedPool ps)) =
      mass (draws (ns.length * 16)) f := by
  induction ns generalizing f with
  | nil =>
    rw [show ([] : List Nat).length * 16 = 0 by rfl]
    rfl
  | cons i ns ih =>
    rw [stock_sum,List.length_cons,Nat.succ_mul ns.length 16,Nat.add_comm (ns.length*16) 16,split]
    unfold draws byteKeys
    rw [mass_map,mass_map]
    apply mass_congr; intro v
    exact ih (fun b => f (wire (toBytes 16 v) ++ b))
def pack (k : Full) := wire k.1 ++ (wire k.2.1 ++ packedPool k.2.2)
theorem seedLaw (f : Host.Bytes → Nat) :
    mass fullKeys (fun k => f (pack k)) = mass (draws 2272) f := by
  rw [fullKeys,mass_pairs,split 1040 1232,draws,mass_map]
  apply mass_congr; intro a
  rw [seeds,mass_pairs,split 1104 128,draws,mass_map]
  apply mass_congr; intro b
  exact poolLaw Octet.up (fun z => f (wire a ++ (wire b ++ z)))
theorem provisionLaw (client purpose label limit starts sessions : Nat) (e : Env)
    (F : Process → Nat) :
    mass fullKeys (fun k => F (provisioned client purpose label limit starts sessions
      {e with coins := [pack k]})) =
    mass (draws 2272) (fun b => F (provisioned client purpose label limit starts sessions
      {e with coins := [b]})) :=
  seedLaw (fun b => F (provisioned client purpose label limit starts sessions {e with coins := [b]}))
/-- An application block is used once. Its remaining 64 bytes carry
the unused pad, the ACK and both child masks. -/
def visible (u frame : Host.Bytes) (i : Nat) (payload : Host.Bytes) :=
  (frame,word i ++ (Spec.cut u).ack,u.drop 1024,pieces payload)
abbrev Observation := Host.Bytes × Host.Bytes × Host.Bytes × List Host.Bytes
theorem pieces_cut (x y : Host.Bytes) (hx : x.length = 1024) :
    pieces (Spec.cut (x ++ y)).chunk = pieces x := by
  unfold pieces
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  simp only [Spec.cut,slice,List.drop_zero,Nat.sub_zero]
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega),
    List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by
      rw [List.length_drop]; omega)]
theorem suffix (x y : Host.Bytes) (hx : x.length = 1024) (i : Nat) :
    (word i ++ (Spec.cut (x ++ y)).ack,(x ++ y).drop 1024) =
    (word i ++ slice y 16 32,y) := by
  have a : (x ++ y).drop 1024 = y := by rw [← hx,List.drop_left]
  simp only [Spec.cut,slice,a]
  rw [show 1040 = 1024+16 from rfl,← List.drop_drop,a]
structure Issue where
  k : Host.Bytes
  p : Host.Bytes
  name : Nat
  right : Bool
  hk : k.length = 1104
  hp : p.length = 16
  app : 12 ≤ name
def experiment (C : Crypto) (v : Issue) (ideal : Bool) (F : Observation → Nat) :=
  mass (draws 2192) fun s =>
    let u := s.take 1088
    let frame := route v.right (Spec.frames C v.k v.p v.name s)
    mass (draws 1024) fun z =>
      F (visible u frame v.name (if ideal then z else (Spec.cut u).chunk))
theorem replace_issue (C : Crypto) (sz : Sized C) (v : Issue) (F : Observation → Nat) :
    experiment C v false F = experiment C v true F := by
  let g := fun (ideal : Bool) (u frame : Host.Bytes) =>
    mass (draws 1024) fun z =>
      F (visible u frame v.name (if ideal then z else (Spec.cut u).chunk))
  change mass _ (fun s => g false (s.take 1088) (route v.right (Spec.frames C v.k v.p v.name s))) =
    mass _ (fun s => g true (s.take 1088) (route v.right (Spec.frames C v.k v.p v.name s)))
  rw [one_route C sz v.k v.p v.hk v.hp v.name v.right (g false),
      one_route C sz v.k v.p v.hk v.hp v.name v.right (g true)]
  rw [mass_swap (draws 1088),mass_swap (draws 1088)]
  apply mass_congr; intro f
  rw [split 1024 64,split 1024 64,mass_swap (draws 1024),mass_swap (draws 1024)]
  apply mass_congr; intro y
  unfold g
  conv => rhs; rw [mass_swap]
  apply mass_congr_mem; intro x hx
  apply mass_congr_mem; intro z hz
  have a := (support _ _).mp hx
  have b := (support _ _).mp hz
  have e := (suffix x y a v.name).trans (suffix z y b v.name).symm
  simp only [visible,Bool.false_eq_true,ite_false,ite_true,pieces_cut x y a]
  exact congrArg (fun t => F (word v.name ++ f,t.1,t.2,pieces x)) e
/-- The next round configuration can depend on all previous observations.
This is an issued-block experiment, not a model of arbitrary controller commands. -/
def series (C : Crypto) (choose : List Observation → Issue) (test : List Observation → Bool)
    (ideal : Bool) : Nat → List Observation → Nat
  | 0, hist => flag (test hist)
  | n+1, hist => experiment C (choose hist) ideal (fun o =>
      series C choose test ideal n (o::hist))
theorem adaptive (C : Crypto) (sz : Sized C) (choose : List Observation → Issue)
    (test : List Observation → Bool) (n : Nat) (hist : List Observation) :
    series C choose test false n hist = series C choose test true n hist := by
  induction n generalizing hist with
  | zero => rfl
  | succ n ih =>
    rw [series,series,replace_issue C sz]
    exact congrArg (experiment C (choose hist) true) (funext fun o => ih (o::hist))
theorem comm (x y : Host.Bytes) : xorBytes x y = xorBytes y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons x xs ih =>
    cases y with
    | nil => rfl
    | cons y ys =>
      change (x ^^^ y)::xorBytes xs ys = (y ^^^ x)::xorBytes ys xs
      rw [UInt8.xor_comm,ih]
theorem join_layout (i : Nat) (x y a b : Host.Bytes)
    (hx : x.length = 1088) (hy : y.length = 1088) (ha : a.length = 16) (hb : b.length = 16) :
    Spec.join (word i ++ x ++ a) (word i ++ y ++ b) =
      some (number (word i),xorBytes x y,xorBytes a b) := by
  have wl : (word i).length = 4 := by simp [word]
  have t (u v : Host.Bytes) : slice (word i ++ u ++ v) 0 4 = word i := by
    simp only [slice,List.drop_zero,List.append_assoc]
    exact List.take_left (l₁ := word i) (l₂ := u ++ v) |>.trans rfl
  have m (u v : Host.Bytes) (h : u.length = 1088) :
      slice (word i ++ u ++ v) 4 1092 = u := by
    simp only [slice,List.append_assoc,show 1092-4 = 1088 from rfl]
    rw [← wl,List.drop_left,← h,List.take_left]
  have d (u v : Host.Bytes) (h : u.length = 1088) : (word i ++ u ++ v).drop 1092 = v := by
    rw [show 1092 = (word i ++ u).length by simp [wl,h],List.drop_left]
  simp only [Spec.join,t,m x a hx,m y b hy,d x a hx,d y b hy,List.length_append,wl,hx,hy,ha,hb]
  rfl
theorem sent_join (C : Crypto) (sz : Sized C) (v : Issue) (s : Host.Bytes)
    (hs : s.length = 2192) :
    let z := Spec.frames C v.k v.p v.name s
    Spec.join z.1 z.2 = some (number (word v.name),s.take 1088,
      C.roundTag v.k v.p (s.take 1088)) := by
  let u := s.take 1088
  let y := (s.drop 1088).take 1088
  let w := (s.drop 1088).drop 1088
  have hu : u.length = 1088 := by simp [u,hs]
  have hy : y.length = 1088 := by simp [y,hs]
  have hw : w.length = 16 := by simp [w,hs]
  have l := layout C v.k v.p v.name u y w hu hy hw
  have b : u ++ (y ++ w) = s := by simp only [u,y,w,List.take_append_drop]
  rw [b] at l
  have ht := sz v.k v.p u v.hk v.hp hu
  simp only [l]
  rw [join_layout _ _ _ _ _ hy (by simp [xorBytes,hu,hy]) hw (by simp [xorBytes,ht,hw]),
    comm u y,undo y u (hu.trans hy.symm),comm (C.roundTag v.k v.p u) w,
    undo w _ (ht.trans hw.symm)]
theorem issued (C : Crypto) (sz : Sized C) (v : Issue) (s : Host.Bytes)
    (hs : s.length = 2192) (d : Device) (key : d.roundKey = v.k)
    (name : number (word v.name) = v.name) (floor : d.floor < v.name)
    (mask : Sql.value d.masks v.name = some v.p) :
    let z := Spec.frames C v.k v.p v.name s
    let u := s.take 1088
    ∃ claimed, Spec.join z.1 z.2 = some (v.name,u,claimed) ∧
      (Spec.receive C d v.name u claimed).1 = some (word v.name ++ (Spec.cut u).ack) ∧
      (Spec.receive C d v.name u claimed).2.chunks = (v.name,(Spec.cut u).chunk)::d.chunks := by
  refine ⟨C.roundTag v.k v.p (s.take 1088),?_,?_⟩
  · simpa only [name] using sent_join C sz v s hs
  · simp [Spec.receive,Nat.not_le.mpr floor,mask,key,Spec.grant]
/-- One draw funds one epoch, possibly many adaptive commands. -/
structure Setup where
  client : Nat
  purpose : Nat
  label : Nat
  limit : Nat
  starts : Nat
  sessions : Nat
  env : Env
def Setup.init (s : Setup) (b : Host.Bytes) :=
  provisioned s.client s.purpose s.label s.limit s.starts s.sessions {s.env with coins := [b]}
structure Driver (Y : Type) (r l : Nat) where
  init : Y
  /-- The host starts from the real provisioner. Y stores the observation
  and scheduling state. The step is the actual command interpreter. -/
  schedule : Bool → Y → Random r l → List (List Host.Bytes)
  client : Bool → Y → Peer
  update : Bool → Y → List Shown → Random r l → Sum Bool Y
  finish : Y → Bool
variable {Y X : Type} {r l : Nat}
def Driver.step (d : Driver Y r l) (C : Crypto) (side : Bool) (h : Process × Y)
    (c : Random r l) : Sum Bool (Process × Y) :=
  let script := (d.client side h.2).script C (d.schedule side h.2 c) h.1 []
  let run := h.1.history C script
  match d.update side h.2 run.2 c with
  | .inl b => .inl b
  | .inr y => .inr (run.1,y)
def Driver.run (d : Driver Y r l) (C : Crypto) (side : Bool) :
    {n : Nat} → Process × Y → Tape (Random r l) n → Bool
  | _, h, .nil => d.finish h.2
  | _, h, .cons c cs => match d.step C side h c with
    | .inl b => b
    | .inr z => d.run C side z cs
def Driver.count (d : Driver Y r l) (C : Crypto) (s : Setup) (side : Bool) (n : Nat) :=
  mass (draws 2272) fun b => mass (WC.tapes (randoms r l) n) fun cs =>
    flag (d.run C side (s.init b,d.init) cs)
abbrev Game (X : Type) (r l : Nat) := Chain Full X (Random r l)
/-- Only a one-epoch obligation. The relation need not preserve private
state literally. A game alarm may dominate either host result. -/
structure Local (d : Driver Y r l) (C : Crypto) (s : Setup) (t : Game X r l)
    (x0 : X) (side : Bool) (order : Bool → Bool → Prop) where
  rel : Process × Y → Full → X → Prop
  init : ∀ k ∈ fullKeys, rel (s.init (pack k),d.init) k x0
  stop : ∀ h k x, rel h k x → order (d.finish h.2) (t.finish x)
  next : ∀ h k x, rel h k x → ∀ c ∈ randoms r l,
    match d.step C side h c, t.step side x k c with
    | .inl a, .inl b => order a b
    | .inr z, .inr (k',x') => rel z k' x'
    | .inr _, .inl b => ∀ a, order a b
    | .inl a, .inr _ => ∀ b, order a b
variable {d : Driver Y r l} {C : Crypto} {s : Setup} {t : Game X r l}
  {x0 : X} {side : Bool} {order : Bool → Bool → Prop}
theorem Local.path (L : Local d C s t x0 side order) {n : Nat}
    (cs : Tape (Random r l) n) (mem : cs ∈ WC.tapes (randoms r l) n)
    (h k x) (hr : L.rel h k x) : order (d.run C side h cs) (t.run side k x cs) := by
  induction cs generalizing h k x with
  | nil => exact L.stop h k x hr
  | @cons n c cs ih =>
    rw [WC.tapes] at mem
    obtain ⟨z,hz,hs⟩ := List.mem_flatMap.mp mem
    obtain ⟨tail,ht,eq⟩ := List.mem_map.mp hs
    cases eq
    have e := L.next h k x hr c hz
    rw [Driver.run,Chain.run]
    cases a : d.step C side h c <;> cases b : t.step side x k c <;>
      simp only [a,b,follow] at e ⊢
    · exact e
    · exact e _
    · exact e _
    · exact ih ht _ _ _ e
theorem mono {A : Type} (xs : List A) {f g : A → Nat} (h : ∀ a ∈ xs, f a ≤ g a) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
def up (a b : Bool) := flag a ≤ flag b
def down (a b : Bool) := flag b ≤ flag a
local notation "docScale" => (2^128 * R 1024 16 * List.length (words 512))
local notation "docFee" => (R 1024 16 * List.length (words 512) + 8*(2^128*R 1024 16))
variable {cfg : Config} {q : Controller X r l} {make : X → Choice X} {test : X → Bool}
theorem upper (L : Local d C s (machine cfg q make test) x0 side up) (n : Nat) :
    d.count C s side n ≤ (machine cfg q make test).score n side x0 := by
  unfold Driver.count
  rw [← seedLaw]
  simp only [Chain.score,machine]
  apply mono fullKeys; intro k hk
  apply mono (WC.tapes (randoms r l) n); intro cs hc
  exact L.path cs hc _ _ _ (L.init k hk)
theorem lower (L : Local d C s (machine cfg q make test) x0 side down) (n : Nat) :
    (machine cfg q make test).score n side x0 ≤ d.count C s side n := by
  unfold Driver.count
  rw [← seedLaw]
  simp only [Chain.score,machine]
  apply mono fullKeys; intro k hk
  apply mono (WC.tapes (randoms r l) n); intro cs hc
  exact L.path cs hc _ _ _ (L.init k hk)
def price (cfg : Config) (r l n : Nat) :=
  n * (docScale * charge cfg r l + scale * docFee) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)
theorem alarm (strict : cfg.strict = true)
    (L : Local d C s (machine cfg q make (fun _ => false)) x0 false up) (n : Nat) :
    scale * docScale * d.count C s false n ≤ price cfg r l n :=
  by
    have h := stream_alarm cfg q make strict n x0
    simp only [machine] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ (upper L n)) h
theorem distinguish (strict : cfg.strict = true) (a b : Bool)
    (A : Local d C s (machine cfg q make test) x0 a up)
    (B : Local d C s (machine cfg q make test) x0 b down) (n : Nat) :
    scale * docScale * d.count C s a n ≤
      scale * docScale * d.count C s b n + price cfg r l n := by
  have h := lifetime_stream cfg q make test strict n a b x0
  simp only [machine] at h
  have u := upper A n
  have v := lower B n
  simp only [machine] at u v
  exact Nat.le_trans (Nat.mul_le_mul_left _ u)
    (Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_left _ v) (Nat.le_refl _)))
theorem word_number (i : Nat) (hi : i < 4294967296) : number (word i) = i := by
  simp [number,word,List.range_succ]
  omega
structure Ready extends Issue where
  device : Device
  key : device.roundKey = k
  range : name < 4294967296
  floor : device.floor < name
  mask : Sql.value device.masks name = some p
/-- Actual byte join and receiver. The observation includes the complete
unused suffix for subsequent computations, never the other route. -/
def read (C : Crypto) (v : Ready) (s : Host.Bytes) : Option Observation := do
  let fs := Spec.frames C v.k v.p v.name s
  let (i,u,tag) ← Spec.join fs.1 fs.2
  let (reply,d) := Spec.receive C v.device i u tag
  let ack ← reply
  let (_,b) ← d.chunks.head?
  return (route v.right fs,ack,u.drop 1024,pieces b)
theorem read_eq (C : Crypto) (sz : Sized C) (v : Ready) (s : Host.Bytes)
    (hs : s.length = 2192) :
    read C v s = some (visible (s.take 1088)
      (route v.right (Spec.frames C v.k v.p v.name s)) v.name (Spec.cut (s.take 1088)).chunk) := by
  obtain ⟨claimed,join,ack,ch⟩ := issued C sz v.toIssue s hs v.device v.key
    (word_number v.name v.range) v.floor v.mask
  simp only [read,join,Option.bind_eq_bind,Option.bind,ack,ch,List.head?_cons]
  rfl
def byteRun (C : Crypto) (choose : List Observation → Ready) (test : List Observation → Bool) :
    Nat → List Observation → Nat
  | 0, hist => flag (test hist)
  | n+1, hist => mass (draws 2192) fun s =>
    match read C (choose hist) s with
    | none => 0
    | some o => byteRun C choose test n (o::hist)
theorem byte_secret (C : Crypto) (sz : Sized C) (choose : List Observation → Ready)
    (test : List Observation → Bool) (n : Nat) (hist : List Observation) :
    (draws 1024).length ^ n * byteRun C choose test n hist =
      series C (fun h => (choose h).toIssue) test true n hist := by
  rw [← adaptive C sz]
  induction n generalizing hist with
  | zero => rw [Nat.pow_zero,Nat.one_mul,byteRun,series]
  | succ n ih =>
    rw [byteRun,series,experiment,← mass_scale_left]
    apply mass_congr_mem (draws 2192); intro s hs
    rw [read_eq C sz _ _ ((support _ _).mp hs)]
    simp only [Bool.false_eq_true,ite_false,mass_const]
    rw [Nat.pow_succ',Nat.mul_assoc,ih]
theorem singleton_keys (d : Device) (i : Nat) (u : Host.Bytes)
    (hu : u.length = 1088) (h : d.chunks = (i,(Spec.cut u).chunk)::d.chunks.tail) :
    Spec.Keys d [i] (pieces (Spec.cut u).chunk) := by
  refine ⟨[(Spec.cut u).chunk],?_,?_,?_⟩
  · simp only [List.map_cons,List.map_nil]
    rw [h]
    simp [Sql.value,dictGet]
  · simp [Spec.cut,slice,hu]
  · simp

/-- Both concrete tables have the same value for the application's
single-name Keys predicate after a successful exchange. -/
theorem both_tables (C : Crypto) (sz : Sized C) (v : Ready) (a : Device)
    (ka : a.roundKey = v.k) (s : Host.Bytes) (hs : s.length = 2192) :
    let f := Spec.frames C a.roundKey v.p v.name s
    let u := s.take 1088
    let al := Spec.start C a v.name v.p s
    let keys := pieces (Spec.cut u).chunk
    ∃ claimed ack, Spec.join f.1 f.2 = some (v.name,u,claimed) ∧
      (Spec.receive C v.device v.name u claimed).1 = some ack ∧
      (Spec.finish al (some (Spec.cut u)) v.name (ack.drop 4)).1 = true ∧
      Spec.Keys (Spec.finish al (some (Spec.cut u)) v.name (ack.drop 4)).2 [v.name] keys ∧
      Spec.Keys (Spec.receive C v.device v.name u claimed).2 [v.name] keys := by
  obtain ⟨claimed,join,ack,ch⟩ := issued C sz v.toIssue s hs v.device v.key
    (word_number v.name v.range) v.floor v.mask
  have hu : (s.take 1088).length = 1088 := by simp [hs]
  have e : (word v.name ++ (Spec.cut (s.take 1088)).ack).drop 4 =
      (Spec.cut (s.take 1088)).ack := by
    rw [show 4 = (word v.name).length by simp [word],List.drop_left]
  refine ⟨claimed,word v.name ++ (Spec.cut (s.take 1088)).ack,?_,ack,?_,?_,?_⟩
  · rw [ka]; exact join
  · simp [e,Spec.finish]
  · apply singleton_keys _ _ _ hu
    simp [e,Spec.finish,Spec.grant]
  · apply singleton_keys _ _ _ hu
    rw [ch]
    rfl

namespace Kernel

def sender (C : Crypto) (self : Ref) (name : Nat) (pad lead : Host.Bytes) (size : Nat) :
    M (Sum (Option (List Host.Bytes)) (List Host.Bytes × Material)) := do
  let (count, wide) := (2, 16)
  let width := 2192
  let sample ← coin
  if (decide (sample.length ≠ width)) then do
    raise
  else do
    let raw := (slice sample 0 size)
    let shares := (List.map (fun index => (slice sample (index * size) ((index + 1) * size))) (List.range' 1 (count - 1)))
    let last := raw
    let last ← each (fun last share => do
        let last ← xorB last share
        pure last
      ) last shares
    let shares := shares ++ [last]
    let tag ← Endpoint.roundTag C self pad raw
    let start := (count * size)
    let parts := (List.map (fun index => (slice sample (start + (index * wide)) (start + ((index + 1) * wide)))) (List.range (count - 1)))
    let rest := tag
    let rest ← each (fun rest part => do
        let rest ← xorB rest part
        pure rest
      ) rest parts
    let parts := parts ++ [rest]
    let frames := (((List.map (fun (share, part) => (lead ++ share ++ part)) (List.zip shares parts))))
    let material ← fromRaw raw 1024 wide
    let () ← (if (decide (name < 12)) then do
        let _ ← Sql.addRecoveryPair self name frames
        pure ()
      else do
        pure ())
    pure (Sum.inr (frames, material))

def factored (C : Crypto) (self : Ref) (name : Nat) : M (Option (List Host.Bytes)) := do
  let t2 ← attr self Handle.role
  if (decide (t2 ≠ Role.alice)) then do
    raise
  else do
    let _ ← Endpoint.live self
    let _ ← children name
    let lead ← wireId name
    let size := 1088
    let t6 ← Endpoint.step self (do
        let pad ← Endpoint.takeMask self name
        match pad with
        | none => do
          pure (Sum.inl none)
        | some pad => do
          let _ ← Endpoint.spendStart self
          let cur ← Sql.guarded self (fun d => decide (d.outstanding = 0)) fun d => {d with outstanding := name}
          if (decide (cur ≠ 1)) then do
            raise
          else do
            sender C self name pad lead size
      )
    match t6 with
    | .inl v => pure v
    | .inr (frames, material) => do
      setAttr self fun h => {h with pending := dictSet h.pending name material}
      pure (some frames)

theorem factor (C : Crypto) (self : Ref) (i : Nat) :
    Endpoint.start C self i = factored C self i := by rfl


theorem execute {α β : Type} (m : M α) (f : α → M β) (e : Env) (w : World)
    (x : α) (e' : Env) (ok : m e w = (.ok x,e',w)) :
    (m >>= f) e w = f x e' w := by
  change (match m e w with
    | (.ok a,t,v) => f a t v
    | (.raised,t,v) => (.raised,t,v)
    | (.died,t,v) => (.died,t,v)) = _
  rw [ok]

theorem exact_draw (C : Crypto) (sz : Sized C) (w : World) (r : Ref) (i : Nat)
    (lo : 12 ≤ i) (pad sample : Host.Bytes) (hp : pad.length = 16)
    (hs : sample.length = 2192) (hk : (w.handle r).roundKey.length = 1104) (e : Env) :
    let f := Spec.frames C (w.handle r).roundKey pad i sample
    sender C r i pad (word i) 1088 {e with coins := sample :: e.coins} w =
      (.ok (.inr ([f.1,f.2],Spec.cut (sample.take 1088))),e,w) := by
  have a : (slice sample 0 1088).length = 1088 := by simp [slice,hs]
  have b : (slice sample 1088 2176).length = 1088 := by simp [slice,hs]
  have c : (slice sample 2176 2192).length = 16 := by simp [slice,hs]
  have d := sz _ _ _ hk hp a
  have e1 : List.map (fun index => slice sample (index * 1088) ((index + 1) * 1088))
      (List.range' 1 (2 - 1)) = [slice sample 1088 2176] := rfl
  have e2 : List.map (fun index => slice sample (2 * 1088 + index * 16) (2 * 1088 + (index + 1) * 16))
      (List.range (2 - 1)) = [slice sample 2176 2192] := rfl
  dsimp only [sender]
  rw [execute coin _ {e with coins := sample :: e.coins} w sample e rfl]
  simp only [hs,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false,e1,e2]
  have x := show (each (fun last share => do let last ← xorB last share; pure last)
      (slice sample 0 1088) [slice sample 1088 2176]) e w =
      (.ok (xorBytes (slice sample 0 1088) (slice sample 1088 2176)),e,w) by
    simp only [each,xorB,a,b,ite_true]
    rfl
  rw [execute _ _ _ _ _ _ x]
  have t : Endpoint.roundTag C r pad (slice sample 0 1088) e w =
      (.ok (C.roundTag (w.handle r).roundKey pad (slice sample 0 1088)),e,w) := by
    simp only [Endpoint.roundTag,hp,a,and_self,ite_true]
    rfl
  rw [execute _ _ _ _ _ _ t]
  have y := show (each (fun last part => do let rest ← xorB last part; pure rest)
      (C.roundTag (w.handle r).roundKey pad (slice sample 0 1088)) [slice sample 2176 2192]) e w =
      (.ok (xorBytes (C.roundTag (w.handle r).roundKey pad (slice sample 0 1088))
        (slice sample 2176 2192)),e,w) by
    simp only [each,xorB,d,c,ite_true]
    rfl
  rw [execute _ _ _ _ _ _ y]
  simp [fromRaw,a,Nat.not_lt.mpr lo]
  rfl


structure Live extends Ready where
  world : World
  ref : Ref
  env : Env
  handle : (world.handle ref).roundKey = k

def consume (C : Crypto) (v : Live) (s : Host.Bytes) : Option Observation :=
  let i := v.name
  match sender C v.ref i v.p (word i) 1088 {v.env with coins := s::v.env.coins} v.world with
  | (.ok (.inr ([x,y],m)),_,_) => do
    let (j,u,t) ← Spec.join x y
    let (reply,d) := Spec.receive C v.device j u t
    let ack ← reply
    let (_,b) ← d.chunks.head?
    if ack.drop 4 = m.ack then
      return (route v.right (x,y),ack,u.drop 1024,pieces b)
    else none
  | _ => none

theorem consume_read (C : Crypto) (sz : Sized C) (v : Live) (s : Host.Bytes)
    (hs : s.length = 2192) : consume C v s = read C v.toReady s := by
  have e := exact_draw C sz v.world v.ref v.name v.app v.p s v.hp hs
    (by rw [v.handle,v.hk]) v.env
  simp only [v.handle] at e
  obtain ⟨claimed,join,ack,ch⟩ := issued C sz v.toIssue s hs v.device v.key
    (word_number v.name v.range) v.floor v.mask
  have dr : (word v.name ++ (Spec.cut (s.take 1088)).ack).drop 4 =
      (Spec.cut (s.take 1088)).ack := by
    rw [show 4 = (word v.name).length by simp [word],List.drop_left]
  simp only [consume,e,read,join,Option.bind_eq_bind,Option.bind,ack,ch,List.head?_cons,dr,ite_true]

def liveRun (C : Crypto) (choose : List Observation → Live) (test : List Observation → Bool) :
    Nat → List Observation → Nat
  | 0, hist => flag (test hist)
  | n+1, hist => mass (draws 2192) fun s =>
    match consume C (choose hist) s with
    | none => 0
    | some o => liveRun C choose test n (o::hist)

theorem live_eq (C : Crypto) (sz : Sized C) (choose : List Observation → Live)
    (test : List Observation → Bool) (n : Nat) (hist : List Observation) :
    liveRun C choose test n hist = byteRun C (fun h => (choose h).toReady) test n hist := by
  induction n generalizing hist with
  | zero => rfl
  | succ n ih =>
    rw [liveRun,byteRun]
    apply mass_congr_mem (draws 2192)
    intro s hs
    rw [consume_read C sz _ _ ((support _ _).mp hs)]
    cases read C (choose hist).toReady s with
    | none => rfl
    | some o => exact ih (o::hist)

end Kernel


/-- A caller receives two frames. A route observer receives only the
chosen frame, with the same projection for an exact retransmission. -/
def narrow (right : Bool) : Option Shown → Option Shown
  | some (.frames [x,y]) => some (.frames [route right (x,y)])
  | some (.frames _) => none
  | some (.recovered (.frames x y)) => some (.frames [route right (x,y)])
  | other => other

def Restricted (right : Bool) (p : Peer) :=
  ∀ a b, a.map (narrow right) = b.map (narrow right) → p.act a = p.act b

def restrict (right : Bool) (p : Peer) : Peer :=
  ⟨fun h => p.act (h.map (narrow right))⟩

theorem restricted (right : Bool) (p : Peer) : Restricted right (restrict right p) :=
  fun _ _ eq => congrArg p.act eq

theorem same_replay (right : Bool) (p : Peer) (h : Restricted right p)
    (x y : Host.Bytes) (before after : List (Option Shown)) :
    p.act (before ++ some (.frames [x,y]) :: after) =
    p.act (before ++ some (.recovered (.frames x y)) :: after) := by
  apply h
  simp only [List.map_append,List.map_cons,narrow]

/-- Non-injectivity of the interface projection. This statement concerns
the type of a caller, not reachability in the device state machine. -/
theorem not_every_peer (right : Bool) (e : Env) : ¬ ∀ p : Peer, Restricted right p := by
  let a : List (Option Shown) := [some (.frames [[],[]])]
  let b : List (Option Shown) := if right then [some (.frames [[0],[]])]
    else [some (.frames [[],[0]])]
  have eq : a.map (narrow right) = b.map (narrow right) := by cases right <;> rfl
  have ne : b ≠ a := by cases right <;> simp [a,b]
  let p : Peer := ⟨fun h => if h = a then none else some (.close,e)⟩
  intro all
  have bad := all p a b eq
  simp only [p,ite_true,ne,ite_false,reduceCtorEq] at bad

/-- Full and projected histories differ even on valid generated frames.
No function of the selected route can reconstruct the pair on the whole
support. The claim is pointwise over fresh samples, before any command. -/
theorem no_full_view (C : Crypto) (sz : Sized C) (v : Issue) :
    ¬ ∃ f : Host.Bytes → Host.Bytes × Host.Bytes, ∀ s ∈ draws 2192,
      let a := Spec.frames C v.k v.p v.name s
      f (route v.right a) = a := by
  rintro ⟨f,h⟩
  let out := fun x => (Spec.join (f x).1 (f x).2).map (fun z => z.2.1)
  let F := fun (u x : Host.Bytes) => if out x = some u then 0 else 1
  have law := one_route C sz v.k v.p v.hk v.hp v.name v.right F
  have z : mass (draws 2192) (fun s => F (s.take 1088)
      (route v.right (Spec.frames C v.k v.p v.name s))) = 0 := by
    refine Eq.trans (b := mass (draws 2192) (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
    apply mass_congr_mem; intro s hs
    have e := h s hs
    dsimp only at e
    simp only [F,out,e,sent_join C sz v s ((support _ _).mp hs),Option.map_some,ite_true]
  rw [law] at z
  let w : Host.Bytes := List.replicate 1104 0
  have hw : w ∈ draws 1104 := (support _ _).mpr List.length_replicate
  have fixed (u : Host.Bytes) (hu : u.length = 1088) : out (word v.name ++ w) = some u := by
    have a := mass_eq_zero _ _ z u ((support _ _).mpr hu)
    have b := mass_eq_zero _ _ a w hw
    apply Classical.byContradiction
    intro ne
    simp [F,ne] at b
  let t : Host.Bytes := List.replicate 1087 0
  have ht : t.length = 1087 := List.length_replicate
  have a := fixed (0::t) (by rw [List.length_cons,ht])
  have b := fixed (1::t) (by rw [List.length_cons,ht])
  have bad := Option.some.inj (a.symm.trans b)
  exact (by decide : (0 : UInt8) ≠ 1) (List.cons.inj bad).1

def shownPair (a : Host.Bytes × Host.Bytes) : List (Option Shown) :=
  [some (.frames [a.1,a.2])]

/-- Even if both observations come from the actual frame constructor,
one cannot translate *all* callers into observers of a single route. -/
theorem no_universal_peer (C : Crypto) (sz : Sized C) (v : Issue) (e : Env) :
    ¬ ∀ p : Peer, ∃ q : Host.Bytes → Option (Command × Env), ∀ s ∈ draws 2192,
      let z := Spec.frames C v.k v.p v.name s
      p.act (shownPair z) = q (route v.right z) := by
  intro hyp
  let gen := Spec.frames C v.k v.p v.name
  let fibre := fun x s => s ∈ draws 2192 ∧ route v.right (gen s) = x
  classical
  let f := fun x => if h : ∃ s, fibre x s then gen (Classical.choose h) else ([],[])
  apply no_full_view C sz v
  refine ⟨f,?_⟩
  intro s hs
  let x := route v.right (gen s)
  have h : ∃ t, fibre x t := ⟨s,hs,rfl⟩
  let t := Classical.choose h
  have ht : fibre x t := Classical.choose_spec h
  let p : Peer := ⟨fun a => if a = shownPair (gen s) then none else some (.close,e)⟩
  obtain ⟨q,hq⟩ := hyp p
  have a : p.act (shownPair (gen s)) = q x := hq s hs
  have b : p.act (shownPair (gen t)) = q x := (hq t ht.1).trans (congrArg q ht.2)
  have eq : shownPair (gen t) = shownPair (gen s) := by
    have k := b.trans a.symm
    by_cases z : shownPair (gen t) = shownPair (gen s)
    · exact z
    · simp [p,z] at k
  change f x = gen s
  rw [show f x = gen t from dite_eq_left h]
  simp [shownPair] at eq
  exact Prod.ext eq.1 eq.2
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Transfer

set_option autoImplicit false
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Runs the translated controller of HostSource.lean on a recorded script. The
random bytes, the order of random tokens and the arguments come from the Python
run. This checks the translation and the leaf meanings on executions. It is not
part of any proof.
-/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
def showHex (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16),hexDigit (x.toNat % 16)])
def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def readHex (s : String) : Bytes :=
  let rec go : List Char → List UInt8 → List UInt8
    | a::b::rest, out => go rest (UInt8.ofNat (16 * digit a + digit b) :: out)
    | _, out => out.reverse
  if s == "-" then [] else go s.toList []

def bigEndian (width n : Nat) : Bytes := (List.range width).map fun i => UInt8.ofNat (n / 256^(width-1-i))

/-- Parity of all bits by folding. -/
def parity (n : Nat) : Nat :=
  ([13,12,11,10,9,8,7,6,5,4,3,2,1,0].foldl (fun x k => x ^^^ (x >>> 2^k)) n) % 2

/-- ToeplitzHash.tag with 128-bit tags. -/
def toeplitz (size : Nat) (key pad value : Bytes) : Bytes :=
  let whole := number key
  let mask := 2^(8*size) - 1
  let m := number value
  let acc := (List.range 128).foldl (fun acc p => 2*acc + parity (m &&& ((whole >>> (128-p)) &&& mask))) 0
  bigEndian 16 (acc ^^^ number pad)

def padded (n : Nat) (b : Bytes) : Bytes := b ++ List.replicate (n - b.length) 0
def code : Role → UInt8 | .alice => 1 | .bob => 2
def mark : Bytes := [73,67,45,67,84,76]   -- IC-CTL

/-- The byte layouts of profile 6 for tickets and receipts. -/
def profile6 : Crypto where
  roundTag := toeplitz 1088
  ticket := fun role dataKey old new names carrier key =>
    let text := padded 1024 (mark ++ [2,5,6,code role] ++ bigEndian 8 old ++ bigEndian 8 new ++
      [UInt8.ofNat names.length] ++ names.flatMap word)
    let cipher := xorBytes text (key.take 1024)
    word carrier ++ cipher ++ toeplitz 1024 dataKey (key.drop 1024) cipher
  secret := fun p => p.take 2272
  receiptKey := fun p => slice p 2272 3008
  receiptMasks := fun p => p.drop 3008
  receipt := fun role key masks old new secret =>
    let text := padded 2880 (mark ++ [2,6,6,code role,code role.other] ++ bigEndian 8 old ++
      bigEndian 8 new ++ secret)
    (List.range 4).flatMap fun i =>
      toeplitz 720 key (slice masks (16*i) (16*i+16)) (slice text (720*i) (720*i+720))

def brief (b : Bytes) : Nat := number b % (2^61 - 1)
def joinNat (xs : List Nat) : String := " ".intercalate (xs.map toString)
def table (t : List (Nat × Bytes)) : String :=
  ",".intercalate ((t.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun x => s!"{x.1}:{brief x.2}")
def bit (b : Bool) : Nat := b.toNat

def showStore (w : World) (r : Ref) : String :=
  match w.store r, w.anchor r with
  | some s, some a =>
    let d := s.dev
    s!"[{bit (r.role == .bob)} {r.index} " ++ joinNat [d.label,d.depth,brief d.roundKey,brief d.dataKey,
      s.generation,d.starts,d.checks,d.answers,d.outstanding,d.floor,d.phase,bit d.closed,bit d.locked,
      bit d.abandoned,d.released,s.identity,a.1,bit (a.2 == s.mark)] ++
      s!" m={table d.masks} c={table d.chunks} r={table (d.recovery.map fun x => (x.1,x.2.1++x.2.2))}" ++
      s!" d={match d.record with | none => 0 | some k => brief k.document}]"
  | _, _ => ""

def showWorld (w : World) : String :=
  "".intercalate ((List.range 4).flatMap fun i => [showStore w ⟨.alice,i⟩,showStore w ⟨.bob,i⟩]) ++
  (match w.policy with
    | none => " P-"
    | some p => " P" ++ joinNat [p.pair,p.client,p.purpose,p.epoch,p.serial,bit p.revoked,p.label,p.left,
        p.right,p.prior,p.pending]) ++
  (match w.site with
    | none => " S-"
    | some s => " S" ++ joinNat ([s.pair,s.low,s.high,s.epoch,s.serial,bit s.revoked,s.owner,s.stamp] ++
        (s.spent.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))).flatMap
          fun x => [x.1,x.2]))

def showResult : Option Shown → String
  | none => "-"
  | some (.frames xs) => "frames " ++ " ".intercalate (xs.map showHex)
  | some (.reply none) => "reply none"
  | some (.reply (some a)) => "reply " ++ showHex a
  | some (.verdict b) => s!"verdict {bit b}"
  | some (.recovered (.ack a)) => "ack " ++ showHex a
  | some (.recovered (.frames a b)) => "saved " ++ showHex a ++ " " ++ showHex b
  | some (.settled b) => s!"settled {bit b}"
  | some (.batch b) => "batch " ++ joinNat ([b.label,b.generation] ++ b.names) ++ " ids " ++
      joinNat (b.identifiers.flatMap fun k => [k.1,k.2.1,k.2.2]) ++ " keys " ++ " ".intercalate (b.keys.map showHex)
  | some (.document d) => "document " ++ showHex d
  | some (.epoch n) => s!"epoch {n}"

def parseCommand (pair : Nat) (f : List String) : Option Command := do
  let nat (s : String) : Nat := s.toNat?.getD 0
  let req (e s : String) : Loose Request :=
    .val ⟨.val pair,.val 1,.val 2,.val (nat e : Int),.val (nat s : Int)⟩
  match f with
  | ["construct"] => some (.construct (.val pair))
  | ["close"] => some .close
  | ["revoke"] => some .revoke
  | ["start",e,s] => some (.start (req e s))
  | ["receive",e,s,x,y] => some (.receive (req e s) (.val [.val (readHex x),.val (readHex y)]))
  | ["finish",e,s,x] => some (.finish (req e s) (.val (readHex x)))
  | ["settle",e,s,l,n,q] => some (.settle (req e s) (.val ⟨.val (nat l),.val (nat e : Int),.val (nat n : Int)⟩)
      (.val (q == "1")))
  | ["recover",e,s] => some (.recoverPrefix (req e s))
  | "release"::e::s::ns => some (.release (req e s) (.val (ns.map fun n => .val (nat n : Int))))
  | ["offer",e,s] => some (.offer (req e s))
  | ["rotate",e,s,x] => some (.rotate (req e s) (.val (readHex x)))
  | _ => none

def environment (coins tokens : String) : Env :=
  ⟨[],(coins.splitOn " ").filterMap fun s => if s == "" then none else some (readHex s),
    (tokens.splitOn " ").filterMap String.toNat?,[]⟩

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "one script required")
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "")
  let first :: rest := lines | throw (IO.userError "empty script")
  let [head,coins,tokens] := first.splitOn "|" | throw (IO.userError "first line")
  let [label,limit,starts,sessions] := (head.splitOn " ").filterMap String.toNat?
    | throw (IO.userError "parameters")
  let e := environment coins tokens
  let (r,_,w) := provisionPair 1 2 label limit starts sessions e
    { store := fun _ => none, anchor := fun _ => none, staged := fun _ => none, stagedAnchor := fun _ => none,
      handle := fun _ => .blank, policy := none, site := none,
      ctl := ⟨0,0,0,0,0,false,⟨.alice,0⟩,⟨.bob,0⟩⟩ }
  let .ok pair := r | throw (IO.userError "provisioning failed")
  IO.println s!"{pair}{showWorld w}"
  let mut p : Process := ⟨w.lost,false⟩
  for line in rest do
    let [cmd,coins,tokens] := line.splitOn "|" | throw (IO.userError "line")
    let some c := parseCommand pair (cmd.splitOn " ") | throw (IO.userError ("command " ++ cmd))
    let (q,x) := p.next profile6 c (environment coins tokens)
    p := q
    IO.println s!"{showResult x} live={bit p.live}{showWorld p.world}"

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Transfer

theorem tag_size (size : Nat) (k p u : Host.Bytes) :
    (toeplitz size k p u).length = 16 := by
  unfold toeplitz
  simp only [bigEndian,List.length_map,List.length_range]

theorem profile_size : Sized _root_.profile6 := by
  intro k p u _ _ _
  exact tag_size 1088 k p u

theorem profile_issued_secret (choose : List Observation → Ready)
    (test : List Observation → Bool) (n : Nat) (hist : List Observation) :
    (draws 1024).length ^ n * byteRun _root_.profile6 choose test n hist =
      series _root_.profile6 (fun h => (choose h).toIssue) test true n hist :=
  byte_secret _root_.profile6 profile_size choose test n hist


theorem profile_sender_secret (choose : List Observation → Kernel.Live)
    (test : List Observation → Bool) (n : Nat) (hist : List Observation) :
    (draws 1024).length ^ n * Kernel.liveRun _root_.profile6 choose test n hist =
      series _root_.profile6 (fun h => (choose h).toIssue) test true n hist := by
  rw [Kernel.live_eq _ profile_size]
  exact profile_issued_secret (fun h => (choose h).toReady) test n hist

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Transfer
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.HashBridge
open Toeplitz Retry.Receiver

def span (x i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => x.testBit (i+n) ^^ span x i n

theorem plus (x i a b : Nat) :
    span x i (a+b) = (span x (i+a) b ^^ span x i a) := by
  induction b with
  | zero => simp [span]
  | succ b ih => rw [← Nat.add_assoc,span,ih,span,Nat.add_assoc i a,Bool.xor_assoc]

theorem halve (x i a b : Nat) :
    span (x ^^^ (x >>> a)) i b = (span x i b ^^ span x (i+a) b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [span,ih,Nat.testBit_xor,Nat.testBit_shiftRight,span,span,
      show a+(i+b) = i+a+b by omega]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

def reduce (x n : Nat) :=
  (List.range n).reverse.foldl (fun y k => y ^^^ (y >>> 2^k)) x

theorem reduction (x n : Nat) : (reduce x n).testBit 0 = span x 0 (2^n) := by
  induction n generalizing x with
  | zero => simp [reduce,span]
  | succ n ih =>
    have e : reduce x (n+1) = reduce (x ^^^ (x >>> 2^n)) n := by
      simp [reduce,List.range_succ]
    rw [e,ih,halve,Nat.pow_succ,Nat.mul_two,plus,Bool.xor_comm]

theorem trim (x n m : Nat) (le : n ≤ m) (z : ∀ j, n ≤ j → x.testBit j = false) :
    span x 0 m = span x 0 n := by
  induction m with
  | zero => have := Nat.eq_zero_of_le_zero le; subst n; rfl
  | succ m ih =>
    by_cases h : n ≤ m
    · rw [span,ih h,Nat.zero_add,z m h,Bool.false_xor]
    · rw [show n = m+1 by omega]

theorem index {n : Nat} (x : BitVec n) (i : Nat) (hi : i < n) :
    (blist x)[i]? = some (x.toNat.testBit (n-1-i)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [blist,List.getElem?_cons_zero,BitVec.msb_eq_getLsbD_last,BitVec.testBit_toNat]; rfl
    | succ i =>
      rw [blist,List.getElem?_cons_succ,ih _ i (by omega),BitVec.toNat_setWidth,
        Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
        show n-1-i = n+1-1-(i+1) by omega]

theorem dot_span {n : Nat} (x : BitVec n) (ks : List Bool) (a : Nat)
    (h : ∀ j, j < n → ∃ b, ks[j]? = some b ∧
      (x.toNat.testBit (n-1-j) && b) = a.testBit (n-1-j)) :
    dot (blist x) ks = span a 0 n := by
  induction n generalizing ks with
  | zero => simp [blist,dot,span]
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := h 0 (by omega)
    cases ks with
    | nil => simp at hb
    | cons y ys =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hb
      subst b
      simp only [Nat.add_sub_cancel,Nat.sub_zero] at he
      rw [blist,dot,span,BitVec.msb_eq_getLsbD_last,← BitVec.testBit_toNat,
        Nat.add_sub_cancel,he,Nat.zero_add,ih]
      intro j hj
      obtain ⟨b,f,g⟩ := h (j+1) (by omega)
      refine ⟨b,f,?_⟩
      rw [BitVec.toNat_setWidth,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
        show n-1-j = n+1-1-(j+1) by omega]
      exact g

def row (n m key p : Nat) := m &&& ((key >>> (128-p)) &&& (2^n-1))

theorem dot_row {n : Nat} (x : BitVec n) (k : BitVec (n+128)) (p : Nat) (hp : p < 128) :
    dot (blist x) (((blist k).take (n+127)).drop p) =
      span (row n x.toNat k.toNat p) 0 n := by
  apply dot_span
  intro j hj
  refine ⟨k.toNat.testBit (n+128-1-(p+j)),?_,?_⟩
  · rw [List.getElem?_drop,List.getElem?_take,ite_eq_left (by omega), index _ _ (by omega)]
  · rw [row,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),Bool.and_true,
      show 128-p+(n-1-j) = n+128-1-(p+j) by omega]

def par (x : Nat) := reduce x 14 % 2

theorem par_dot {n : Nat} (x : BitVec n) (k : BitVec (n+128)) (p : Nat) (hp : p < 128)
    (hn : n ≤ 16384) :
    par (row n x.toNat k.toNat p) =
      (dot (blist x) (((blist k).take (n+127)).drop p)).toNat := by
  rw [dot_row _ _ _ hp,← trim _ n (2^14) hn,← reduction,par,Nat.testBit_zero]
  · generalize reduce _ _ = u
    by_cases h : u%2 = 1
    · simp [h]
    · rw [show u%2 = 0 by omega]; rfl
  · intro j hj
    simp [row,Nat.testBit_and,Nat.not_lt.mpr hj]

def acc (n m key p w a : Nat) :=
  (List.range' p w).foldl (fun z j => 2*z + par (row n m key j)) a

theorem accumulate {n : Nat} (x : BitVec n) (k : BitVec (n+128)) (hn : n ≤ 16384)
    (p w a : Nat) (limit : p+w ≤ 128) :
    acc n x.toNat k.toNat p w a =
    a * 2^w + (tz w (blist x) (((blist k).take (n+127)).drop p)).toNat := by
  induction w generalizing p a with
  | zero => simp [acc,tz]
  | succ w ih =>
    rw [acc,List.range'_succ,List.foldl_cons,← acc,ih _ _ (by omega),tz,
      List.tail_drop,BitVec.toNat_cons,← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),
      Nat.shiftLeft_eq,Nat.pow_succ,par_dot _ _ _ (by omega) hn,
      Nat.add_mul,Nat.mul_assoc, Nat.mul_comm 2 (a * 2^w)]
    simp only [Nat.mul_assoc,Nat.add_assoc]

theorem hash_eq {n : Nat} (x : BitVec n) (k : BitVec (n+128)) (hn : n ≤ 16384) :
    acc n x.toNat k.toNat 0 128 0 =
      (Toeplitz.hash 128 ((blist k).take (n+127)) x).toNat := by
  rw [accumulate x k hn _ _ _ (by decide),Nat.zero_mul,Nat.zero_add,List.drop_zero]
  rfl

def octets (b : Receiver.Bytes) := b.map UInt8.ofBitVec

theorem number_eq (b : Receiver.Bytes) : number (octets b) = bigValue b := by
  suffices h : ∀ u : Receiver.Bytes, number (octets u.reverse) = Retry.Pilot.lowValue u by
    simpa [bigValue] using h b.reverse
  intro u
  induction u with
  | nil => rfl
  | cons a u ih =>
    unfold number octets at *
    rw [List.reverse_cons,List.map_append,List.foldl_append,Retry.Pilot.lowValue,ih]
    simp [Nat.add_comm]

def encode (k n : Nat) : Host.Bytes :=
  (List.range k).map fun i => UInt8.ofNat (n / 256^(k-1-i))

theorem encode_eq (k n : Nat) : encode k n = octets (bigBytes k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e : bigBytes (k+1) n = bigBytes k (n/256) ++ [BitVec.ofNat 8 n] := by
      rw [bigBytes,Retry.Pilot.lowBytes,List.reverse_cons]; rfl
    rw [e,show ∀ a b, octets (a ++ b) = octets a ++ octets b from
      fun _ _ => List.map_append,← ih]
    unfold encode
    rw [List.range_succ,List.map_append]
    congr 1
    · apply List.map_congr_left; intro i hi
      have h := List.mem_range.mp hi
      rw [Nat.div_div_eq_div_mul,show k+1-1-i = k-1-i+1 by omega,Nat.pow_succ,Nat.mul_comm 256]
    · simp [octets]; rfl

theorem as_nat (b : Receiver.Bytes) (n : Nat) (h : n = 8*b.length) :
    (ofBytes n b).toNat = number (octets b) := by
  rw [ofBytes,BitVec.toNat_ofNat,h,Nat.mod_eq_of_lt (bigValue_lt b),number_eq]

theorem raw_eq (size : Nat) (key pad value : Host.Bytes) :
    _root_.toeplitz size key pad value =
      encode 16 ((acc (8*size) (number value) (number key) 0 128 0) ^^^ number pad) := by
  unfold _root_.toeplitz
  rw [List.range_eq_range']
  rfl

theorem tag_eq (size : Nat) (key pad value : Receiver.Bytes)
    (hk : key.length = size+16) (hp : pad.length = 16) (hv : value.length = size)
    (limit : 8*size ≤ 16384) :
    _root_.toeplitz size (octets key) (octets pad) (octets value) =
    octets (toBytes 16 (WC.tag (Toeplitz.hash 128 (keyBits (8*size+127) key))
      (ofBytes 128 pad) (ofBytes (8*size) value))) := by
  have he : 8 * key.length = 8*size+128 := by omega
  have h := hash_eq (ofBytes (8*size) value) (ofBytes (8*size+128) key) limit
  rw [as_nat _ _ (by omega),as_nat _ _ he.symm] at h
  rw [raw_eq,h,encode_eq,toBytes,WC.tag,BitVec.toNat_xor,as_nat pad _ (by omega),keyBits,he]

theorem round_eq (k p v : Receiver.Bytes)
    (hk : k.length = 1104) (hp : p.length = 16) (hv : v.length = 1088) :
    _root_.profile6.roundTag (octets k) (octets p) (octets v) =
    octets (toBytes 16 (WC.tag (Post.wideHash k) (ofBytes 128 p) (ofBytes 8704 v))) :=
  tag_eq 1088 k p v hk hp hv (by decide)

theorem data_eq (k p v : Receiver.Bytes)
    (hk : k.length = 1040) (hp : p.length = 16) (hv : v.length = 1024) :
    _root_.toeplitz 1024 (octets k) (octets p) (octets v) =
    octets (toBytes 16 (WC.tag (dataHash k) (ofBytes 128 p) (ofBytes 8192 v))) :=
  tag_eq 1024 k p v hk hp hv (by decide)


open KeyGrowth (joinKey outOf padOf)

theorem xor_div (x y k : Nat) :
    (x ^^^ y) / 256^k = (x / 256^k ^^^ y / 256^k) := by
  rw [← pow_bytes,← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_xor]

def bytes {n : Nat} (k : Nat) (x : BitVec n) := octets (toBytes k x)

theorem bytes_len {n : Nat} (k : Nat) (x : BitVec n) : (bytes k x).length = k := by
  simp [bytes,octets,toBytes_length]

theorem bytes_xor {n : Nat} (k : Nat) (x y : BitVec n) :
    xorBytes (bytes k x) (bytes k y) = bytes k (x ^^^ y) := by
  unfold bytes toBytes
  rw [← encode_eq,← encode_eq,← encode_eq,BitVec.toNat_xor]
  unfold xorBytes encode
  apply List.ext_getElem
  · simp
  · intro i _ _
    rw [List.getElem_zipWith,List.getElem_map,List.getElem_map,List.getElem_map,xor_div]
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_xor]
    exact BitVec.ofNat_xor.symm

theorem split_bytes (a b : Nat) {g w : Nat} (v : BitVec (g+w))
    (hg : g = 8*a) (hw : w = 8*b) :
    bytes (a+b) v = bytes a (outOf v) ++ bytes b (padOf v) := by
  unfold bytes octets
  rw [toBytes_split a b v hg hw,List.map_append]

theorem split_join (a b : Nat) {g w : Nat} (x : BitVec g) (y : BitVec w)
    (hg : g = 8*a) (hw : w = 8*b) :
    bytes (a+b) (x ++ y) = bytes a x ++ bytes b y := by
  change bytes (a+b) (joinKey x y) = _
  rw [split_bytes a b _ hg hw,KeyGrowth.outOf_joinKey,KeyGrowth.padOf_joinKey]

theorem take_split (a b : Nat) {g w : Nat} (v : BitVec (g+w))
    (hg : g = 8*a) (hw : w = 8*b) :
    (bytes (a+b) v).take a = bytes a (outOf v) ∧
    (bytes (a+b) v).drop a = bytes b (padOf v) := by
  rw [split_bytes a b _ hg hw]
  exact ⟨by rw [← bytes_len a (outOf v)] <;> simp [bytes_len],
    by rw [List.drop_append,bytes_len,Nat.sub_self,List.drop_zero,
      List.drop_eq_nil_of_le (by rw [bytes_len]; exact Nat.le_refl _),List.nil_append]⟩

theorem take_first (x y : Host.Bytes) {a : Nat} (hx : x.length = a) :
    (x ++ y).take a = x := by rw [← hx,List.take_left]

theorem drop_first (x y : Host.Bytes) {a : Nat} (hx : x.length = a) :
    (x ++ y).drop a = y := by rw [← hx,List.drop_left]

theorem fields_eq (l : Labels) :
    octets (fields l) = bigEndian 8 l.old.toNat ++ bigEndian 8 l.next.toNat := by
  change _ = encode _ _ ++ encode _ _
  rw [encode_eq,encode_eq,fields,octets,List.map_append]
  rfl

def ticketHost (l : Labels) : Host.Bytes := padded 1024 (mark ++ [2,5,6,code .alice] ++
  bigEndian 8 l.old.toNat ++ bigEndian 8 l.next.toNat ++ [3] ++ [8,9,10].flatMap word)

theorem ticket_text (l : Labels) : ticketHost l = bytes 1024 (ticketText l) := by
  have h : (header 5 ++ fields l ++ [3,0,0,0,8,0,0,0,9,0,0,0,10] ++
      List.replicate 985 0).length = 1024 := by
    rw [List.length_append,List.length_replicate,List.length_append,List.length_append,fields,
        List.length_append,toBytes_length,toBytes_length]
    rfl
  rw [bytes,ticketText,toBytes_ofBytes_of _ h rfl]
  simp only [octets,List.map_append,List.map_replicate]
  rw [show List.map UInt8.ofBitVec (fields l) = _ from fields_eq l]
  unfold ticketHost padded
  have a (n : Nat) : (bigEndian 8 n).length = 8 := by simp [bigEndian]
  simp only [List.length_append,a,List.length_cons,List.length_nil,List.append_assoc]
  rfl

theorem ticket_eq (l : Labels) (k : Receiver.Bytes) (hk : k.length = 1040) (d : Block) :
    _root_.profile6.ticket .alice (octets k) l.old.toNat l.next.toNat [8,9,10] 11 (bytes 1040 d) =
    let c := ticketText l ^^^ outOf (g := 8192) (w := 128) d
    octets (wireTicket (c, WC.tag (dataHash k) (padOf (g := 8192) (w := 128) d) c)) := by
  let c := ticketText l ^^^ outOf (g := 8192) (w := 128) d
  let p := padOf (g := 8192) (w := 128) d
  have h := data_eq k (toBytes 16 p) (toBytes 1024 c) hk (toBytes_length _ _) (toBytes_length _ _)
  rw [ofBytes_toBytes 16 p rfl,ofBytes_toBytes 1024 c rfl] at h
  obtain ⟨a,b⟩ := take_split 1024 16 (g := 8192) (w := 128) d rfl rfl
  change word 11 ++ xorBytes (ticketHost l) ((bytes (1024+16) d).take 1024) ++
    toeplitz 1024 (octets k) ((bytes (1024+16) d).drop 1024)
      (xorBytes (ticketHost l) ((bytes (1024+16) d).take 1024)) = _
  rw [a,b,ticket_text,bytes_xor]
  change word 11 ++ bytes 1024 c ++ toeplitz 1024 (octets k) (bytes 16 p) (bytes 1024 c) =
    octets (wireTicket (c, WC.tag (dataHash k) p c))
  unfold bytes
  rw [h,wireTicket]
  simp only [octets,List.map_append]
  rfl

theorem roots_layout (ns : List Nat) (x : BitVec (128 * ns.length)) :
    (roots ns x).flatMap (fun z => toBytes 16 z.2) = toBytes (16 * ns.length) x := by
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    have e : 128 * (i::ns).length = 128 + 128 * ns.length := by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    let y := x.cast e
    have eq : toBytes (16*(i::ns).length) x = toBytes (16+16*ns.length) y := by
      rw [show 16*(i::ns).length = 16+16*ns.length by simp [Nat.mul_succ,Nat.add_comm]]
      unfold toBytes y
      rw [BitVec.toNat_cast]
    rw [eq,toBytes_split 16 (16*ns.length) y rfl (by omega)]
    simp only [roots,List.flatMap_cons,ih]
    rfl

theorem unpack_layout (x : BitVec (8320+9856)) :
    Transition.provisioned (unpack x) = toBytes 2272 x := by
  rw [show 2272 = 1040+1232 from rfl,toBytes_split 1040 1232 x rfl rfl]
  have e := toBytes_split 1104 128 (g := 8832) (w := 1024) (padOf x) rfl rfl
  simp only [Transition.provisioned,unpack,decode,List.append_assoc]
  rw [e]
  exact congrArg (fun z => toBytes 1040 (outOf x) ++ (toBytes 1104 (outOf (g := 8832) (w := 1024) (padOf x)) ++ z)) (roots_layout Octet.up (padOf (g := 8832) (w := 1024) (padOf x)))

def receiptHost (l : Labels) (s : Full) : Host.Bytes := padded 2880
  (mark ++ [2,6,6,code .alice,code .bob] ++ bigEndian 8 l.old.toNat ++
    bigEndian 8 l.next.toNat ++ octets (Transition.provisioned s))

theorem receipt_text (l : Labels) (s : Full) (hs : (Transition.provisioned s).length = 2272) :
    receiptHost l s = octets (receiptText l s) := by
  have a (n : Nat) : (bigEndian 8 n).length = 8 := by simp [bigEndian]
  simp only [receiptText,octets,List.map_append,List.map_replicate]
  rw [show List.map UInt8.ofBitVec (fields l) = _ from fields_eq l]
  unfold receiptHost padded
  simp only [List.length_append,a,List.length_cons,List.length_nil,List.append_assoc,
    show (octets (Transition.provisioned s)).length = 2272 by rw [octets,List.length_map,hs]]
  rfl

theorem text_len (l : Labels) (s : Full) (hs : (Transition.provisioned s).length = 2272) :
    (receiptText l s).length = 2880 := by
  rw [receiptText,List.length_append,List.length_replicate,List.length_append,hs,
    List.length_append,fields,List.length_append,List.length_append,toBytes_length,toBytes_length]
  rfl

def piece (l : Labels) (s : Full) (i : Fin 4) :=
  ofBytes 5760 (((receiptText l s).drop (720*i.val)).take 720)

def digestPart (h : Hidden) (l : Labels) (s : Full) (i : Fin 4) :=
  Toeplitz.hash 128 (keyBits 5887 (toBytes 736 h)) (piece l s i)

theorem part_eq (h : Hidden) (l : Labels) (s : Full) (hs : (Transition.provisioned s).length = 2272)
    (i : Fin 4) (p : BitVec 128) :
    toeplitz 720 (bytes 736 h) (bytes 16 p)
      (slice (receiptHost l s) (720*i.val) (720*i.val+720)) =
    bytes 16 (digestPart h l s i ^^^ p) := by
  have a : (((receiptText l s).drop (720*i.val)).take 720).length = 720 := by
    rw [List.length_take,List.length_drop,text_len l s hs,Nat.min_eq_left (by omega)]
  have e := tag_eq 720 (toBytes 736 h) (toBytes 16 p) _ (toBytes_length _ _)
    (toBytes_length _ _) a (by decide)
  rw [ofBytes_toBytes 16 p rfl] at e
  rw [receipt_text l s hs,slice,Nat.add_sub_cancel_left]
  simp only [octets,List.map_take,List.map_drop] at e
  exact e

theorem receipt_four (l : Labels) (s : Full) (hs : (Transition.provisioned s).length = 2272)
    (h : Hidden) (a b c d : BitVec 128) :
    _root_.profile6.receipt .alice (bytes 736 h) (bytes 64 ((a ++ b) ++ (c ++ d)))
      l.old.toNat l.next.toNat (octets (Transition.provisioned s)) =
    bytes 64 (digest6 l s h ^^^ ((a ++ b) ++ (c ++ d))) := by
  let f := fun i : Nat => toeplitz 720 (bytes 736 h)
    (slice (bytes 64 ((a ++ b) ++ (c ++ d))) (16*i) (16*i+16))
    (slice (receiptHost l s) (720*i) (720*i+720))
  change (List.range 4).flatMap f =
    bytes 64 (((digestPart h l s 0 ++ digestPart h l s 1) ++
      (digestPart h l s 2 ++ digestPart h l s 3)) ^^^ ((a ++ b) ++ (c ++ d)))
  have masks : bytes 64 ((a ++ b) ++ (c ++ d)) =
      bytes 16 a ++ (bytes 16 b ++ (bytes 16 c ++ bytes 16 d)) := by
    rw [split_join 32 32 _ _ rfl rfl,split_join 16 16 a b rfl rfl,
      split_join 16 16 c d rfl rfl,List.append_assoc]
  have m0 : slice (bytes 64 ((a ++ b) ++ (c ++ d))) 0 16 = bytes 16 a := by
    rw [masks,slice,List.drop_zero,take_first _ _ (bytes_len _ _)]
  have m1 : slice (bytes 64 ((a ++ b) ++ (c ++ d))) 16 32 = bytes 16 b := by
    rw [masks,slice,drop_first _ _ (bytes_len _ _),take_first _ _ (bytes_len _ _)]
  have m2 : slice (bytes 64 ((a ++ b) ++ (c ++ d))) 32 48 = bytes 16 c := by
    rw [masks,slice,show 32 = 16+16 by rfl,← List.drop_drop,drop_first _ _ (bytes_len _ _),
      drop_first _ _ (bytes_len _ _),take_first _ _ (bytes_len _ _)]
  have m3 : slice (bytes 64 ((a ++ b) ++ (c ++ d))) 48 64 = bytes 16 d := by
    rw [masks,slice,show 48 = 16+16+16 by rfl,← List.drop_drop,← List.drop_drop,
      drop_first _ _ (bytes_len _ _),drop_first _ _ (bytes_len _ _),drop_first _ _ (bytes_len _ _),
      List.take_of_length_le (by rw [bytes_len]; decide)]
  change f 0 ++ (f 1 ++ (f 2 ++ (f 3 ++ []))) = _
  rw [List.append_nil,BitVec.xor_append,BitVec.xor_append,BitVec.xor_append,
    split_join 32 32 _ _ rfl rfl,split_join 16 16 _ _ rfl rfl,split_join 16 16 _ _ rfl rfl,
    List.append_assoc]
  unfold f
  rw [m0,m1,m2,m3]
  have congrArg₂ (op : Host.Bytes → Host.Bytes → Host.Bytes) {x y a b} (e : x = y) (g : a = b) : op x a = op y b := by rw [e,g]
  exact congrArg₂ List.append (part_eq h l s hs 0 a)
    (congrArg₂ List.append (part_eq h l s hs 1 b)
      (congrArg₂ List.append (part_eq h l s hs 2 c) (part_eq h l s hs 3 d)))

theorem receipt_eq (l : Labels) (s : Full) (hs : (Transition.provisioned s).length = 2272)
    (h : Hidden) (p : Receipt) :
    _root_.profile6.receipt .alice (bytes 736 h) (bytes 64 p)
      l.old.toNat l.next.toNat (octets (Transition.provisioned s)) =
    bytes 64 (digest6 l s h ^^^ p) := by
  have e (x : BitVec (128+128)) : outOf (g := 128) (w := 128) x ++ padOf (g := 128) (w := 128) x = x :=
    KeyGrowth.joinKey_split (g := 128) (w := 128) x
  have g : outOf (g := 256) (w := 256) p ++ padOf (g := 256) (w := 256) p = p :=
    KeyGrowth.joinKey_split (g := 256) (w := 256) p
  let a := outOf (g := 256) (w := 256) p
  let b := padOf (g := 256) (w := 256) p
  have t := receipt_four l s hs h (outOf (g := 128) (w := 128) a)
    (padOf (g := 128) (w := 128) a) (outOf (g := 128) (w := 128) b)
    (padOf (g := 128) (w := 128) b)
  rw [e a,e b,show a ++ b = p from g] at t
  exact t

theorem bundle_layout (a b c : Block) :
    Spec.pads (bytes 1040 a) (bytes 1040 b) (bytes 1040 c) = bytes 3072 (bundle a b c) := by
  have t (x : Block) := (take_split 1024 16 (g := 8192) (w := 128) x rfl rfl).1
  rw [Spec.pads,t a,t b,t c,List.append_assoc]
  unfold bundle bytes toBytes
  rw [BitVec.toNat_cast]
  exact ((split_join 1024 2048 (outOf (g := 8192) (w := 128) a)
    (outOf (g := 8192) (w := 128) b ++ outOf (g := 8192) (w := 128) c) rfl rfl).trans
      (congrArg (List.append _) (split_join 1024 1024 (outOf (g := 8192) (w := 128) b) (outOf (g := 8192) (w := 128) c) rfl rfl))).symm

theorem secret_layout (v : Packed) :
    let u := padOf (g := 18176) (w := 6400) v
    let z := bytes 3072 v
    _root_.profile6.secret z = octets (Transition.provisioned (unpack (outOf v))) ∧
    _root_.profile6.receiptKey z = bytes 736 (outOf (g := 5888) (w := 512) u) ∧
    _root_.profile6.receiptMasks z = bytes 64 (padOf (g := 5888) (w := 512) u) := by
  let u := padOf (g := 18176) (w := 6400) v
  obtain ⟨a,b⟩ := take_split 2272 800 (g := 8320+9856) (w := 6400) v rfl rfl
  obtain ⟨c,d⟩ := take_split 736 64 (g := 5888) (w := 512) u rfl rfl
  have sec (z : Host.Bytes) : _root_.profile6.secret z = z.take 2272 := rfl
  have hid (z : Host.Bytes) : _root_.profile6.receiptKey z = (z.drop 2272).take 736 := rfl
  have msk (z : Host.Bytes) : _root_.profile6.receiptMasks z = (z.drop 2272).drop 736 := by
    rw [List.drop_drop]; rfl
  dsimp only
  rw [unpack_layout,sec,hid,msk,a,b]
  exact ⟨rfl,c,d⟩

def labelsFor (dev : Device) : Labels :=
  ⟨BitVec.ofNat 64 dev.label,BitVec.ofNat 64 (dev.label+1)⟩

theorem documents_eq (dev : Device) (k : Receiver.Bytes) (hk : k.length = 1040)
    (key : dev.dataKey = octets k) (fit : dev.label + 1 < 2^64) (a b c d : Block) :
    let docs := documents6 (labelsFor dev) k a b c d
    Spec.ticket _root_.profile6 dev (bytes 1040 d) = octets docs.1 ∧
    Spec.receipt _root_.profile6 dev (bytes 1040 a) (bytes 1040 b) (bytes 1040 c) =
      octets docs.2 ∧
    _root_.profile6.secret (Spec.pads (bytes 1040 a) (bytes 1040 b) (bytes 1040 c)) =
      octets (Transition.provisioned (unpack (outOf (bundle a b c)))) := by
  let l := labelsFor dev
  have old : l.old.toNat = dev.label := Nat.mod_eq_of_lt (by omega : dev.label < 2^64)
  have new : l.next.toNat = dev.label+1 := Nat.mod_eq_of_lt fit
  have t := ticket_eq l k hk d
  rw [old,new] at t
  let v := bundle a b c
  let u := padOf (g := 18176) (w := 6400) v
  have hs : (Transition.provisioned (unpack (outOf v))).length = 2272 := by
    rw [unpack_layout,toBytes_length]
  have e := receipt_eq l _ hs (outOf (g := 5888) (w := 512) u) (padOf (g := 5888) (w := 512) u)
  rw [old,new] at e
  obtain ⟨secret,hidden,masks⟩ := secret_layout v
  refine ⟨?_,?_,?_⟩
  · rw [Spec.ticket,key]; exact t
  · rw [Spec.receipt,bundle_layout,hidden,masks,secret]
    exact e
  · rw [bundle_layout]; exact secret

open WC (Tape tag)
abbrev R := RawB 1024 16
abbrev T := BitVec 128
abbrev B := Body 1024 16
abbrev MS := List (Nat × T)

theorem tag_bytes (k : Receiver.Bytes) (hk : k.length = 1104) (p : T) (v : R) :
    _root_.profile6.roundTag (octets k) (bytes 16 p) (bytes 1088 v) =
    bytes 16 (tag (Post.wideHash k) p v) := by
  have e := round_eq k (toBytes 16 p) (toBytes 1088 v) hk
    (toBytes_length _ _) (toBytes_length _ _)
  rw [ofBytes_toBytes 16 p rfl,ofBytes_toBytes 1088 v rfl] at e
  exact e

theorem cut_bytes (v : R) :
    let m := Retry.Pilot.derive (d := 8192) (v := 128) (c := 128) (w := 128) v
    Spec.cut (bytes 1088 v) =
      Material.mk (bytes 1040 m.chunk) (bytes 16 m.ack) (bytes 16 m.first) (bytes 16 m.second) := by
  let x := outOf (g := (8192+128)+128) (w := 128+128) v
  let y := padOf (g := (8192+128)+128) (w := 128+128) v
  have e : bytes 1088 v =
      (bytes 1040 (outOf (g := 8192+128) (w := 128) x) ++ bytes 16 (padOf (g := 8192+128) (w := 128) x)) ++
      (bytes 16 (outOf (g := 128) (w := 128) y) ++ bytes 16 (padOf (g := 128) (w := 128) y)) := by
    rw [split_bytes 1056 32 (g := (8192+128)+128) (w := 128+128) v rfl rfl,
      split_bytes 1040 16 (g := 8192+128) (w := 128) x rfl rfl,
      split_bytes 16 16 (g := 128) (w := 128) y rfl rfl]
  have parts (a b c d : Host.Bytes) (ha : a.length = 1040) (hb : b.length = 16)
      (hc : c.length = 16) :
      Spec.cut ((a ++ b) ++ (c ++ d)) = Material.mk a b c d := by
    rw [List.append_assoc,Spec.cut]
    simp only [slice,List.drop_zero,show 1072 = 1040+16+16 from rfl,
      show 1056 = 1040+16 from rfl,← List.drop_drop]
    rw [take_first _ _ ha,drop_first _ _ ha,take_first _ _ hb,drop_first _ _ hb,
      take_first _ _ hc,drop_first _ _ hc]
  rw [e,parts _ _ _ _ (bytes_len _ _) (bytes_len _ _) (bytes_len _ _)]
  simp only [Retry.Pilot.derive,Retry.Data.chunkOf,Retry.Data.confOf,Retry.maskOne,Retry.maskTwo,x,
      y]

def masks (ms : MS) : Table := ms.map fun p => (p.1,bytes 16 p.2)

theorem lookup (ms : MS) (i : Nat) :
    Sql.value (masks ms) i = (maskOf ms i).map (bytes 16) := by
  induction ms with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨j,b⟩
    unfold Sql.value dictGet masks at *
    by_cases e : j = i <;> simp only [List.map_cons,List.find?_cons,maskOf,e,decide_true,decide_false,ite_true,ite_false,ih] <;> rfl

theorem debit (ms : MS) (i : Nat) :
    Sql.without (masks ms) i = masks (spend ms i) := by
  induction ms with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨j,b⟩
    unfold Sql.without dictPop masks at *
    by_cases e : j = i <;> simp only [List.map_cons,List.filter_cons,spend,e,ne_eq,not_true,not_false_eq_true,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,ih]
def result (d : Device) (i : Nat) (z : Decision 1024 16 × Receiver.State 16) :
    Option Host.Bytes × Device :=
  let u := {d with masks := masks z.2.masks, checks := z.2.checks}
  match z.1 with
  | .accepted mat ack =>
    let ans := octets ack
    (some ans,{u with chunks := (i,bytes 1040 mat.chunk)::u.chunks, floor := i, recovery := if i < 12 then (i,ans,[])::u.recovery else u.recovery})
  | _ => (none,u)

theorem bytes_inj {n k : Nat} (eq : n = 8*k) (a b : BitVec n) :
    bytes k a = bytes k b ↔ a = b := by
  constructor
  · intro h
    have t := congrArg (List.map UInt8.toBitVec) h
    simp [bytes,octets,Function.comp_def] at t
    have u := congrArg (ofBytes n) t
    rwa [ofBytes_toBytes k a eq,ofBytes_toBytes k b eq] at u
  · intro h; rw [h]

theorem receiver_eq (k : Receiver.Bytes) (hk : k.length = 1104) (d : Device)
    (key : d.roundKey = octets k) (st : Receiver.State 16)
    (ms : d.masks = masks st.masks) (cnt : d.checks = st.checks)
    (i : Nat) (hi : i < 2^31) (above : d.floor < i)
    (cfg : Config) (strict : cfg.strict = true) (cap : atLimit cfg st.checks = false)
    (t : Tape B 2) :
    Spec.receive _root_.profile6 d i (bytes 1088 (Multipath.combine (firsts t)))
      (bytes 16 (Multipath.combine (seconds t))) =
      result d i (decideRound (m := 1) (Post.wideHash k) cfg st i t) := by
  have w : octets (bigBytes 4 i) = word i := (encode_eq 4 i).symm
  unfold Spec.receive decideRound
  simp only [Nat.not_le.mpr above,Nat.not_le.mpr hi,ite_false,strict,cap,Bool.false_eq_true,
    and_false,ite_true,Bool.not_true,ms,lookup]
  cases hm : maskOf st.masks i with
  | none =>
    simp only [Option.map_none,result,count,← ms,← cnt]
  | some pad =>
    simp only [Option.map_some,Retry.Pilot.receiveVeiled,Retry.Pilot.receive,key,tag_bytes k hk,
      bytes_inj (n := 128) (k := 16) rfl]
    split
    · simp only [key,result,Spec.grant,cut_bytes,debit,count,cnt,
        show ∀ a b, octets (a ++ b) = octets a ++ octets b from fun _ _ => List.map_append,w]
      rfl
    · simp only [key,result,debit,count,cnt]

def frame (i r : Nat) (x : B) := octets (encodeFrame 1024 16 ⟨i,r,x⟩)
theorem frame_eq (i r : Nat) (x : B) :
    frame i r x = word i ++ bytes 1088 x.1 ++ bytes 16 x.2 := by
  have w : octets (bigBytes 4 i) = word i := (encode_eq 4 i).symm
  rw [frame,encodeFrame]
  simp only [show ∀ a b, octets (a ++ b) = octets a ++ octets b from fun _ _ => List.map_append,w]
  rfl

def join (i : Nat) (t : Tape B 2) :=
  match t with
  | .cons a (.cons b .nil) => Spec.join (frame i 0 a) (frame i 1 b)

theorem join_eq (i : Nat) (hi : i < 2^31) (t : Tape B 2) :
    join i t = some (i,bytes 1088 (Multipath.combine (firsts t)),
      bytes 16 (Multipath.combine (seconds t))) := by
  cases t with
  | cons a xs =>
    cases xs with
    | cons b ys =>
      cases ys
      rw [join,frame_eq,frame_eq,Transfer.join_layout _ _ _ _ _
        (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _),
        Transfer.word_number i (by omega),bytes_xor,bytes_xor]
      have zero {w : Nat} (v : BitVec w) : v ^^^ (0 : BitVec w) = v := by simp
      simp only [firsts,seconds,Multipath.combine,zero]

def handle (d : Device) (i : Nat) (t : Tape B 2) : Option Host.Bytes × Device :=
  match join i t with
  | none => (none,d)
  | some (j,x,a) => Spec.receive _root_.profile6 d j x a

theorem window_eq (k : Receiver.Bytes) (hk : k.length = 1104) (d : Device)
    (key : d.roundKey = octets k) (st : Receiver.State 16)
    (ms : d.masks = masks st.masks) (cnt : d.checks = st.checks)
    (i : Nat) (lo : 8 ≤ i) (hi : i < 2^31) (above : d.floor < i)
    (cfg : Config) (strict : cfg.strict = true) (cap : atLimit cfg st.checks = false)
    {lab : Receiver.Bytes} (hl : lab.length = 8) {buf : Returns.Cache 1024 16}
    (g : Post.Segment 1024 16 lab buf i 1) (x : R) :
    let z := window 1 (Post.wideHash k) cfg lab buf st (Post.feed g x)
    ∃ dec, z.outcome = .complete i dec ∧
      handle d i ((Post.content g).body x) = result d i (dec,z.state) ∧
      z.buffer = Post.remaining g := by
  rw [Post.segment_exact _ _ _ _ _ hl lo hi]
  simp only [execute,hi,ite_true,wire]
  refine ⟨_,rfl,?_,trivial⟩
  rw [handle,join_eq _ hi]
  exact receiver_eq k hk d key st ms cnt i hi above cfg strict cap _

def unbytes (b : Host.Bytes) : Receiver.Bytes := b.map UInt8.toBitVec
theorem inv (b : Receiver.Bytes) : unbytes (octets b) = b := by
  simp [unbytes,octets,Function.comp_def]

def restore (d : Device) : Receiver.State 16 :=
  ⟨d.masks.map (fun z => (z.1,ofBytes 128 (unbytes z.2))), d.checks⟩

def observed (z : Option Host.Bytes × Device) : Ledger.Entry 1024 16 :=
  match z.1,z.2.chunks with
  | some a,(_,b)::_ => some (unbytes a,ofBytes 8320 (unbytes b))
  | _,_ => none

theorem restored (ms : MS) :
    (masks ms).map (fun z => (z.1,ofBytes 128 (unbytes z.2))) = ms := by
  induction ms with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨i,v⟩ := row
    change (i,ofBytes 128 (unbytes (bytes 16 v))) :: _ = _
    rw [bytes,inv,ofBytes_toBytes 16 v rfl]
    exact congrArg (List.cons (i,v)) ih

theorem result_exact (d : Device) (i : Nat) (z : Decision 1024 16) (s : Receiver.State 16) :
    let out := result d i (z,s)
    observed out = Ledger.record z ∧ out.2.roundKey = d.roundKey ∧
      out.2.masks = masks s.masks ∧ out.2.checks = s.checks ∧
      (d.floor < i → out.2.floor ≤ i) := by
  cases z <;> simp only [observed,result,Ledger.record,inv,bytes, true_and] <;>
    try omega
  case accepted m ack =>
    rw [ofBytes_toBytes 1040 m.chunk rfl]
    exact ⟨rfl,fun _ => Nat.le_refl _⟩

open Retry.Renewal.Returns (Cache names)
open Ledger (Book Entry record reply)
open Post (privateRow stage)
variable {lab : Receiver.Bytes} {buf : Cache 1024 16} {r : Nat}

def Ordered : {b : Cache 1024 16} → {n : Nat} → Net 1024 16 1 lab b n → Nat → Prop
  | _,_,.done,_ => True
  | _,_,.step j _ next,f => f < j ∧ ∀ u e, Ordered (next u e) j

def runBytes (cfg : Config) :
    {b : Cache 1024 16} → {n : Nat} → Net 1024 16 1 lab b n → List (Post.Slot 16) →
    MS → Device → MS → RawTape n → Book 1024 16 × MS
  | _,_,.done,_,_,d,_,.nil => ([],(restore d).masks)
  | _,_,.step j a next,prev,store,d,extra,.cons x xs =>
    let s := restore d
    if (if a.own then sendable cfg s.checks (names s.masks) (names (w := 16) extra) (ogate j prev)
        else probable cfg s.checks (names s.masks) (names (w := 16) extra) j) then
      let u := if a.own then ofBytes 128 (unbytes (_root_.profile6.roundTag d.roundKey
        (bytes 16 ((maskOf store j).getD 0)) (bytes 1088 x))) else 0
      let z := handle d j ((Post.content (a.batch u)).body x)
      let e := observed z
      let ex := if a.own then (if held s j then extra else spend extra j)
                else (if held s j then (j,(maskOf s.masks j).getD 0)::extra else extra)
      let out := runBytes cfg (next u e) (prev ++ [privateRow a u (reply e) x])
        (if a.own then stage store j x true else store) z.2 ex xs
      ((u,e)::out.1,out.2)
    else ([],s.masks)

theorem sent (k : Receiver.Bytes) (hk : k.length = 1104) (d : Device)
    (key : d.roundKey = octets k) (pad : T) (x : R) :
    ofBytes 128 (unbytes (_root_.profile6.roundTag d.roundKey (bytes 16 pad) (bytes 1088 x))) =
      tag (Post.wideHash k) pad x := by
  rw [key,tag_bytes _ hk,bytes,inv,ofBytes_toBytes 16 _ rfl]

theorem restore_eq (d : Device) (st : Receiver.State 16) (ms : d.masks = masks st.masks)
    (cnt : d.checks = st.checks) : restore d = st := by
  rw [restore,ms,cnt,restored]

theorem run_eq (k : Receiver.Bytes) (hk : k.length = 1104) (hl : lab.length = 8)
    (cfg : Config) (strict : cfg.strict = true)
    (P : Net 1024 16 1 lab buf r) (prev : List (Post.Slot 16)) (store : MS)
    (d : Device) (st : Receiver.State 16) (extra : MS) (xs : RawTape r)
    (key : d.roundKey = octets k) (ms : d.masks = masks st.masks)
    (cnt : d.checks = st.checks) (f : Nat) (floor : d.floor ≤ f) (ord : Ordered P f) :
    runBytes cfg P prev store d extra xs =
      Onward.run (Post.wideHash k) cfg P prev buf store st extra xs := by
  induction P generalizing prev store d st extra f with
  | done => cases xs; rw [runBytes,Onward.run,restore_eq d st ms cnt]
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      rw [Ordered] at ord
      have above := Nat.lt_of_le_of_lt floor ord.1
      have same := restore_eq d st ms cnt
      rw [runBytes,Onward.run]
      cases own : a.own with
      | true =>
        rw [sent k hk d key]
        simp only [same,ite_true]
        cases gate : sendable cfg st.checks (names st.masks) (names (w := 16) extra) (ogate j prev) with
        | false => rfl
        | true =>
          have good := gate
          unfold sendable at good
          rw [decide_eq_true_eq] at good
          have ge : ogate j prev = j := by
            unfold ogate at *
            split <;> simp_all
          rw [ge] at good
          let u : T := tag (Post.wideHash k) ((maskOf store j).getD 0) x
          let z := window 1 (Post.wideHash k) cfg lab b st (Post.feed (a.batch u) x)
          obtain ⟨dec,hz,hand,rem⟩ := window_eq k hk d key st ms cnt j good.1 good.2.1 above
            cfg strict good.2.2.2 hl (a.batch u) x
          obtain ⟨obs,ke,ma,co,fl⟩ := result_exact d j dec z.state
          have tail := ih u (record dec) (prev ++ [privateRow a u (reply (record dec)) x])
            (stage store j x true) _ z.state
            (if held st j then extra else spend extra j) xs
            (ke.trans key) ma co j (fl above) (ord.2 _ _)
          dsimp only [u,z] at hz hand obs rem tail
          simp only [ite_true,hz,hand,obs,rem]
          exact congrArg (fun z => ((u,record dec)::z.1,z.2)) tail
      | false =>
        simp only [same,Bool.false_eq_true,ite_false]
        cases gate : probable cfg st.checks (names st.masks) (names (w := 16) extra) j with
        | false => rfl
        | true =>
          have good := gate
          unfold probable at good
          rw [decide_eq_true_eq] at good
          let u : T := 0
          let z := window 1 (Post.wideHash k) cfg lab b st (Post.feed (a.batch u) x)
          obtain ⟨dec,hz,hand,rem⟩ := window_eq k hk d key st ms cnt j good.1 good.2.1 above
            cfg strict good.2.2.2 hl (a.batch u) x
          obtain ⟨obs,ke,ma,co,fl⟩ := result_exact d j dec z.state
          have tail := ih u (record dec) (prev ++ [privateRow a u (reply (record dec)) x])
            store _ z.state
            (if held st j then (j,(maskOf st.masks j).getD 0)::extra else extra) xs
            (ke.trans key) ma co j (fl above) (ord.2 _ _)
          dsimp only [u,z] at hz hand obs rem tail
          simp only [ite_true,hz,hand,obs,rem]
          exact congrArg (fun z => ((u,record dec)::z.1,z.2)) tail

variable {X : Type} {l : Nat}

def startDevice (k : Full) : Device :=
  { New.blank.dev with roundKey := octets k.2.1, dataKey := octets k.1, masks := masks k.2.2 }

def byteView (cfg : Config) (s : Session X r) (k : Full) (xs : RawTape r) : Post.PairView 1024 16 :=
  let P := shield s.plan
  let z := runBytes cfg P [] k.2.2 (startDevice k) [] xs
  (z.1,Post.localPay xs z.1 (ballot P z.1),z.2)

theorem view_eq (cfg : Config) (strict : cfg.strict = true) (s : Session X r)
    (ord : Ordered (shield s.plan) 0) (k : Full) (hk : k.2.1.length = 1104) (xs : RawTape r) :
    byteView cfg s k xs = Rounds.actual cfg s k.2 xs := by
  have e := run_eq k.2.1 hk s.size cfg strict (shield s.plan) [] k.2.2 (startDevice k)
    ⟨k.2.2,0⟩ [] xs rfl rfl rfl 0 (Nat.le_refl _) ord
  simp only [byteView,Rounds.actual,real,e]

def realRound (cfg : Config) (s : Session X r) (k : Full) (c : Dice r l) : Output :=
  let v := byteView cfg s k c.1
  if broken (shield s.plan) v || hit c.2.1 (guesses s v k.2.1) then none
  else some (k.2.1,v)

def sendBytes (lab : Labels) (p : Transition.Policy X) (k : Receiver.Bytes)
    (a b c d : Block) : Transition.Result X :=
  let z := Spec.pads (bytes 1040 a) (bytes 1040 b) (bytes 1040 c)
  let ticket := _root_.profile6.ticket .alice (octets k) lab.old.toNat lab.next.toNat
    [8,9,10] 11 (bytes 1040 d)
  let receipt := _root_.profile6.receipt .alice (_root_.profile6.receiptKey z)
    (_root_.profile6.receiptMasks z) lab.old.toNat lab.next.toNat (_root_.profile6.secret z)
  let seed := unpack (ofBytes 18176 (unbytes (_root_.profile6.secret z)))
  match parseTicket (unbytes ticket),parseReceipt (unbytes receipt) with
  | some t,some ans => check p false k seed t ans
  | _,_ => .inl true

theorem send_eq (lab : Labels) (p : Transition.Policy X) (k : Receiver.Bytes)
    (hk : k.length = 1040) (a b c d : Block) :
    sendBytes lab p k a b c d =
      send (configure lab p).policy (digest6 lab) false k a b c d := by
  let v := bundle a b c
  let u := padOf (g := 18176) (w := 6400) v
  let t := ticketText lab ^^^ outOf (g := 8192) (w := 128) d
  let code := (t,tag (dataHash k) (padOf (g := 8192) (w := 128) d) t)
  let seed := unpack (outOf v)
  let ans := digest6 lab seed (outOf (g := 5888) (w := 512) u) ^^^
    padOf (g := 5888) (w := 512) u
  have hs : (Transition.provisioned seed).length = 2272 := by
    unfold seed; rw [unpack_layout,toBytes_length]
  obtain ⟨secret,hidden,masks⟩ := secret_layout v
  have h := receipt_eq lab seed hs (outOf (g := 5888) (w := 512) u)
    (padOf (g := 5888) (w := 512) u)
  have cut : unpack (ofBytes 18176 (Transition.provisioned seed)) = seed := by
    unfold seed
    rw [unpack_layout,ofBytes_toBytes 2272 (outOf v) rfl]
  have tick := ticket_eq lab k hk d
  change _ = octets (wireTicket code) at tick
  have recpt := (receipt_iff _ ans).mpr rfl
  dsimp only [sendBytes]
  rw [bundle_layout,hidden,masks,secret,tick,h]
  rw [inv,inv,cut,bytes,inv,from_wire,recpt]
  dsimp only [send,configure,sealed,ans,u,v,code,seed,t]
  unfold check Transition.ideal
  rfl

def enactByte (choice : Choice X) (slots : List (Post.Slot 16))
    (pay : Post.Pay 1024 16) (old : Receiver.Bytes) (xs : List Block) : Transition.Result X :=
  match choice.early with
  | some u => match xs with
    | [d] => unsolicited false old u d
    | _ => .inl false
  | none =>
    if choice.offer && ready 11 slots pay then
      match xs with
      | [a,b,c,d] => sendBytes choice.labels choice.policy old a b c d
      | _ => .inl false
    else .inl false

theorem enact_eq (choice : Choice X) (slots : List (Post.Slot 16))
    (pay : Post.Pay 1024 16) (old : Receiver.Bytes) (hk : old.length = 1040)
    (xs : List Block) :
    enactByte choice slots pay old xs =
      enact (decideMode choice slots pay).1 false old xs := by
  unfold enactByte decideMode
  cases choice.early with
  | some u =>
    cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | none =>
    dsimp only
    split
    · split
      · exact send_eq _ _ _ hk _ _ _ _
      · rename_i h
        cases xs with
        | nil => rfl
        | cons a xs =>
          cases xs with
          | nil => rfl
          | cons b xs =>
            cases xs with
            | nil => rfl
            | cons c xs =>
              cases xs with
              | nil => rfl
              | cons d xs =>
                cases xs
                · exact False.elim (h _ _ _ _ rfl)
                · rfl
    · rfl

def byteEpoch (cfg : Config) (s : Session X r) (make : X → Choice X) (test : X → Bool)
    (k : Full) (c : Dice r l) : Transition.Result X :=
  match realRound cfg s k c with
  | none => .inl true
  | some (rk,v) =>
    let u := visible s.plan v.1 v.2.2
    let x := s.out u rk
    let slots := logOf (shield s.plan) u.1
    let marks := (decideMode (make x) slots u.2.1).2
    report (test x) (enactByte (make x) slots u.2.1 k.1 (collect s.plan v.1 marks))

def Good (k : Full) := k.1.length = 1040 ∧ k.2.1.length = 1104

theorem epoch_eq (cfg : Config) (strict : cfg.strict = true) (s : Session X r)
    (ord : Ordered (shield s.plan) 0) (make : X → Choice X) (test : X → Bool)
    (k : Full) (hk : Good k) (c : Dice r l) :
    byteEpoch cfg s make test k c = hybrid cfg s make test false false k c := by
  simp only [byteEpoch,realRound,view_eq cfg strict s ord k hk.2,hybrid,Rounds.step,
    Bool.false_eq_true,ite_false,Rounds.plain,Rounds.emit]
  split
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e,enact_eq _ _ _ _ hk.1]; rfl

theorem unpack_good (x : BitVec (8320+9856)) : Good (unpack x) :=
  by simp only [Good,unpack,decode,toBytes_length,and_self]

def preserves (z : Transition.Result X) := ∀ k x, z = .inr (k,x) → Good k

theorem enact_good (mode : Mode X) (k : Receiver.Bytes) (xs : List Block) (b : Bool) :
    preserves (report b (enact mode false k xs)) := by
  unfold enact
  split
  · simp only [send,check,Transition.ideal]
    split
    · intro _ _ h; cases h
    · split
      · intro k' y h; have e := congrArg Prod.fst (Sum.inr.inj h); dsimp only at e; subst k'; exact unpack_good _
      · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h

variable (cfg : Config) (policy : Lifetime.Controller X r l) (make : X → Choice X)
    (test : X → Bool)

def Increasing := ∀ x y, Ordered (shield (policy.select x y).plan) 0

/-- The game of the dispatcher bound. The key is drawn from `fullKeys`, one random bundle
from `randoms r l` per epoch. Side `false` runs the byte-level epoch `byteEpoch`; side `true`
runs the ideal side of the earlier lifetime bounds (`hybrid` with both switches set). -/
def byteMachine : Chain Full X (Random r l) :=
  ⟨fullKeys,randoms r l,fun side x k c =>
    let z := decodeInput policy x k.2 c
    let s := policy.select x z.1
    if side then hybrid cfg s make test true true k z.2
    else byteEpoch cfg s make test k z.2,test⟩

theorem step_good (x : X) (k : Full) (c : Random r l) :
    preserves ((machine cfg policy make test).step false x k c) := by
  have h (s : Session X r) (o : Output) : preserves (deliver s make test false k.1 o) := by
    cases o with
    | none => intro _ _ h; cases h
    | some z =>
      rcases z with ⟨rk,v⟩
      simp only [deliver,process]
      exact enact_good _ _ _ _
  exact h _ _

theorem chain_eq (strict : cfg.strict = true) (ord : Increasing policy)
    (side : Bool) (x : X) (k : Full) (hk : Good k)
    {n : Nat} (cs : Tape (Random r l) n) :
    (byteMachine cfg policy make test).run side k x cs =
    (machine cfg policy make test).run side k x cs := by
  cases side with
  | true =>
    clear hk
    induction cs generalizing k x with
    | nil => rfl
    | cons c cs ih =>
      rw [Chain.run,Chain.run]
      have eq : (byteMachine cfg policy make test).step true x k c =
          (machine cfg policy make test).step true x k c := rfl
      rw [eq]
      cases (machine cfg policy make test).step true x k c with
      | inl b => rfl
      | inr z => exact ih _ _
  | false =>
    induction cs generalizing k x with
    | nil => rfl
    | cons c cs ih =>
      rw [Chain.run,Chain.run]
      have eq : (byteMachine cfg policy make test).step false x k c =
          (machine cfg policy make test).step false x k c := by
        exact epoch_eq cfg strict _ (ord x _) make test k hk _
      rw [eq]
      cases g : (machine cfg policy make test).step false x k c with
      | inl b => rfl
      | inr z =>
        rcases z with ⟨h,y⟩
        exact ih _ _ (step_good cfg policy make test x k c _ _ g)

theorem support_full (k : Full) (mem : k ∈ fullKeys) : Good k := by
  unfold fullKeys Counting.pairs at mem
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  unfold seeds Counting.pairs at hb
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp hb
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
  exact ⟨(Retry.TargetBound.byte_support _ _).mp ha,(Retry.TargetBound.byte_support _ _).mp hc⟩

theorem scores (strict : cfg.strict = true) (ord : Increasing policy)
    (n : Nat) (side : Bool) (x : X) :
    (byteMachine cfg policy make test).score n side x =
    (machine cfg policy make test).score n side x := by
  simp only [Chain.score,byteMachine,machine]
  apply mass_congr_mem fullKeys
  intro k hk
  apply Counting.mass_congr
  intro cs
  exact congrArg Retry.RootPair.flag (chain_eq cfg policy make test strict ord side x k (support_full k hk) cs)

local notation "docScale" => (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))
local notation "docFee" => (Retry.Renewal.R 1024 16 * List.length (WC.words 512) + 8*(2^128*Retry.Renewal.R 1024 16))

theorem byte_privacy (strict : cfg.strict = true) (ord : Increasing policy)
    (n : Nat) (a b : Bool) (x : X) :
    let t := byteMachine cfg policy make test
    scale * docScale * t.score n a x ≤ scale * docScale * t.score n b x +
      n * (docScale * charge cfg r l + scale * docFee) *
        (fullKeys.length * (WC.tapes (randoms r l) n).length) := by
  dsimp only
  rw [scores cfg policy make test strict ord,scores cfg policy make test strict ord]
  simpa only [machine] using lifetime_stream cfg policy make test strict n a b x

theorem byte_alarm (strict : cfg.strict = true) (ord : Increasing policy)
    (n : Nat) (x : X) :
    scale * docScale * (byteMachine cfg policy make (fun _ => false)).score n false x ≤
      n * (docScale * charge cfg r l + scale * docFee) *
        (fullKeys.length * (WC.tapes (randoms r l) n).length) := by
  rw [scores cfg policy make _ strict ord]
  simpa only [machine] using stream_alarm cfg policy make strict n x

/-- Consecutive honest names satisfy the order constraint for arbitrary reply rules. -/
def consecutive (answer : Nat → Option Receiver.Bytes → Nat → Option (BitVec 128)) :
    (n i : Nat) → 8 ≤ i → i + n ≤ 2^31 → Live.Schedule n
  | 0, _, _, _ => .done
  | n+1, i, lo, hi => .step i lo (by omega) (answer i)
      (fun _ _ => consecutive answer n (i+1) (by omega) (by omega))

theorem transport_ordered (p : Net 1024 16 1 lab [] r) (f : Nat)
    (e : Net 1024 16 1 lab buf r = Net 1024 16 1 lab [] r)
    (hb : buf = []) (h : Ordered (shield p) f) : Ordered (shield (e.mpr p)) f := by
  subst buf
  exact h

theorem consecutive_ordered (hl : lab.length = 8)
    (answer : Nat → Option Receiver.Bytes → Nat → Option (BitVec 128))
    (n i f : Nat) (lo : 8 ≤ i) (hi : i + n ≤ 2^31) (lt : f < i) (ys : Post.SplitTape n) :
    Ordered (shield (Onward.launch hl (consecutive answer n i lo hi) ys)) f := by
  induction n generalizing i f with
  | zero => cases ys; simp [consecutive,Onward.launch,shield,Ordered]
  | succ n ih =>
    cases ys with
    | cons y ys =>
      rw [consecutive,Onward.launch,shield,Ordered]
      refine ⟨lt,fun _ _ => transport_ordered _ _ _ ?_ (ih (i+1) i (by omega) (by omega) (by omega) ys)⟩
      simp [Live.send,Post.outbound,Post.remaining,Post.Two.remaining,Post.pairBatch,drop]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.HashBridge
