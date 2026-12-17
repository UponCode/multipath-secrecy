import JournalGame
set_option autoImplicit false
set_option exponentiation.threshold 20000

/-!
# Dispatcher: one observed route, local calls and the host score

`Execution.experiment` runs the translated controller of `HostSource.lean` with a peer that
chooses each command. Here the peer is a `Dispatcher`: it observes one route, decides from the
network log `visibleLog` alone, and turns the full history and that decision into a local call.
`visibleLog` keeps the frames of the observed route, the answers and the published documents.
It drops the other route, local batches and every other local result.

`hostScore` counts, over every 2272-byte seed and every tape of random bundles, the runs whose
network log passes a Boolean test. `seed_and_trace` rewrites it as a count over the keys of the
game (`fullKeys`) and the same tapes. `emit` and `shadow` replay the game `byteMachine` epoch by
epoch on the network log.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Host.HashBridge Counting
open WC (mass Tape)
open Retry.RootPair (flag)

/-- The wire sees exactly one route. Local API results are silent. -/
inductive Notice where
  | frame (x : Bytes)
  | answer (x : Bytes)
  | ticket (x : Bytes)
deriving DecidableEq
/-- The network log that the observer sees. -/
abbrev Log := List Notice
/-- What the observer sees of one controller result: the frame of the observed route, an
answer or a published document. Every other result is dropped. -/
def project (right : Bool) : Option Shown → Option Notice
  | some (.frames [x,y]) | some (.recovered (.frames x y)) =>
    some (.frame (Host.Transfer.route right (x,y)))
  | some (.reply (some a)) | some (.recovered (.ack a)) => some (.answer a)
  | some (.document a) => some (.ticket a)
  | _ => none

/-- The network log of a run on route `right`. -/
def visibleLog (right : Bool) (xs : List (Option Shown)) := xs.filterMap (project right)

/-- The network decision that a dispatcher passes to its local call. -/
inductive Directive where
  | deliver
  | delay
  | discard
  | replace (x : Bytes)

/-- A dispatcher observes route `right`, decides from the network log alone, and turns the full
result history and that decision into the next command (`none` stops the run). -/
structure Dispatcher where
  right : Bool
  decide : Log → Directive
  localCall : List (Option Shown) → Directive → Option Call

def input (d : Dispatcher) (xs : List (Option Shown)) := d.decide (visibleLog d.right xs)
/-- The peer of `Execution.experiment` that a dispatcher defines. -/
def driver (d : Dispatcher) : Peer := ⟨fun xs => d.localCall xs (input d xs)⟩

theorem separated (d : Dispatcher) (a b : List (Option Shown))
    (same : visibleLog d.right a = visibleLog d.right b) :
    input d a = input d b := congrArg d.decide same

theorem local_release (d : Dispatcher) (a b : List (Option Shown)) (v : Batch) :
    input d (a ++ some (.batch v) :: b) = input d (a ++ b) := by
  apply separated; simp [visibleLog,List.filterMap_cons,project]

theorem one_route (d : Dispatcher) (pre post : List (Option Shown)) (a b c e : Bytes)
    (same : Host.Transfer.route d.right (a,b) = Host.Transfer.route d.right (c,e)) :
    input d (pre ++ some (.frames [a,b]) :: post) =
    input d (pre ++ some (.recovered (.frames c e)) :: post) := by
  apply separated; simp [visibleLog,project,same]

/-- The boot record with the provisioning seed `key` as its only coin. -/
def withSeed (b : Boot) (key : Bytes) : Boot := {b with env := {b.env with coins := [key]}}

noncomputable def wire (b : Boot) (d : Dispatcher) (ws : List (List Bytes)) : Log :=
  match experiment b (driver d) ws with
  | none => []
  | some (_,xs) => visibleLog d.right xs

theorem wire_eq (b : Boot) (d : Dispatcher) (ws : List (List Bytes)) :
    wire b d ws = visibleLog d.right (actual b (driver d) ws).2 := by
  obtain ⟨_,h,_⟩ := full_trace b (driver d) ws
  rw [wire,h]

variable {r l n : Nat}
abbrev Coins (r l : Nat) := Lifetime.Random r l
abbrev Policy (r l : Nat) := Lifetime.Controller Log r l
abbrev Rotate := Log → Choice Log
abbrev Cfg := Retry.Receiver.Config

/-- Slot order consumes only the two real tapes. The replacement tape is never passed to the host.
-/
inductive Slot where
  | ordinary
  | lost
  | silent
def distribute : List Slot → List Bytes → List Bytes → List (List Bytes)
  | [],_,_ => []
  | .silent::ss,x,y => [] :: distribute ss x y
  | .ordinary::ss,x,y => x.head?.toList :: distribute ss x.tail y
  | .lost::ss,x,y => y.head?.toList :: distribute ss x y.tail

def wordsOf {k : Nat} (x : Lifetime.Input k) :=
  (Peer.drawn (fun v => [HashBridge.bytes 2192 v]) x).flatten

/-- The random words given to the host, epoch by epoch: the two real tapes of each bundle,
distributed over the slots by `distribute`. The replacement tape of the ideal side is not
passed. -/
def supply (schedule : List Slot) : {n : Nat} → Tape (Coins r l) n → List (List Bytes)
  | _,.nil => []
  | _,.cons c cs =>
    distribute schedule (wordsOf c.1) (wordsOf c.2.1) ++ supply schedule cs

/-- One epoch of the game on the network log `x`: `none` if the round is refused, otherwise the
network log of the epoch and the game decision (stop with alarm, plain stop, or the next key
and log). -/
def emit (cfg : Cfg) (p : Policy r l) (f : Rotate) (x : Log) (k : Full) (c : Coins r l) :
    Option (Log × Transition.Result Log) :=
  let z := decodeInput p x k.2 c
  let s := p.select x z.1
  match realRound cfg s k z.2 with
  | none => none
  | some (rk,v) =>
    let u := Stream.visible s.plan v.1 v.2.2
    let y := s.out u rk
    let slots := logOf (shield s.plan) u.1
    let marks := (decideMode (f y) slots u.2.1).2
    some (y,enactByte (f y) slots u.2.1 k.1 (collect s.plan v.1 marks))

/-- The game's prediction of the final network log: `emit` epoch by epoch; `none` after a
refused round or an alarm. -/
def shadow (cfg : Cfg) (p : Policy r l) (f : Rotate) :
    {n : Nat} → Full → Log → Tape (Coins r l) n → Option Log
  | _,_,x,.nil => some x
  | _,k,x,.cons c cs =>
    match emit cfg p f x k c with
    | none | some (_, .inl true) => none
    | some (y, .inl false) => some y
    | some (_, .inr (k',x')) => shadow cfg p f k' x' cs

def evaluate (test : Log → Bool) : Option Log → Bool
  | none => true
  | some y => test y

def respond (test : Log → Bool) : Option (Log × Transition.Result Log) → Transition.Result Log
  | none => .inl true
  | some (y,z) => report (test y) z

theorem step_eq (cfg : Cfg) (p : Policy r l) (f : Rotate) (test : Log → Bool)
    (k : Full) (x : Log) (c : Coins r l) :
    (byteMachine cfg p f test).step false x k c = respond test (emit cfg p f x k c) := by
  simp only [byteMachine,emit,byteEpoch,Bool.false_eq_true,ite_false]
  generalize realRound _ _ _ _ = z
  cases z with
  | none => rfl
  | some z => cases z; rfl

theorem shadow_eq (cfg : Cfg) (p : Policy r l) (f : Rotate) (test : Log → Bool)
    (k : Full) (x : Log) (cs : Tape (Coins r l) n) :
    evaluate test (shadow cfg p f k x cs) =
    (byteMachine cfg p f test).run false k x cs := by
  induction cs generalizing k x with
  | nil => rfl
  | cons c cs ih =>
    rw [shadow,Chain.run,step_eq]
    cases emit cfg p f x k c with
    | none => rfl
    | some z =>
      obtain ⟨y,z⟩ := z
      cases z with
      | inl b => cases b <;> rfl
      | inr v => exact ih _ _

/-- A host system: boot record, dispatcher, slot order, receiver configuration, policy and
rotation rule. -/
structure System (r l : Nat) where
  b : Boot
  d : Dispatcher
  order : List Slot
  cfg : Cfg
  p : Policy r l
  f : Rotate

variable (a : System r l)

/-- All tapes of `n` random bundles. -/
def tapes (r l n : Nat) := WC.tapes (randoms r l) n
/-- A count over every key of `fullKeys` and every tape of `n` bundles. -/
def count (r l n : Nat) (g : Full → Tape (Coins r l) n → Nat) :=
  mass fullKeys fun k => mass (tapes r l n) (g k)

def actualLog (key : Bytes) (cs : Tape (Coins r l) n) :=
  visibleLog a.d.right (actual (withSeed a.b key) (driver a.d) (supply a.order cs)).2

/-- The number of runs, over every 2272-byte seed and every tape of `n` bundles, whose network
log passes `test`. -/
noncomputable def hostScore (n : Nat) (test : Log → Bool) :=
  mass (Host.Transfer.draws 2272) fun key =>
    mass (tapes r l n) fun cs =>
      flag (test (wire (withSeed a.b key) a.d (supply a.order cs)))

/-- The network log of the host run from the seed `pack k`. -/
def sampleLog (k : Full) (cs : Tape (Coins r l) n) :=
  actualLog a (Host.Transfer.pack k) cs

/-- The game's prediction for key `k` and tape `cs`. -/
def prediction (k : Full) (cs : Tape (Coins r l) n) := shadow a.cfg a.p a.f k [] cs

/-- Compares the complete log, independent of the choice of statistical test.
    A game alarm is already charged separately. -/
def miss (h : Log) : Option Log → Nat
  | none => 0
  | some y => if h = y then 0 else 1

/-- The number of key and tape pairs whose prediction exists and differs from the host's
network log. -/
def unmatched (n : Nat) :=
  count r l n (fun k cs => miss (sampleLog a k cs) (prediction a k cs))

/-- `hostScore` as a count over `fullKeys` and the host's network log (by `seedLaw`). -/
theorem seed_and_trace (n : Nat) (test : Log → Bool) :
    hostScore a n test = count r l n (fun k cs => flag (test (sampleLog a k cs))) := by
  unfold hostScore count
  rw [← Host.Transfer.seedLaw]
  apply mass_congr
  intro k
  apply mass_congr
  intro cs
  rw [wire_eq]
  rfl

def costScale := scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))
def allowance (cfg : Cfg) (r l n : Nat) := n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (tapes r l n).length)

/-- The score of `byteMachine` on side `side`: `false` real, `true` ideal. -/
def gameScore (n : Nat) (test : Log → Bool) (side : Bool) :=
  (byteMachine a.cfg a.p a.f test).score n side []

/-- The real side of the game counts `test` on the predictions. -/
theorem shadow_count (n : Nat) (test : Log → Bool) :
    gameScore a n test false =
      count r l n (fun k cs => flag (evaluate test (prediction a k cs))) := by
  unfold gameScore Chain.score count
  simp only [byteMachine,tapes]
  apply mass_congr fullKeys
  intro k
  apply mass_congr (WC.tapes (randoms r l) n)
  intro cs
  exact congrArg flag (shadow_eq a.cfg a.p a.f test k [] cs).symm

theorem count_le (g h : Full → Tape (Coins r l) n → Nat)
    (lt : ∀ k cs, g k cs ≤ h k cs) :
    count r l n g ≤ count r l n h :=
  mass_mono _ (fun k => mass_mono _ (lt k))

theorem count_add (g h : Full → Tape (Coins r l) n → Nat) :
    count r l n (fun k cs => g k cs + h k cs) = count r l n g + count r l n h := by
  simp only [count,mass_add]

theorem transfer (n : Nat) (test : Log → Bool) :
    hostScore a n test ≤ gameScore a n test false + unmatched a n ∧
    gameScore a n test false ≤
      hostScore a n test + unmatched a n + gameScore a n (fun _ => false) false := by
  rw [seed_and_trace,shadow_count,shadow_count]
  unfold unmatched
  constructor
  · rw [← count_add]
    apply count_le
    intro k cs
    cases prediction a k cs with
    | none => simp [miss,evaluate,flag]; split <;> decide
    | some y =>
      simp only [miss,evaluate]
      split
      · rename_i e; rw [e,Nat.add_zero]
        exact Nat.le_refl _
      · have small (b : Bool) : flag b ≤ 1 := by cases b <;> decide
        exact Nat.le_trans (small _) (Nat.le_add_left _ _)
  · rw [← count_add,← count_add]
    apply count_le
    intro k cs
    cases prediction a k cs with
    | none => exact Nat.le_add_left _ _
    | some y =>
      simp only [miss,evaluate]
      split
      · rename_i e; rw [e]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · have small (b : Bool) : flag b ≤ 1 := by cases b <;> decide
        exact Nat.le_trans (small _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem combine_bounds {H R I A D S E : Nat}
    (uv : H ≤ R + D ∧ R ≤ H + D + A)
    (p : S * R ≤ S * I + E) (q : S * I ≤ S * R + E) (z : S * A ≤ E) :
    S * H ≤ S * I + E + S * D ∧ S * I ≤ S * H + S * D + E + E := by
  have h := Nat.mul_le_mul_left S uv.1
  have g := Nat.mul_le_mul_left S uv.2
  rw [Nat.mul_add] at h
  rw [Nat.mul_add,Nat.mul_add] at g
  exact ⟨Nat.le_trans h (Nat.add_le_add_right p _),
    Nat.le_trans q (Nat.add_le_add_right (Nat.le_trans g (Nat.add_le_add_left z _)) _)⟩

local notation "D" => (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)))
theorem joint (strict : a.cfg.strict = true) (order : Increasing a.p)
    (n : Nat) (test : Log → Bool) :
    D * hostScore a n test ≤ D * (byteMachine a.cfg a.p a.f test).score n true [] +
      (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge a.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) + D * unmatched a n ∧
    D * (byteMachine a.cfg a.p a.f test).score n true [] ≤ D * hostScore a n test +
      D * unmatched a n + (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge a.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) + (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge a.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) :=
  combine_bounds (transfer a n test)
    (byte_privacy a.cfg a.p a.f test strict order n false true [])
    (byte_privacy a.cfg a.p a.f test strict order n true false [])
    (byte_alarm a.cfg a.p a.f strict order n [])

/-- The 2192-byte sender draw is exactly the concatenation used by decodeInput. -/
abbrev Draw := BitVec (8704+8832)
def raw (v : Draw) : HashBridge.R := KeyGrowth.outOf (g := 8704) (w := 8832) v
def share (v : Draw) := KeyGrowth.padOf (g := 8704) (w := 8832) v
def framesOf (j : Nat) : Tape B 2 → Bytes × Bytes
  | .cons x (.cons y .nil) => (HashBridge.frame j 0 x,HashBridge.frame j 1 y)

def honest (v : Draw) (u : T) : Tape B 2 :=
  let z := Post.openShare (share v)
  .cons z (.cons (raw v ^^^ z.1, u ^^^ z.2) .nil)

theorem move_exact {lab : Receiver.Bytes} (hl : lab.length = 8) (j : Nat)
    (lo : 8 ≤ j) (hi : j < 2^31)
    (answers : Option Receiver.Bytes → Nat → Option (BitVec 128)) (v : Draw) (u : T) :
    (Post.content ((Live.send hl j lo hi (share v) answers).batch u)).body (raw v) =
      honest v u := by
  let z := Post.openShare (share v)
  change Tape.cons z (.cons (raw v ^^^ z.1,u ^^^ z.2 ^^^ 0) .nil) = _
  rw [show ∀ x : T, x ^^^ (0:T) = x from fun x => by simp]
  rfl

theorem send_exact (k : Receiver.Bytes) (hk : k.length = 1104) (p : T)
    (j : Nat) (v : Draw) :
    Spec.frames mathematical (octets k) (bytes 16 p) j (bytes 2192 v) =
    framesOf j (honest v (WC.tag (Post.wideHash k) p (raw v))) := by
  have layout : bytes 2192 v = bytes 1088 (raw v) ++
      (bytes 1088 (Post.openShare (share v)).1 ++ bytes 16 (Post.openShare (share v)).2) := by
    rw [split_bytes 1088 1104 (g := 8704) (w := 8832) v rfl rfl]
    exact congrArg (List.append (bytes 1088 (raw v)))
      (split_bytes 1088 16 (g := 8704) (w := 128) (share v) rfl rfl)
  rw [layout,crypto_eq,Host.Transfer.layout _ _ _ _ _ _ _
    (bytes_len _ _) (bytes_len _ _) (bytes_len _ _),tag_bytes k hk,bytes_xor,bytes_xor]
  simp only [framesOf,honest,frame_eq]

theorem receive_exact (s : State) (d : Device) (dev : s.dev s.bob = some d)
    (g : Shape d) (cap : d.checks < d.checkCap)
    (j : Nat) (hi : j < 2^31) (t : Tape B 2) :
    let f := framesOf j t
    let z := HashBridge.handle d j t
    perform s (.receive f.1 f.2) =
      some {s.withDev s.bob z.2 with box := some (.reply z.1)} := by
  have h : Spec.join (framesOf j t).1 (framesOf j t).2 = HashBridge.join j t := by
    cases t with
    | cons x xs => cases xs with
      | cons y ys => cases ys; rfl
  rw [join_eq j hi] at h
  have e := check_eq d g _ _ _ _ j h hi cap
  simp only [perform,dev,h,Option.bind_eq_bind,Option.bind,e,crypto_eq,HashBridge.handle,
    join_eq j hi,pure]

theorem start_exact (s : State) (d : Device) (dev : s.dev s.alice = some d)
    (k : Receiver.Bytes) (hk : k.length = 1104) (key : d.roundKey = octets k)
    (j : Nat) (v : Draw) (p : T) (hm : Sql.value d.masks j = some (bytes 16 p)) :
    let fs := framesOf j (honest v (WC.tag (Post.wideHash k) p (raw v)))
    ∃ t, play s [[some (.start j (bytes 2192 v)),none]] =
      some (t,[some (.frames [fs.1,fs.2])]) := by
  simp [play,replay,event,perform,dev,hm,key,send_exact k hk]

open Ledger (Book Entry)
open Retry.Renewal.Returns (Cache)
variable {lab : Receiver.Bytes} {buf : Cache 1024 16}

def replies (e : Entry 1024 16) : Log :=
  match e with
  | none => []
  | some (a,_) => [.answer (octets a)]

def observeReplies (xs : Book 1024 16) := xs.map fun p => replies p.2

theorem safe_replies (P : Net 1024 16 1 lab buf r) (xs : Book 1024 16)
    (f : Nat → Block) : observeReplies (rekey P f xs) = observeReplies xs := by
  induction P generalizing xs f with
  | done => rfl
  | step j m next ih =>
    cases xs with
    | nil => rfl
    | cons row ys =>
      obtain ⟨u,e⟩ := row
      have keep : replies (revise j (f 0) e) = replies e := by
        unfold revise; split
        · cases e <;> rfl
        · rfl
      rw [rekey]
      change replies (revise j (f 0) e) :: observeReplies _ = replies e :: observeReplies ys
      rw [keep]
      split <;> rw [ih]

theorem visible_replies (P : Net 1024 16 1 lab buf r) (xs : Book 1024 16) (p : MS) :
    observeReplies (Stream.visible P xs p).1 = observeReplies xs :=
  safe_replies P xs (fun _ => 0)

def greet (i : Nat) (v : Draw) := Notice.frame (HashBridge.frame i 0 (Post.openShare (share v)))
def packet (i : Nat) (v : Draw) (d : Device) (t : Tape B 2) : Log :=
  greet i v :: replies (observed (HashBridge.handle d i t))

theorem answer_bytes (d : Device) (i : Nat) (t : Tape B 2) (hi : i < 2^31) :
    let z := HashBridge.handle d i t
    visibleLog false [some (.reply z.1)] = replies (observed z) := by
  simp only [HashBridge.handle,join_eq i hi]
  generalize bytes 1088 _ = x
  generalize bytes 16 _ = p
  unfold Spec.receive
  split
  · rfl
  split
  · rfl
  split
  · change [Notice.answer _] = [Notice.answer (octets (unbytes _))]
    simp [octets,unbytes,Function.comp_def]
  · rfl

def feed (i : Nat) (t : Tape B 2) : Journal :=
  [some (.receive (framesOf i t).1 (framesOf i t).2),none]

def draw (i : Nat) (v : Draw) : Journal := [some (.start i (bytes 2192 v)),none]

theorem delivery (s : State) (d : Device) (dev : s.dev s.bob = some d)
    (g : Shape d) (cap : d.checks < d.checkCap)
    (j : Nat) (hi : j < 2^31) (t : Tape B 2) :
    let z := HashBridge.handle d j t
    play s [feed j t] =
      some ({s.withDev s.bob z.2 with box := none},[some (.reply z.1)]) := by
  have h := receive_exact s d dev g cap j hi t
  dsimp only at h
  simp only [play,feed,replay,List.foldlM_cons,event,h,Option.map_some,Option.bind_eq_bind,
    Option.bind,List.foldlM_nil]
  rfl

def block (s : State) (d : Device) (i : Nat) (t : Tape B 2) : State :=
  {s.withDev s.bob (HashBridge.handle d i t).2 with box := none}

theorem play_append (s t u : State) (p q : List Journal) (xs ys : List (Option Shown))
    (left : play s p = some (t,xs)) (right : play t q = some (u,ys)) :
    play s (p ++ q) = some (u,xs ++ ys) := by
  induction p generalizing xs s with
  | nil =>
    simp only [play,Option.some.injEq,Prod.mk.injEq] at left
    rcases left with ⟨rfl,rfl⟩
    exact right
  | cons z zs ih =>
    cases h : replay (s,[]) z with
    | none => simp [play,h] at left
    | some mid =>
      obtain ⟨a,b⟩ := mid
      cases k : play a zs with
      | none => simp [play,h,k] at left
      | some endp =>
        obtain ⟨t',v⟩ := endp
        simp [play,h,k] at left
        rcases left with ⟨rfl,rfl⟩
        simp [play,h,ih _ _ k]

def Interlude (s t : State) (js : List Journal) : Prop :=
  ∃ xs, play s js = some (t,xs) ∧ ∀ o ∈ xs, project false o = none

theorem quiet (s t : State) (js : List Journal) (h : Interlude s t js) :
    ∃ xs, play s js = some (t,xs) ∧ visibleLog false xs = [] := by
  obtain ⟨xs,h,e⟩ := h
  refine ⟨xs,h,?_⟩
  unfold visibleLog
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,e x (List.mem_cons_self ..)]
    exact ih (fun y hy => e y (List.mem_cons_of_mem _ hy))

def SameCore (x y : Device) :=
  x.floor = y.floor ∧ (∀ i, Sql.value x.masks i = Sql.value y.masks i) ∧ x.roundKey = y.roundKey

theorem equivalent (x y : Device) (h : SameCore x y) (i : Nat) (hi : i < 2^31)
    (t : Tape B 2) :
    observed (HashBridge.handle x i t) = observed (HashBridge.handle y i t) := by
  rw [HashBridge.handle,HashBridge.handle,join_eq i hi]
  obtain ⟨a,b,c⟩ := h
  simp only [Spec.receive,a,b i,c]
  split
  · rfl
  split
  · rfl
  split <;> rfl

def launched (s : State) (i : Nat) (v : Draw) : Option State := do
  let u ← perform s (.start i (bytes 2192 v))
  return {u with box := none}

structure Round (s t : State) (js : List Journal) (i : Nat) (v : Draw)
    (d : Device) (frames : Tape B 2) : Prop where
  path : ∃ (pre : List Journal) (a b : State) (sender receiver : Device) (middle : List Journal),
    js = pre ++ [draw i v] ++ middle ++ [feed i frames] ∧
    Interlude s a pre ∧ a.dev a.alice = some sender ∧
    (∃ pad, Sql.value sender.masks i = some pad) ∧
    (∃ u, launched a i v = some u ∧ Interlude u b middle) ∧
    b.dev b.bob = some receiver ∧ Shape receiver ∧ receiver.checks < receiver.checkCap ∧
    SameCore receiver d ∧ i < 2^31 ∧ t = block b receiver i frames

theorem left_start (s : State) (d : Device) (dev : s.dev s.alice = some d)
    (j : Nat) (v : Draw) (pad : Bytes) (hm : Sql.value d.masks j = some pad)
    (t : State) (e : launched s j v = some t) :
    ∃ xs, play s [draw j v] = some (t,xs) ∧ visibleLog false xs = [greet j v] := by
  have h : (Spec.frames mathematical d.roundKey pad j (bytes 2192 v)).1 =
      HashBridge.frame j 0 (Post.openShare (share v)) := by
    have layout : bytes 2192 v = bytes 1088 (raw v) ++
        (bytes 1088 (Post.openShare (share v)).1 ++ bytes 16 (Post.openShare (share v)).2) := by
      rw [split_bytes 1088 1104 (g := 8704) (w := 8832) v rfl rfl]
      exact congrArg (List.append (bytes 1088 (raw v)))
        (split_bytes 1088 16 (g := 8704) (w := 128) (share v) rfl rfl)
    rw [layout,Host.Transfer.layout _ _ _ _ _ _ _ (bytes_len _ _) (bytes_len _ _) (bytes_len _ _),
      HashBridge.frame_eq]
  let fs := Spec.frames mathematical d.roundKey pad j (bytes 2192 v)
  refine ⟨[some (.frames [fs.1,fs.2])],?_,congrArg (fun x => [Notice.frame x]) h⟩
  simp [launched,perform,dev,hm] at e
  subst t
  simp [play,draw,replay,event,perform,dev,hm,fs]

theorem round_view (s t : State) (js : List Journal) (i : Nat) (v : Draw)
    (d : Device) (frames : Tape B 2) (h : Round s t js i v d frames) :
    ∃ xs, play s js = some (t,xs) ∧ visibleLog false xs = packet i v d frames := by
  obtain ⟨pre,a,b,da,db,mid,rfl,ha,da0,⟨pad,hp⟩,⟨u,eq,hm⟩,dev,g,cap,sc,hi,rfl⟩ := h.path
  obtain ⟨x,hx,ex⟩ := quiet _ _ _ ha
  obtain ⟨y,hy,ey⟩ := left_start _ _ da0 _ _ pad hp _ eq
  obtain ⟨z,hz,ez⟩ := quiet _ _ _ hm
  have w := delivery _ _ dev g cap i hi frames
  have p := play_append _ _ _ _ _ _ _ (play_append _ _ _ _ _ _ _
    (play_append _ _ _ _ _ _ _ hx hy) hz) w
  refine ⟨_,p,?_⟩
  have app (x y : List (Option Shown)) :
      visibleLog false (x ++ y) = visibleLog false x ++ visibleLog false y := List.filterMap_append
  rw [app,app,app,ex,ey,ez,answer_bytes db i frames hi,equivalent db d sc i hi frames]
  rfl

open Retry.Renewal.Returns (names)
open Receiver (maskOf spend ofBytes)
open Post (privateRow stage)
open Ledger (reply)

def weave : Log → List Log → Log
  | [],_ => []
  | _,[] => []
  | a::as',b::bs => a :: (b ++ weave as' bs)

/-- Local input and state conditions. No premise about a returned frame, acknowledgement,
    statistical test or score. Only sender slots occur in this part. -/
def Fits (cfg : Cfg) : {b : Cache 1024 16} → {n : Nat} → Net 1024 16 1 lab b n →
    List (Post.Slot 16) → MS → Device → MS → RawTape n → Log → State → List Journal → Prop
  | _,_,.done,_,_,_,_,.nil,_,s,js => ∃ t, Interlude s t js
  | _,_,.step j a next,prev,store,d,extra,.cons x xs,front,s,js =>
    let st := restore d
    let u := if a.own then ofBytes 128 (unbytes (_root_.profile6.roundTag d.roundKey
      (bytes 16 ((maskOf store j).getD 0)) (bytes 1088 x))) else 0
    let frames := (Post.content (a.batch u)).body x
    let z := HashBridge.handle d j frames
    let e := observed z
    let ex := if a.own then (if held st j then extra else spend extra j)
      else (if held st j then (j,(maskOf st.masks j).getD 0)::extra else extra)
    a.own = true ∧ sendable cfg st.checks (names st.masks) (names (w := 16) extra)
      (ogate j prev) = true ∧
    ∃ v letters first rest t,
      raw v = x ∧ front = greet j v :: letters ∧ js = first ++ rest ∧
      Round s t first j v d frames ∧
      Fits cfg (next u e) (prev ++ [privateRow a u (reply e) x]) (if a.own then stage store j x true else store)
        z.2 ex xs letters t rest

theorem matched (cfg : Cfg) (P : Net 1024 16 1 lab buf r)
    (prev : List (Post.Slot 16)) (store : MS) (d : Device) (extra : MS) (xs : RawTape r)
    (front : Log) (s : State) (js : List Journal)
    (fit : Fits cfg P prev store d extra xs front s js) :
    ∃ t ys, play s js = some (t,ys) ∧ visibleLog false ys =
      weave front (observeReplies (runBytes cfg P prev store d extra xs).1) := by
  induction P generalizing prev store d extra front s js with
  | done =>
    cases xs
    obtain ⟨t,ht⟩ := fit
    obtain ⟨ys,h,e⟩ := quiet _ _ _ ht
    exact ⟨t,ys,h,by cases front <;> exact e⟩
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      rw [Fits] at fit
      obtain ⟨own,gate,v,letters,first,rest,t,rfl,rfl,rfl,one,more⟩ := fit
      obtain ⟨y,h,e⟩ := round_view _ _ _ _ _ _ _ one
      obtain ⟨t',ys,h',e'⟩ := ih _ _ _ _ _ _ xs _ _ _ more
      refine ⟨t',_,play_append _ _ _ _ _ _ _ h h',?_⟩
      rw [runBytes]
      have go : (if a.own then sendable cfg (restore d).checks
          (names (restore d).masks) (names (w := 16) extra) (ogate j prev)
          else probable cfg (restore d).checks (names (restore d).masks) (names (w := 16) extra) j) = true :=
        by rw [own]; exact gate
      rw [ite_eq_left go]
      have app (x y : List (Option Shown)) :
          visibleLog false (x ++ y) = visibleLog false x ++ visibleLog false y := List.filterMap_append
      rw [app,e,e']
      have cons (z : T × Entry 1024 16) (zs : Book 1024 16) :
          observeReplies (z::zs) = replies z.2 :: observeReplies zs := rfl
      simp only [packet,List.cons_append,cons,weave]

/-- The public reader never receives the round key, private chunks or pool. -/
structure Specimen (r l : Nat) where
  cfg : Cfg
  planner : Policy r l
  heads : Log → Post.SplitTape r × Post.SplitTape l → Log
  labels : Log → Labels
  rotate : Log → Bool

variable (w : Specimen r l)
def watch (x front : Log) (s : Session Log r) : Session Log r :=
  {s with out := fun v _ => x ++ weave front (observeReplies v.1)}

def policyOf : Policy r l :=
  {w.planner with select := fun x y => watch x (w.heads x y) (w.planner.select x y)}

def cleanPolicy (x : Log) : Transition.Policy Log :=
  ⟨0,id,fun _ => true,fun _ => [],fun _ => by decide,fun _ _ => true,
    fun t _ => x ++ [.ticket (octets (wireTicket t))]⟩

def nextChoice (x : Log) : Choice Log :=
  ⟨w.labels x,cleanPolicy x,none,w.rotate x⟩

def heirKey (b c d : Block) : Full :=
  unpack (KeyGrowth.outOf (g := 18176) (w := 6400) (bundle b c d))

def document (lab : Labels) (k : Receiver.Bytes) (b c d e : Block) :=
  Notice.ticket (octets (documents6 lab k b c d e).1)

theorem clean_send (x : Log) (lab : Labels) (k : Receiver.Bytes) (hk : k.length = 1040)
    (b c d e : Block) :
    sendBytes lab (cleanPolicy x) k b c d e =
      .inr (heirKey b c d,x ++ [document lab k b c d e]) := by
  rw [send_eq lab _ k hk]
  simp only [Transition.send,configure,check,Transition.ideal,cleanPolicy,id_eq,forgery,
    ne_eq,not_true_eq_false,false_and,decide_false,List.not_mem_nil,
    Bool.not_false,Bool.and_true,Bool.or_false,Bool.true_and,decide_true,
    Bool.false_eq_true,ite_false,ite_true]
  rfl

def offer : Journal := [some .handOver,some .offered,none]

def Reserved (s : State) (lab : Labels) (k : Receiver.Bytes) (b c d e : Block) : Prop :=
  ∃ dev, s.dev s.alice = some dev ∧ labelsFor dev = lab ∧ dev.dataKey = octets k ∧
    dev.label + 1 < 2^64 ∧ (Sql.whole dev).take 4 =
      [(8,bytes 1040 b),(9,bytes 1040 c),(10,bytes 1040 d),(11,bytes 1040 e)]

theorem ticket_play (s : State) (lab : Labels) (k : Receiver.Bytes) (hk : k.length = 1040)
    (b c d e : Block) (ready : Reserved s lab k b c d e) :
    ∃ t xs, play s [offer] = some (t,xs) ∧ visibleLog false xs = [document lab k b c d e] := by
  obtain ⟨dev,at_,rfl,key,fit,blocks⟩ := ready
  have eq := (documents_eq dev k hk key fit b c d e).1
  unfold State.alice at at_
  simp [offer,play,replay,event,perform,at_,blocks,State.withDev,State.alice,Spec.closing,
    visibleLog,crypto_eq,eq,document]
  exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

structure Data (r : Nat) where
  session : Session Log r
  xs : RawTape r
  heads : Log
  slots : List (Post.Slot 16)
  pay : Post.Pay 1024 16
  blocks : List Block

def prepare (x : Log) (k : Full) (c : Coins r l) : Option (Data r) :=
  let z := decodeInput (policyOf w) x k.2 c
  let s := (policyOf w).select x z.1
  let v := byteView w.cfg s k z.2.1
  if broken (shield s.plan) v || hit z.2.2.1 (guesses s v k.2.1) then none
  else
    let u := Stream.visible s.plan v.1 v.2.2
    let y := s.out u k.2.1
    let slots := logOf (shield s.plan) u.1
    let marks := (decideMode (nextChoice w y) slots u.2.1).2
    some ⟨s,z.2.1,w.heads x z.1,slots,u.2.1,collect s.plan v.1 marks⟩

def seen (cfg : Cfg) (k : Full) (z : Data r) :=
  weave z.heads (observeReplies (byteView cfg z.session k z.xs).1)

def finishData (x : Log) (k : Full) (z : Data r) :=
  let y := x ++ seen w.cfg k z
  (y,enactByte (nextChoice w y) z.slots z.pay k.1 z.blocks)

theorem prepare_eq (x : Log) (k : Full) (c : Coins r l) :
    emit w.cfg (policyOf w) (nextChoice w) x k c =
      (prepare w x k c).map (finishData w x k) := by
  simp only [emit,realRound,prepare]
  generalize (broken _ _ || hit _ _) = b
  cases b
  · simp only [Bool.false_eq_true,ite_false,Option.map_some,finishData,seen,policyOf,watch,visible_replies]
  · rfl

def SegmentFit (k : Full) (z : Data r) (s : State) (js : List Journal) :=
  Fits w.cfg (shield z.session.plan) [] k.2.2 (startDevice k) [] z.xs z.heads s js

theorem fitted (k : Full) (z : Data r) (s : State) (js : List Journal)
    (h : SegmentFit w k z s js) :
    ∃ t ys, play s js = some (t,ys) ∧ visibleLog false ys = seen w.cfg k z :=
  matched w.cfg _ _ _ _ _ _ _ _ _ h

def carry (x : Log) (z : Data r) :=
  w.rotate x && Transition.ready 11 z.slots z.pay

/-- A structural condition on the actual input journal, not on its public transcript.
    At a transition the four blocks are checked at the store, before either document is read. -/
def Sync : {n : Nat} → Full → Log → Tape (Coins r l) n → State → List Journal → Prop
  | _,_,_,.nil,s,js => ∃ t, Interlude s t js
  | _,k,x,.cons c cs,s,js =>
    match prepare w x k c with
    | none => True
    | some z =>
      let y := x ++ seen w.cfg k z
      ∃ first rest t ys, js = first ++ rest ∧ SegmentFit w k z s first ∧
        play s first = some (t,ys) ∧
        if carry w y z then
          ∃ b c' d e u out later,
            z.blocks = [b,c',d,e] ∧ Reserved t (w.labels y) k.1 b c' d e ∧
            rest = [offer] ++ later ∧ play t [offer] = some (u,out) ∧
            Sync (heirKey b c' d) (y ++ [document (w.labels y) k.1 b c' d e]) cs u later
        else ∃ u, Interlude t u rest

theorem write_stop (x : Log) (k : Full) (z : Data r)
    (h : carry w (x ++ seen w.cfg k z) z = false) :
    finishData w x k z = (x ++ seen w.cfg k z,.inl false) := by
  unfold carry at h
  simp only [finishData,enactByte,nextChoice,h,Bool.false_eq_true,ite_false]

theorem write_next (x : Log) (k : Full) (z : Data r) (b c d e : Block)
    (hk : k.1.length = 1040) (bs : z.blocks = [b,c,d,e])
    (h : carry w (x ++ seen w.cfg k z) z = true) :
    let y := x ++ seen w.cfg k z
    finishData w x k z = (y,.inr
      (heirKey b c d,y ++ [document (w.labels y) k.1 b c d e])) := by
  unfold carry at h
  simp only [finishData,enactByte,nextChoice,h,ite_true,bs,clean_send _ _ _ hk]

theorem app_play {s t : State} {first rest : List Journal} {xs ys : List (Option Shown)}
    {u : State} (h : play s first = some (t,xs)) (e : play s (first ++ rest) = some (u,ys)) :
    ∃ zs, play t rest = some (u,zs) ∧ ys = xs ++ zs := by
  induction first generalizing s xs ys with
  | nil =>
    simp [play] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨ys,e,rfl⟩
  | cons j js ih =>
    cases k : replay (s,[]) j with
    | none => simp [play,k] at h
    | some m =>
      obtain ⟨q,v⟩ := m
      cases g : play q js with
      | none => simp [play,k,g] at h
      | some a =>
        obtain ⟨t',ws⟩ := a
        simp [play,k,g] at h
        rcases h with ⟨rfl,rfl⟩
        cases z : play q (js ++ rest) with
        | none => simp [play,k,z] at e
        | some b =>
          obtain ⟨u',ms⟩ := b
          simp [play,k,z] at e
          rcases e with ⟨rfl,rfl⟩
          obtain ⟨zs,p,rfl⟩ := ih g z
          exact ⟨zs,p,rfl⟩

theorem vis_append (xs ys : List (Option Shown)) :
    visibleLog false (xs ++ ys) = visibleLog false xs ++ visibleLog false ys :=
  List.filterMap_append

theorem sync_path (k : Full) (hk : Good k) (x : Log) (cs : Tape (Coins r l) n)
    (s : State) (js : List Journal) (sync : Sync w k x cs s js)
    (u : State) (xs : List (Option Shown)) (p : play s js = some (u,xs)) :
    let y := shadow w.cfg (policyOf w) (nextChoice w) k x cs
    y = none ∨ y = some (x ++ visibleLog false xs) := by
  induction cs generalizing s js k x xs with
  | nil =>
    obtain ⟨t,h⟩ := sync
    obtain ⟨ys,h',eq⟩ := quiet _ _ _ h
    rw [p] at h'
    cases h'
    right
    simp [shadow,eq]
  | cons coin cs ih =>
    rw [Sync] at sync
    simp only [shadow,prepare_eq]
    cases hz : prepare w x k coin with
    | none => left; rfl
    | some z =>
      rw [hz] at sync
      obtain ⟨first,rest,t,ys,rfl,fitted',mid,next⟩ := sync
      obtain ⟨t',ys',hm,shown⟩ := fitted w k z s first fitted'
      rw [mid] at hm
      cases hm
      obtain ⟨zs,last,rfl⟩ := app_play mid p
      rw [vis_append,shown,← List.append_assoc]
      cases hc : carry w (x ++ seen w.cfg k z) z with
      | false =>
        rw [ite_eq_right (by rw [hc]; decide)] at next
        obtain ⟨t,h⟩ := next
        obtain ⟨ls,h',eq⟩ := quiet _ _ _ h
        rw [last] at h'
        cases h'
        simp only [Option.map_some,write_stop w x k z hc,eq,List.append_nil]
        right; trivial
      | true =>
        rw [ite_eq_left hc] at next
        obtain ⟨b,c,d,e,v,out,later,bs,res,rfl,roll,tail⟩ := next
        obtain ⟨v',out',h,eq⟩ := ticket_play _ _ _ hk.1 b c d e res
        rw [roll] at h
        cases h
        obtain ⟨ls,p',rfl⟩ := app_play roll last
        rw [vis_append,eq,← List.append_assoc]
        simp only [Option.map_some,write_next w x k z b c d e hk.1 bs hc]
        exact ih _ (unpack_good _) _ _ _ tail _ p'

def installed (b : Boot) (d : Dispatcher) (order : List Slot) : System r l :=
  ⟨b,d,order,w.cfg,policyOf w,nextChoice w⟩

noncomputable def journals (b : Boot) (d : Dispatcher) (ws : List (List Bytes)) :=
  (Execution.record b.process b.state (adaptive (driver d) b.process b.state [] ws)).2

def Runs (b : Boot) (d : Dispatcher) (order : List Slot)
    (k : Full) (cs : Tape (Coins r l) n) :=
  let init := withSeed b (Host.Transfer.pack k)
  Sync w k [] cs init.state (journals init d (supply order cs))

theorem linked (b : Boot) (d : Dispatcher) (left : d.right = false) (order : List Slot)
    (k : Full) (hk : Good k) (cs : Tape (Coins r l) n) (runs : Runs w b d order k cs) :
    miss (sampleLog (installed w b d order) k cs)
      (prediction (installed w b d order) k cs) = 0 := by
  let init := withSeed b (Host.Transfer.pack k)
  let ws := supply order cs
  obtain ⟨t,h,_⟩ := full_trace init (driver d) ws
  change play init.state (journals init d ws) = _ at h
  have z := sync_path w k hk [] cs init.state _ runs t _ h
  change miss (visibleLog d.right (actual init (driver d) ws).2)
    (shadow w.cfg (policyOf w) (nextChoice w) k [] cs) = 0
  rcases z with h0 | h0
  · rw [h0]; rfl
  · rw [h0,left]; simp [miss]

theorem zero_unmatched (b : Boot) (d : Dispatcher) (left : d.right = false) (order : List Slot)
    (ok : ∀ k ∈ fullKeys, ∀ cs ∈ tapes r l n, Runs w b d order k cs) :
    unmatched (installed w b d order) n = 0 := by
  unfold unmatched count
  refine Eq.trans (b := mass fullKeys (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
  apply mass_congr_mem
  intro k hk
  refine Eq.trans (b := mass (tapes r l n) (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
  apply mass_congr_mem
  intro cs hc
  exact linked w b d left order k (support_full _ hk) cs (ok k hk cs hc)


/-- A successful registry update does not touch the outbox or depend on it.
    Move this fragment across delivery in the proof only. -/
def sites (qs : List Commit.Request) : Journal := qs.map (fun q => some (.site q))

def postSite (s : State) : List Commit.Request → Option State
  | [] => some s
  | q::qs => (perform s (.site q)).bind (fun t => postSite t qs)

theorem site_run (s : State) (out : List Shown) (qs : List Commit.Request) :
    replay (s,out) (sites qs) = (postSite s qs).map (fun t => (t,out)) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [postSite,sites,List.map_cons,replay,List.foldlM_cons,event]
    cases h : perform s (.site q) with
    | none => rfl
    | some t => exact ih t

theorem site_box (s t : State) (qs : List Commit.Request) (h : postSite s qs = some t)
    (b : Option Shown) : t.box = s.box ∧
    postSite {s with box := b} qs = some {t with box := b} := by
  induction qs generalizing s with
  | nil =>
    simp [postSite] at h
    subst t; exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    rw [postSite] at h ⊢
    cases z : s.site with
    | none => simp [perform,z] at h
    | some row =>
      cases x : siteApply row q with
      | none => simp [perform,z,x] at h
      | some y =>
        simp [perform,z,x] at h ⊢
        exact ih _ h

/-- A normalized list can have extra empty commands. Its observable events
    occur in exactly the original order. -/
inductive Normalize : List Journal → List Journal → Prop where
  | done : Normalize [] []
  | keep {a b} (j : Journal) : Normalize a b → Normalize (j::a) (j::b)
  | publish {a b} (j : Journal) (qs : List Commit.Request) :
      Normalize a b →
      Normalize ((j ++ sites qs ++ [none])::a) ((j ++ [none])::sites qs::b)

theorem commute (s : State) (j : Journal) (qs : List Commit.Request)
    (t : State) (xs : List Shown)
    (h : replay (s,[]) (j ++ sites qs ++ [none]) = some (t,xs)) :
    ∃ v, replay (s,[]) (j ++ [none]) = some (v,xs) ∧ replay (v,[]) (sites qs) = some (t,[]) := by
  unfold replay at h ⊢
  rw [List.foldlM_append,List.foldlM_append] at h
  rw [List.foldlM_append]
  cases a : j.foldlM event (s,[]) with
  | none => rw [a] at h; cases h
  | some z =>
    obtain ⟨u,ys⟩ := z
    have run := site_run u ys qs
    unfold replay at run
    rw [a] at h
    simp only [Option.bind_eq_bind,Option.bind,run] at h
    cases k : postSite u qs with
    | none => rw [k] at h; cases h
    | some w =>
      obtain ⟨eq,hb⟩ := site_box u w qs k none
      simp [k,event,eq] at h
      cases hu : u.box with
      | none => simp [hu] at h
      | some o =>
        simp [hu] at h
        rcases h with ⟨rfl,rfl⟩
        refine ⟨{u with box := none},by simp [event,hu],?_⟩
        exact (site_run _ _ _).trans (by rw [hb]; rfl)

theorem normalized {a b : List Journal} (rel : Normalize a b)
    (s t : State) (xs : List (Option Shown)) (h : play s a = some (t,xs)) :
    ∃ ys, play s b = some (t,ys) ∧ visibleLog false ys = visibleLog false xs := by
  induction rel generalizing s xs with
  | done => exact ⟨_,h,rfl⟩
  | @keep a b j _ ih =>
    cases p : replay (s,[]) j with
    | none => simp [play,p] at h
    | some z =>
      obtain ⟨u,o⟩ := z
      cases q : play u a with
      | none => simp [play,p,q] at h
      | some w =>
        obtain ⟨t',ys⟩ := w
        simp [play,p,q] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨zs,k,e⟩ := ih _ _ q
        refine ⟨o.head? :: zs,by simp [play,p,k],?_⟩
        unfold visibleLog at *
        simp only [List.filterMap_cons,e]
  | @publish a b j qs _ ih =>

    cases p : replay (s,[]) (j ++ (sites qs ++ [none])) with
    | none => simp [play,p] at h
    | some z =>
      obtain ⟨u,o⟩ := z
      cases q : play u a with
      | none => simp [play,p,q] at h
      | some w =>
        obtain ⟨t',ys⟩ := w
        simp [play,p,q] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨zs,k,e⟩ := ih _ _ q
        obtain ⟨v,f,g⟩ := commute s j qs u o (by rw [List.append_assoc]; exact p)
        refine ⟨o.head? :: none :: zs,by simp [play,f,g,k],?_⟩
        unfold visibleLog at *
        simp only [List.filterMap_cons,show project false none = none from rfl,e]

/-- Local command witnesses may be chosen independently of the noncomputable
    selector in Execution. They must match the translated single command. -/
inductive Records : Process → State → List Call → List Journal → Prop where
  | done (m s) : Records m s [] []
  | step {m s c t js cs rest}
      (h : Execution.valid m s c (t,js))
      (more : Records (m.next _root_.profile6 c.1 c.2).1 t cs rest) :
      Records m s (c::cs) (js::rest)

theorem records_play {m s cs js} (h : Records m s cs js) :
    ∃ t, play s js = some (t,(trace _root_.profile6 m cs).2) := by
  induction h with
  | done => exact ⟨_,rfl⟩
  | @step m s c t js cs rest h more ih =>
    obtain ⟨u,e⟩ := ih
    have p := h.2.2 []
    refine ⟨u,?_⟩
    obtain ⟨a,b⟩ := c
    simp only [play,p,List.nil_append,Option.bind_eq_bind,Option.bind,e,trace]
    cases (m.next _root_.profile6 a b).2 <;> rfl

theorem records_exist (m : Process) (s : State) (h : Represents m s ∧ SafeSize s)
    (cs : List Call) : Records m s cs (Execution.record m s cs).2 := by
  induction cs generalizing m s with
  | nil => exact .done _ _
  | cons c cs ih =>
    have v := Execution.selected m h c
    exact .step v (ih _ _ ⟨v.2.1,sized_history h.2 v.1⟩)

def Certified (b : Boot) (d : Dispatcher) (order : List Slot)
    (k : Full) (cs : Tape (Coins r l) n) : Prop :=
  let init := withSeed b (Host.Transfer.pack k)
  let calls := (driver d).script _root_.profile6 (supply order cs) init.process []
  ∃ s js clean, Represents init.process s ∧ SafeSize s ∧
    Records init.process s calls js ∧ Normalize js clean ∧ Sync w k [] cs s clean

theorem certified_link (b : Boot) (d : Dispatcher) (left : d.right = false) (order : List Slot)
    (k : Full) (hk : Good k) (cs : Tape (Coins r l) n)
    (ok : Certified w b d order k cs) :
    miss (sampleLog (installed w b d order) k cs)
      (prediction (installed w b d order) k cs) = 0 := by
  let init := withSeed b (Host.Transfer.pack k)
  let ws := supply order cs
  obtain ⟨s,js,clean,_,_,real,norm,fit⟩ := ok
  obtain ⟨t,actualPlay⟩ := records_play real
  obtain ⟨ys,played,visibleEq⟩ := normalized norm _ _ _ actualPlay
  have h := sync_path w k hk [] cs s clean fit t ys played
  change miss (visibleLog d.right (actual init (driver d) ws).2)
    (shadow w.cfg (policyOf w) (nextChoice w) k [] cs) = 0
  change visibleLog false ys = visibleLog false (actual init (driver d) ws).2 at visibleEq
  rcases h with g | g
  · rw [g]; rfl
  · rw [g,left,visibleEq]; simp [miss]

theorem certified_zero (b : Boot) (d : Dispatcher) (left : d.right = false) (order : List Slot)
    (ok : ∀ k ∈ fullKeys, ∀ cs ∈ tapes r l n, Certified w b d order k cs) :
    unmatched (installed w b d order) n = 0 := by
  unfold unmatched count
  refine Eq.trans (b := mass fullKeys (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
  apply mass_congr_mem
  intro k hk
  refine Eq.trans (b := mass (tapes r l n) (fun _ => 0)) ?_ (by rw [mass_const,Nat.mul_zero])
  apply mass_congr_mem
  intro cs hc
  exact certified_link w b d left order k (support_full _ hk) cs (ok k hk cs hc)

def Roots (k : Full) := k.2.2.map Prod.fst = Octet.up

theorem root_support (k : Full) (mem : k ∈ fullKeys) : Roots k := by
  unfold fullKeys Counting.pairs at mem
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  unfold seeds Counting.pairs at hb
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  exact stock_names _ _ hd

theorem find_back {A : Type} (ys : List (Nat × A)) (nodup : (ys.map Prod.fst).Nodup)
    (i : Nat) : dictGet ys.reverse i = dictGet ys i := by
  unfold dictGet
  have miss (xs : List (Nat × A)) (absent : i ∉ xs.map Prod.fst) :
      xs.find? (·.1 = i) = none := by
    apply List.find?_eq_none.mpr
    intro y hy he
    exact absent (List.mem_map.mpr ⟨y,hy,by simpa using he⟩)
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at nodup
    rw [List.reverse_cons,List.find?_append]
    by_cases h : y.1 = i
    · have f : i ∉ ys.reverse.map Prod.fst := by
        rw [← h,List.map_reverse,List.mem_reverse]; exact nodup.1
      rw [miss _ f]; simp [h]
    · simp [h,ih nodup.2]

theorem packed_at (ps : MS) (i : Nat) (h : i < ps.length) :
    ((Host.Transfer.packedPool ps).drop (16*i)).take 16 = bytes 16 ps[i].2 := by
  induction ps generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    change ((bytes 16 x.2 ++ Host.Transfer.packedPool xs).drop (16*i)).take 16 = _
    cases i with
    | zero =>
      rw [Nat.mul_zero,List.drop_zero,take_first _ _ (bytes_len _ _)]
      rfl
    | succ i =>
      rw [show 16*(i+1) = 16+16*i by omega,← List.drop_drop,
        drop_first _ _ (bytes_len _ _)]
      exact ih i (by simpa using h)

theorem stored_rows (k : Full) (good : Good k) (roots : Roots k) :
    (List.range 8).map (fun i =>
        (8+i,slice (Host.Transfer.pack k) (2144+16*i) (2144+16*i+16))) =
      masks k.2.2 := by
  have sz : k.2.2.length = 8 := by
    have e := congrArg List.length roots
    rw [List.length_map] at e
    exact e
  have ns : k.2.2.map Prod.fst = (List.range 8).map (8+·) := roots
  have hk : (Host.Transfer.wire k.1 ++ Host.Transfer.wire k.2.1).length = 2144 := by
    simp [Host.Transfer.wire,good.1,good.2]
  apply List.ext_getElem
  · simp [masks,sz]
  · intro i hi hj
    have hh : i < k.2.2.length := by simpa [masks] using hj
    have name := congrArg (fun xs : List Nat => xs[i]?) ns
    simp only [List.getElem?_map,List.getElem?_eq_getElem hh,List.getElem?_range,
      show i < 8 from by omega,Option.map_some,Option.some.injEq] at name
    simp only [masks,List.getElem_map,List.getElem_range]
    simp only [slice,Host.Transfer.pack,← List.append_assoc,← List.drop_drop,
      drop_first _ _ hk,Nat.add_sub_cancel_left,packed_at k.2.2 i hh,name]

theorem boot_core (k : Full) (good : Good k) (roots : Roots k)
    (a b c d e f : Nat) (role : Role) (o : Option Opening) :
    let dev := freshDevice (Host.Transfer.pack k) a b c d e f role o
    SameCore dev (startDevice k) ∧ dev.dataKey = octets k.1 ∧
      dev.masks = (masks k.2.2).reverse := by
  have hm : (freshDevice (Host.Transfer.pack k) a b c d e f role o).masks =
      (masks k.2.2).reverse := by
    simp only [freshDevice,List.map_reverse,stored_rows k good roots]
  have nd : ((masks k.2.2).map Prod.fst).Nodup := by
    have z : (masks k.2.2).map Prod.fst = k.2.2.map Prod.fst := by
      simp [masks,Function.comp_def]
    rw [z,show k.2.2.map Prod.fst = Octet.up from roots]; decide
  refine ⟨⟨rfl,?_,?_⟩,?_,hm⟩
  · intro i; rw [hm]; exact find_back _ nd i
  · change slice (Host.Transfer.pack k) 1040 2144 = octets k.2.1
    rw [slice,Host.Transfer.pack,drop_first _ _ (by simp [Host.Transfer.wire,good.1]),
      take_first _ _ (by simp [Host.Transfer.wire,good.2])]
    rfl
  · change slice (Host.Transfer.pack k) 0 1040 = octets k.1
    rw [slice,List.drop_zero,Host.Transfer.pack,
      take_first _ _ (by simp [Host.Transfer.wire,good.1])]
    rfl

theorem root_decode (ns : List Nat) (v : BitVec (128*ns.length)) :
    (Lifetime.roots ns v).map Prod.fst = ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    rw [Lifetime.roots,List.map_cons,ih]

theorem heir_roots (x y z : Block) : Roots (heirKey x y z) := root_decode Octet.up _

theorem packed_bytes (k : Full) :
    Host.Transfer.pack k = octets (Transition.provisioned k) := by
  simp only [Host.Transfer.pack,Host.Transfer.packedPool,Host.Transfer.wire,octets,
    Transition.provisioned,List.map_append,List.append_assoc,List.map_flatMap]

theorem renewed (d : Device) (x y z : Block) (role : Role) :
    let k := heirKey x y z
    let u := Spec.heir mathematical d (bytes 1040 x) (bytes 1040 y) (bytes 1040 z) role
    SameCore u (startDevice k) ∧ u.dataKey = octets k.1 ∧ u.masks = (masks k.2.2).reverse := by
  have seed : mathematical.secret (Spec.pads (bytes 1040 x) (bytes 1040 y) (bytes 1040 z)) =
      Host.Transfer.pack (heirKey x y z) := by
    rw [crypto_eq,packed_bytes,bundle_layout]
    exact (secret_layout (bundle x y z)).1
  dsimp only [Spec.heir]
  rw [seed]
  exact boot_core _ (unpack_good _) (heir_roots x y z) _ _ _ _ _ _ _ _


def Lookup (a b : Table) := ∀ i, Sql.value a i = Sql.value b i

theorem erase_value (t : Table) (i j : Nat) :
    Sql.value (Sql.without t i) j = if j = i then none else Sql.value t j := by
  unfold Sql.value Sql.without dictGet dictPop
  induction t with
  | nil => simp
  | cons x xs ih =>
    by_cases xi : x.1 = i
    · by_cases ji : j = i
      · subst j; simp [xi]
      · simp [xi,ji,Ne.symm ji,-List.find?_filter] at ih ⊢
        exact ih
    · by_cases xj : x.1 = j
      · subst j; simp [xi]
      · simp [xi,xj,-List.find?_filter] at ih ⊢
        exact ih

theorem Lookup.erase {a b : Table} (h : Lookup a b) (i : Nat) :
    Lookup (Sql.without a i) (Sql.without b i) := by
  intro j
  rw [erase_value,erase_value,h j]

theorem Lookup.add {a b : Table} (h : Lookup a b) (x : Nat × Bytes) :
    Lookup (x :: a) (x :: b) := by
  intro j
  by_cases xj : x.1 = j
  · simp [Sql.value,dictGet,xj]
  · have same := h j
    simp only [Sql.value,dictGet] at *
    simp [xj,same]

theorem SameCore.after {d e : Device} (h : SameCore d e)
    (i : Nat) (body tag : Bytes) :
    SameCore (Spec.receive _root_.profile6 d i body tag).2
      (Spec.receive _root_.profile6 e i body tag).2 := by
  obtain ⟨f,m,k⟩ := h
  have l : Lookup d.masks e.masks := m
  simp only [Spec.receive,f,m i,k]
  split
  · exact ⟨rfl,m,rfl⟩
  split
  · exact ⟨rfl,m,rfl⟩
  split
  · exact ⟨rfl,((l.erase i).add _).add _,rfl⟩
  · exact ⟨rfl,l.erase i,rfl⟩

theorem after_check (d e : Device) (h : SameCore d e) (g : Shape d)
    (cap : d.checks < d.checkCap) (i : Nat) (hi : i < 2^31) (t : Tape B 2) :
    let f := framesOf i t
    let real := gameCheck d i f.1 f.2
    let model := HashBridge.handle e i t
    SameCore real.2 model.2 ∧ observed real = observed model := by
  have a : Spec.join (framesOf i t).1 (framesOf i t).2 = HashBridge.join i t := by
    cases t with
    | cons x xs => cases xs with
      | cons y ys => cases ys; rfl
  rw [join_eq i hi] at a
  have eq := check_eq d g _ _ _ _ i a hi cap
  have obs := equivalent d e h i hi t
  simp only [HashBridge.handle,join_eq i hi] at obs
  simp only [eq,crypto_eq,HashBridge.handle,join_eq i hi]
  exact ⟨h.after _ _ _,obs⟩


private theorem dropError {u v err x y : Nat}
    (p : u ≤ v + err + x * y ∧ v ≤ u + x * y + err + err) (z : y = 0) :
    u ≤ v + err ∧ v ≤ u + err + err := by
  simpa only [z,Nat.mul_zero,Nat.add_zero] using p

theorem certified_privacy (b : Boot) (d : Dispatcher) (left : d.right = false)
    (order : List Slot) (strict : w.cfg.strict = true) (inc : Increasing (policyOf w))
    (ok : ∀ k ∈ fullKeys, ∀ cs ∈ tapes r l n, Certified w b d order k cs)
    (test : Log → Bool) :
    D * hostScore (installed w b d order) n test ≤ D * (byteMachine w.cfg (policyOf w) (nextChoice w) test).score n true [] +
      (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge w.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) ∧
    D * (byteMachine w.cfg (policyOf w) (nextChoice w) test).score n true [] ≤ D * hostScore (installed w b d order) n test +
      (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge w.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) + (n *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge w.cfg r l +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms r l) n).length)) := by
  have h := joint (installed w b d order) strict inc n test
  exact dropError h (certified_zero w b d left order ok)
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
