import Interleave

set_option autoImplicit false

/-!
# Loss, duplication and reordering of data packets

In `Interleave.lean` the data slots of the two parties run in lockstep: in each slot the receiver
gets exactly one packet and consumes the next piece. Here that rule is dropped. A data packet
carries the number of a key piece, and the adversary controls delivery entirely: a packet may fail
to arrive, may arrive several times, earlier or later than others, under a foreign number, and even
before the sender has sent anything.

Rules of the game:
* A key piece is the output of a round of the growth session; its number is the number of the
  round among those accepted by Bob. Which party is the sender under a piece is determined by the
  number: the function `dir`, common to both parties and fixed in advance.
* Step `send`: the adversary orders the sender of piece `n` to seal a message with this piece, and
  sees the packet. The sender seals at most one message with each piece. The order in which the
  pieces are used is chosen by the adversary.
* Step `deliver`: the adversary brings the receiver of piece `n` any packet under number `n` and
  sees the answer. For each of its pieces the receiver checks one packet: after the check the piece
  is burned, whatever the answer, and everything that arrives under this number later is rejected.
* Forgery: the receiver accepted a packet under a piece with which the sender sealed nothing
  (including the case that the sender has not yet had time to seal), or sealed a different text.
* Bob's extra piece: a round that he accepted without Alice. If Bob is the receiver under it, an
  accepted packet is a forgery. If he is the sender, Alice cannot accept his packet.
* The rounds of the session go as in `Interleave.lean`, interleaved with steps `send` and
  `deliver`.

The game is written as an experiment over the session (`compile`), so `exp_upper` and `exp_lower`
from `RevealConfirm.lean` apply to it.

* `Plan`, `State`, `Cell`, `compile`: the adversary's strategy, the state, and the game itself.
* `cellsSum`, `cellsSum_step`, `cellsSum_step_le`: sums over the values of the pieces, and a step
  on one piece inside the sum.
* `auth_inv`, `sec_inv`: authenticity and secrecy on an ideal key.
* `loss_forgery_bound`, `loss_secrecy`: the same on the grown key, given a ready shared secret:
  `r · bound / dkeys.length + 4r · ε` and `8r · ε`, where `ε = 1 / 2^(d+v+w) + 1 / 2^w`.
* `loss_total_bound`, `loss_total_secrecy`: the total bounds together with the false
  acknowledgment.
* `boot_loss_total_bound`, `boot_loss_total_secrecy`, `matrix_loss`: the whole run when the broker
  takes part only at the start.
* `honest_loss_run`, `honest_loss_zero`, `boot_honest_loss_zero`: with no interference in the
  rounds or in the content and numbers of the data packets, under any losses, duplications and
  reorderings there are no bad outcomes, and every packet that arrives for the first time is
  accepted.
* `checkCell_burned`, `two_checks_double`, `demoLoss_counts`, `demoForge_counts`: boundaries and
  examples.

What is assumed and where it is stated:
* Session: everything that `RevealConfirm.lean` assumes, that is, the model of
  `Confirmation.lean`.
* Data: the hash key of the data tag is a separate part of the shared secret, one for both
  directions; the messages of both parties are assigned by the adversary.
* The number in a packet is not protected in any way: the adversary chooses it. The direction of a
  piece is fixed by the definition of the model: under a piece for which a party is the sender, it
  accepts no packets.
* The steps `send` and `deliver` stand between rounds: by their start the previous round has ended
  for both parties.
* If a step cannot be executed, because there is no piece or it is already used or burned,
  nothing changes; at a step `send` the adversary sees the zero packet, at a step `deliver` a
  rejection.
* If Alice continued after a round rejected by Bob, the session is over in the model: her output of
  that round does not become a piece, and her later rounds are not in the game. The game does not
  describe the protocol in such variants. The total bounds count such variants as bad in full.

The bounds are the same as in `Interleave.lean`: the adversary has one forgery attempt per piece,
and the receivers have at most `r` pieces. The order of `Interleave.lean` is in essence a special
case: a slot there is a `send` immediately followed by a `deliver` under the oldest unused piece.
Pieces are numbered from zero here, whereas in `Interleave.lean` the function `dir` receives the
round number counted from one, so the correspondence holds up to a shift of `dir` by one. A step
that cannot be executed enters the log here, whereas an empty slot there does not.

What is not here: rounds after Bob's rejection; data steps in the middle of a round; availability:
the adversary can burn any piece of a receiver with a single packet, and the genuine packet under
that piece will no longer be accepted.
-/

namespace Confirm
namespace Loss

open WC (Tape tapes words mass tag)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu untouched)
open KeyGrowth (outOf padOf joinKey roundSize slack)
open KeyUse (toList Packet sealPacket verify)

/-! ## The game -/

section Game

variable {d v w c m : Nat}

/-- A key piece of one round from the point of view of the data. `snd` is the piece held by the
sender as long as it has sealed nothing with it. `rcv` is the piece held by the receiver as long as
it has checked nothing with it. `msg` is the message that the sender sealed with this piece. Which
party is the sender is determined by the round number. -/
structure Cell (d v : Nat) where
  snd : Option (BitVec (d + v))
  rcv : Option (BitVec (d + v))
  msg : Option (BitVec d)

/-- What the adversary sees in the data: the packet that the sender released under piece `n`, or the
receiver's answer to a packet delivered under number `n`. -/
inductive Obs (d v : Nat) where
  | sent (n : Nat) (p : Packet d v)
  | checked (n : Nat) (p : Packet d v) (ok : Bool)

/-- An event seen by the adversary: an observation of a round or an observation in the data. -/
abbrev Event (d v w c m : Nat) : Type := CView ((d + v) + w) c m w ⊕ Obs d v

/-- The state of the game. `cells` are the pieces of all rounds accepted by Bob, in the order of the
rounds. `bad` records whether a forgery occurred. `log` is everything the adversary has seen, from
newest to oldest. -/
structure State (d v w c m : Nat) where
  cells : List (Cell d v)
  bad : Bool
  log : List (Event d v w c m)

/-- The adversary's strategy when data packets are lost, repeated and arrive in any order. In a node
`send` it orders the sender of piece `n` to seal a message with this piece and sees the packet. In a
node `deliver` it brings the receiver of piece `n` any packet under this number and sees the answer.
Anything may stand between `send` and `deliver` for one piece; `deliver` may also stand before
`send`, or without it. A node `round` is a round of the session, as in `Interleave.lean`. -/
inductive Plan (d v w c m : Nat) : Nat → Type where
  | done : Plan d v w c m 0
  | send {r : Nat} (n : Nat) (message : BitVec d) (next : Packet d v → Plan d v w c m r) :
      Plan d v w c m r
  | deliver {r : Nat} (n : Nat) (packet : Packet d v) (next : Bool → Plan d v w c m r) :
      Plan d v w c m r
  | round {r : Nat} (attack : CAttack ((d + v) + w) c m w)
      (post : CView ((d + v) + w) c m w → Plan d v w c m 0)
      (next : CView ((d + v) + w) c m w → Plan d v w c m r) : Plan d v w c m (r+1)

/-- In each round the adversary reads at most `m` of the `m + 1` channels. -/
def Plan.Incomplete : {r : Nat} → Plan d v w c m r → Prop
  | _, .done => True
  | _, .send _ _ next => ∀ p, (next p).Incomplete
  | _, .deliver _ _ next => ∀ ok, (next ok).Incomplete
  | _, .round attack post next =>
    Multipath.tapped attack.taps ≤ m ∧ (∀ cv, (post cv).Incomplete) ∧ ∀ cv, (next cv).Incomplete

/-- The same strategy with all messages replaced by zeros. Two strategies with equal `blank` differ
only in their messages. -/
def Plan.blank : {r : Nat} → Plan d v w c m r → Plan d v w c m r
  | _, .done => .done
  | _, .send n _ next => .send n 0 (fun p => (next p).blank)
  | _, .deliver n p next => .deliver n p (fun ok => (next ok).blank)
  | _, .round attack post next =>
    .round attack (fun cv => (post cv).blank) (fun cv => (next cv).blank)

/-- The sender seals a message with its piece if it has the piece and it is not yet used. Returns
the packet and the new state of the piece. If there is nothing to seal with, there is no packet: the
zero packet appears instead, and the state does not change. -/
def sendCell (h : BitVec d → BitVec v) (x : BitVec d) (cell : Cell d v) :
    Packet d v × Cell d v :=
  match cell.snd with
  | some s => (sealPacket h s x, ⟨none, cell.rcv, some x⟩)
  | none => ((0, 0), cell)

/-- The receiver checks a packet with its piece if it has the piece and nothing has been checked
with it yet. After the check the piece is burned, whatever the answer. Returns the answer, the
forgery flag and the new state of the piece. A forgery is a packet that is accepted although the
sender sent nothing under this piece, or sent a different text. If there is nothing to check with,
the answer is a rejection. -/
def checkCell (h : BitVec d → BitVec v) (p : Packet d v) (cell : Cell d v) :
    (Bool × Bool) × Cell d v :=
  match cell.rcv with
  | some k =>
    ((verify h k p,
      verify h k p && (match cell.msg with
        | none => true
        | some x => decide (p.1 ^^^ outOf k ≠ x))),
      ⟨cell.snd, none, cell.msg⟩)
  | none => ((false, false), cell)

/-- Apply a step to the list element with number `n`. If there is no such element, the list does not
change and the result of the step is `dflt`. -/
def modifyAt {α β : Type} (f : α → β × α) (dflt : β) : Nat → List α → β × List α
  | _, [] => (dflt, [])
  | 0, a :: as => ((f a).1, (f a).2 :: as)
  | n+1, a :: as => ((modifyAt f dflt n as).1, a :: (modifyAt f dflt n as).2)

/-- The start of the game: no pieces, no forgeries, the adversary has seen nothing. -/
def State.start : State d v w c m := ⟨[], false, []⟩

/-- The adversary saw an observation of a round. -/
def State.see (s : State d v w c m) (cv : CView ((d + v) + w) c m w) : State d v w c m :=
  { s with log := .inl cv :: s.log }

/-- A round is accepted by Bob: a piece with the next number appears. Bob received `ob`; Alice
received `oa`, if she continued. If `dir` of the piece number is true, the sender under this piece
is Alice, otherwise Bob. -/
def State.push (dir : Nat → Bool) (s : State d v w c m) (oa : Option (BitVec (d + v)))
    (ob : BitVec (d + v)) : State d v w c m :=
  { s with cells := s.cells ++
      [if dir s.cells.length then ⟨oa, some ob, none⟩ else ⟨some ob, oa, none⟩] }

/-- The sender of piece `n` seals a message. The adversary sees the packet. -/
def stepSend (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d) (s : State d v w c m) :
    Packet d v × State d v w c m :=
  ((modifyAt (sendCell h x) (0, 0) n s.cells).1,
    ⟨(modifyAt (sendCell h x) (0, 0) n s.cells).2, s.bad,
      .inr (.sent n (modifyAt (sendCell h x) (0, 0) n s.cells).1) :: s.log⟩)

/-- A packet under number `n` arrives at the receiver of piece `n`. The adversary sees the
answer. -/
def stepCheck (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m) :
    Bool × State d v w c m :=
  ((modifyAt (checkCell h p) (false, false) n s.cells).1.1,
    ⟨(modifyAt (checkCell h p) (false, false) n s.cells).2,
      s.bad || (modifyAt (checkCell h p) (false, false) n s.cells).1.2,
      .inr (.checked n p (modifyAt (checkCell h p) (false, false) n s.cells).1.1) :: s.log⟩)

/-- The game as an experiment over a session with confirmation. The rounds go as in
`Confirmation.lean`; the outputs of an accepted round form a piece with the next number. The nodes
`send` and `deliver` are executed immediately. The verdict `V` is passed on the state at the end of
the game. If Bob rejected a round, the game is played out by the strategy `post`: there are no more
rounds. The game goes this way also when Alice continued after such a rejection: her output of the
rejected round does not become a piece, and her later rounds are not in the game. The game does not
describe the protocol in such variants; the total bounds count them as bad in full. -/
def compile (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : State d v w c m → Bool) :
    {r : Nat} → State d v w c m → Plan d v w c m r → CExp (d + v) w c m r
  | _, s, .done => .leaf (V s)
  | _, s, .send n x next => compile h dir V (stepSend h n x s).2 (next (stepSend h n x s).1)
  | _, s, .deliver n p next =>
    compile h dir V (stepCheck h n p s).2 (next (stepCheck h n p s).1)
  | _, s, .round A post next =>
    .round A (fun cv => verdictOf (compile h dir V (s.see cv) (post cv)))
      (fun cv oa ob => compile h dir V ((s.see cv).push dir oa ob) (next cv))

/-- In the game the adversary reads not all channels in each round, if this holds for the
strategy. -/
theorem compile_incomplete (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : State d v w c m → Bool) : ∀ {r : Nat} (plan : Plan d v w c m r)
      (s : State d v w c m), plan.Incomplete → (compile h dir V s plan).Incomplete
  | _, .done, _, _ => trivial
  | _, .send _ _ next, _, inc => compile_incomplete h dir V (next _) _ (inc _)
  | _, .deliver _ _ next, _, inc => compile_incomplete h dir V (next _) _ (inc _)
  | _, .round _ _ next, _, inc =>
    ⟨inc.1, fun cv _ _ => compile_incomplete h dir V (next cv) _ (inc.2.2 cv)⟩

/-- The verdict "there was a forgery". -/
def badV (s : State d v w c m) : Bool := s.bad

/-- A verdict on the log of observations: a test that is given everything the adversary saw. -/
def logV (T : List (Event d v w c m) → Bool) (s : State d v w c m) : Bool := T s.log

/-- The log contains a round with a false acknowledgment: Bob rejected and Alice continued. -/
def ackInLog (log : List (Event d v w c m)) : Bool :=
  log.any (fun e =>
    match e with
    | .inl cv => falseAckView cv
    | .inr _ => false)

/-- A test on the log that does not fire if the log contains a false acknowledgment. -/
def quietT (T : List (Event d v w c m) → Bool) (log : List (Event d v w c m)) : Bool :=
  !ackInLog log && T log

end Game

/-! ## A step by index in a list -/

section ModifyAt

variable {α β : Type}

theorem modifyAt_length (f : α → β × α) (dflt : β) :
    ∀ (n : Nat) (l : List α), (modifyAt f dflt n l).2.length = l.length
  | n, [] => by cases n <;> rfl
  | 0, _ :: _ => rfl
  | n+1, _ :: as => congrArg (· + 1) (modifyAt_length f dflt n as)

/-- A step at an index equal to the length of the head of a list lands on the element following the
head. -/
theorem modifyAt_append (f : α → β × α) (dflt : β) (a : α) (post : List α) :
    ∀ (pre : List α), modifyAt f dflt pre.length (pre ++ a :: post) =
      ((f a).1, pre ++ (f a).2 :: post)
  | [] => rfl
  | b :: pre => by
    show ((modifyAt f dflt pre.length (pre ++ a :: post)).1,
      b :: (modifyAt f dflt pre.length (pre ++ a :: post)).2) = _
    rw [modifyAt_append f dflt a post pre]
    rfl

/-- A step at an index beyond the end of the list changes nothing. -/
theorem modifyAt_ge (f : α → β × α) (dflt : β) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → modifyAt f dflt n l = (dflt, l)
  | n, [], _ => by cases n <;> rfl
  | 0, _ :: _, h => absurd h (by simp)
  | n+1, a :: as, h => by
    show ((modifyAt f dflt n as).1, a :: (modifyAt f dflt n as).2) = _
    rw [modifyAt_ge f dflt n as (Nat.le_of_succ_le_succ h)]

/-- Splitting a list by index. -/
theorem split_at : ∀ (l : List α) (n : Nat), n < l.length →
    ∃ pre a post, l = pre ++ a :: post ∧ pre.length = n
  | [], _, h => absurd h (by simp)
  | a :: as, 0, _ => ⟨[], a, as, rfl, rfl⟩
  | a :: as, n+1, h => by
    obtain ⟨pre, b, post, e, len⟩ := split_at as n (Nat.lt_of_succ_lt_succ h)
    exact ⟨a :: pre, b, post, by rw [e]; rfl, congrArg (· + 1) len⟩

end ModifyAt

/-! ## Sums over the values of the pieces -/

section Sums

variable {S C : Type}

/-- The sum over all assignments of values to the pieces. Each piece is described by a symbol from
`S`; `conc` gives the list of values that it can take. The assignments are the product of these
lists. -/
def cellsSum (conc : S → List C) : List S → (List C → Nat) → Nat
  | [], F => F []
  | c :: cs, F => mass (conc c) fun cell => cellsSum conc cs fun cells => F (cell :: cells)

/-- The number of assignments of values. -/
def cellsSize (conc : S → List C) : List S → Nat
  | [] => 1
  | c :: cs => (conc c).length * cellsSize conc cs

theorem cellsSum_congr (conc : S → List C) : ∀ (ss : List S) {F G : List C → Nat},
    (∀ cells, F cells = G cells) → cellsSum conc ss F = cellsSum conc ss G
  | [], _, _, h => h []
  | _ :: cs, _, _, h =>
    mass_congr _ (fun cell => cellsSum_congr conc cs (fun cells => h (cell :: cells)))

theorem cellsSum_mono (conc : S → List C) : ∀ (ss : List S) {F G : List C → Nat},
    (∀ cells, F cells ≤ G cells) → cellsSum conc ss F ≤ cellsSum conc ss G
  | [], _, _, h => h []
  | _ :: cs, _, _, h =>
    mass_mono _ (fun cell => cellsSum_mono conc cs (fun cells => h (cell :: cells)))

/-- It suffices to look at assignments of the same length as the list of symbols. -/
theorem cellsSum_len (conc : S → List C) : ∀ (ss : List S) {F G : List C → Nat},
    (∀ cells, cells.length = ss.length → F cells = G cells) →
      cellsSum conc ss F = cellsSum conc ss G
  | [], _, _, h => h [] rfl
  | _ :: cs, _, _, h =>
    mass_congr _ (fun cell => cellsSum_len conc cs
      (fun cells hl => h (cell :: cells) (congrArg (· + 1) hl)))

/-- The same for an inequality. -/
theorem cellsSum_len_le (conc : S → List C) : ∀ (ss : List S) {F G : List C → Nat},
    (∀ cells, cells.length = ss.length → F cells ≤ G cells) →
      cellsSum conc ss F ≤ cellsSum conc ss G
  | [], _, _, h => h [] rfl
  | _ :: cs, _, _, h =>
    mass_mono _ (fun cell => cellsSum_len_le conc cs
      (fun cells hl => h (cell :: cells) (congrArg (· + 1) hl)))

theorem cellsSum_const (conc : S → List C) : ∀ (ss : List S) (k : Nat),
    cellsSum conc ss (fun _ => k) = cellsSize conc ss * k
  | [], k => (Nat.one_mul k).symm
  | c :: cs, k => by
    show mass (conc c) (fun _ => cellsSum conc cs (fun _ => k)) =
      (conc c).length * cellsSize conc cs * k
    rw [mass_const, cellsSum_const conc cs k, Nat.mul_assoc]

theorem cellsSum_add (conc : S → List C) : ∀ (ss : List S) (F G : List C → Nat),
    cellsSum conc ss (fun cells => F cells + G cells) =
      cellsSum conc ss F + cellsSum conc ss G
  | [], _, _ => rfl
  | c :: cs, F, G => by
    show mass (conc c) (fun cell => cellsSum conc cs
        (fun cells => F (cell :: cells) + G (cell :: cells))) =
      mass (conc c) (fun cell => cellsSum conc cs (fun cells => F (cell :: cells))) +
        mass (conc c) (fun cell => cellsSum conc cs (fun cells => G (cell :: cells)))
    rw [mass_congr _ (fun cell => cellsSum_add conc cs _ _), mass_add]

theorem cellsSum_scale (conc : S → List C) : ∀ (ss : List S) (F : List C → Nat) (k : Nat),
    cellsSum conc ss (fun cells => F cells * k) = cellsSum conc ss F * k
  | [], _, _ => rfl
  | c :: cs, F, k => by
    show mass (conc c) (fun cell => cellsSum conc cs (fun cells => F (cell :: cells) * k)) =
      mass (conc c) (fun cell => cellsSum conc cs (fun cells => F (cell :: cells))) * k
    rw [mass_congr _ (fun cell => cellsSum_scale conc cs _ k), mass_scale]

theorem cellsSum_scale_left (conc : S → List C) : ∀ (ss : List S) (F : List C → Nat) (k : Nat),
    cellsSum conc ss (fun cells => k * F cells) = k * cellsSum conc ss F
  | [], _, _ => rfl
  | c :: cs, F, k => by
    show mass (conc c) (fun cell => cellsSum conc cs (fun cells => k * F (cell :: cells))) =
      k * mass (conc c) (fun cell => cellsSum conc cs (fun cells => F (cell :: cells)))
    rw [mass_congr _ (fun cell => cellsSum_scale_left conc cs _ k), mass_scale_left]

/-- A sum over the pieces commutes with any other finite sum. -/
theorem cellsSum_mass (conc : S → List C) {X : Type} (xs : List X) :
    ∀ (ss : List S) (F : X → List C → Nat),
      cellsSum conc ss (fun cells => mass xs (fun y => F y cells)) =
        mass xs (fun y => cellsSum conc ss (F y))
  | [], _ => rfl
  | c :: cs, F => by
    show mass (conc c) (fun cell => cellsSum conc cs
        (fun cells => mass xs (fun y => F y (cell :: cells)))) =
      mass xs (fun y => mass (conc c) (fun cell =>
        cellsSum conc cs (fun cells => F y (cell :: cells))))
    rw [mass_congr _ (fun cell => cellsSum_mass conc xs cs (fun y cells => F y (cell :: cells)))]
    exact mass_swap _ xs _

theorem cellsSum_append (conc : S → List C) (ts : List S) :
    ∀ (ss : List S) (F : List C → Nat),
      cellsSum conc (ss ++ ts) F =
        cellsSum conc ss (fun a => cellsSum conc ts (fun b => F (a ++ b)))
  | [], _ => rfl
  | _ :: cs, F =>
    mass_congr _ (fun cell => cellsSum_append conc ts cs (fun cells => F (cell :: cells)))

/-- A sum over a list with a distinguished piece: first the head, then the piece itself, then the
tail. -/
theorem cellsSum_at (conc : S → List C) (pre : List S) (c : S) (post : List S)
    (F : List C → Nat) :
    cellsSum conc (pre ++ c :: post) F =
      cellsSum conc pre (fun a => mass (conc c) (fun cell =>
        cellsSum conc post (fun b => F (a ++ cell :: b)))) :=
  cellsSum_append conc (c :: post) pre F

/-- A new piece at the end of the list. -/
theorem cellsSum_snoc (conc : S → List C) (ss : List S) (c : S) (F : List C → Nat) :
    cellsSum conc (ss ++ [c]) F =
      cellsSum conc ss (fun a => mass (conc c) (fun cell => F (a ++ [cell]))) :=
  cellsSum_append conc [c] ss F

theorem cellsSize_append (conc : S → List C) (ts : List S) : ∀ (ss : List S),
    cellsSize conc (ss ++ ts) = cellsSize conc ss * cellsSize conc ts
  | [] => (Nat.one_mul _).symm
  | c :: cs => by
    show (conc c).length * cellsSize conc (cs ++ ts) =
      (conc c).length * cellsSize conc cs * cellsSize conc ts
    rw [cellsSize_append conc ts cs, Nat.mul_assoc]

theorem cellsSize_at (conc : S → List C) (pre : List S) (c : S) (post : List S) :
    cellsSize conc (pre ++ c :: post) =
      (conc c).length * (cellsSize conc pre * cellsSize conc post) := by
  rw [cellsSize_append]
  show cellsSize conc pre * ((conc c).length * cellsSize conc post) = _
  ac_rfl

theorem cellsSum_le (conc : S → List C) (ss : List S) (F : List C → Nat) (k : Nat)
    (h : ∀ cells, F cells ≤ k) : cellsSum conc ss F ≤ cellsSize conc ss * k := by
  rw [← cellsSum_const]
  exact cellsSum_mono conc ss h

end Sums

/-! ## A step on one piece inside a sum -/

section Lift

variable {S C β ι : Type}

theorem mass_single {X : Type} (z : X) (G : X → Nat) : mass [z] G = G z := by
  rw [mass_cons, mass_nil, Nat.add_zero]

/-- A step on the piece with index `pre.length`, exact form. If the sum over the values of one piece
after the step splits into a sum over outcomes `j` with new symbols `c' j` and observations `obs j`,
then so does the sum over the whole list. -/
theorem cellsSum_step (conc : S → List C) (f : C → β × C) (dflt : β) (pre : List S) (c : S)
    (post : List S) (J : List ι) (c' : ι → S) (obs : ι → β)
    (cell_eq : ∀ Ψ : β → C → Nat,
      mass (conc c) (fun cell => Ψ (f cell).1 (f cell).2) =
        mass J (fun j => mass (conc (c' j)) (fun cell => Ψ (obs j) cell)))
    (F : β → List C → Nat) :
    cellsSum conc (pre ++ c :: post)
        (fun cells => F (modifyAt f dflt pre.length cells).1
          (modifyAt f dflt pre.length cells).2) =
      mass J (fun j => cellsSum conc (pre ++ c' j :: post) (F (obs j))) := by
  rw [cellsSum_at]
  have inner : ∀ a : List C, a.length = pre.length →
      mass (conc c) (fun cell => cellsSum conc post (fun b =>
        F (modifyAt f dflt pre.length (a ++ cell :: b)).1
          (modifyAt f dflt pre.length (a ++ cell :: b)).2)) =
      mass J (fun j => mass (conc (c' j)) (fun cell =>
        cellsSum conc post (fun b => F (obs j) (a ++ cell :: b)))) := by
    intro a hl
    rw [← hl, mass_congr _ (fun cell => cellsSum_congr conc post (fun b => by
      rw [modifyAt_append]))]
    exact cell_eq (fun o cell => cellsSum conc post (fun b => F o (a ++ cell :: b)))
  rw [cellsSum_len conc pre inner, cellsSum_mass]
  apply mass_congr
  intro j
  exact (cellsSum_at conc pre (c' j) post (F (obs j))).symm

/-- A step on the piece with index `pre.length`, upper bound. If the sum over the values of one
piece after the step is at most `E` worst cases plus `M` sums over a new symbol with observation
`o'`, then the sum over the whole list is bounded in the same way. -/
theorem cellsSum_step_le (conc : S → List C) (f : C → β × C) (dflt : β) (pre : List S) (c : S)
    (post : List S) (c' : S) (o' : β) (E M : Nat)
    (cell_le : ∀ (Ψ : β → C → Nat) (k : Nat), (∀ o cell, Ψ o cell ≤ k) →
      mass (conc c) (fun cell => Ψ (f cell).1 (f cell).2) ≤
        E * k + M * mass (conc c') (fun cell => Ψ o' cell))
    (F : β → List C → Nat) (k : Nat) (bounded : ∀ o cells, F o cells ≤ k) :
    cellsSum conc (pre ++ c :: post)
        (fun cells => F (modifyAt f dflt pre.length cells).1
          (modifyAt f dflt pre.length cells).2) ≤
      E * (cellsSize conc pre * (cellsSize conc post * k)) +
        M * cellsSum conc (pre ++ c' :: post) (F o') := by
  rw [cellsSum_at, cellsSum_at]
  have inner : ∀ a : List C, a.length = pre.length →
      mass (conc c) (fun cell => cellsSum conc post (fun b =>
        F (modifyAt f dflt pre.length (a ++ cell :: b)).1
          (modifyAt f dflt pre.length (a ++ cell :: b)).2)) ≤
      E * (cellsSize conc post * k) +
        M * mass (conc c') (fun cell => cellsSum conc post (fun b => F o' (a ++ cell :: b))) := by
    intro a hl
    rw [← hl, mass_congr _ (fun cell => cellsSum_congr conc post (fun b => by
      rw [modifyAt_append]))]
    exact cell_le (fun o cell => cellsSum conc post (fun b => F o (a ++ cell :: b))) _
      (fun o cell => cellsSum_le conc post _ k (fun b => bounded o _))
  refine Nat.le_trans (cellsSum_len_le conc pre inner) (Nat.le_of_eq ?_)
  rw [cellsSum_add, cellsSum_const, cellsSum_scale_left]
  congr 1
  ac_rfl

end Lift

/-! ## Piece symbols for counting forgeries -/

section AuthSyms

variable {d v : Nat}

/-- The piece with which the message `x` is sealed into the packet `p` under the hash function
`h`. -/
def keyOf (h : BitVec d → BitVec v) (x : BitVec d) (p : Packet d v) : BitVec (d + v) :=
  joinKey (x ^^^ p.1) (h p.1 ^^^ p.2)

theorem seal_keyOf (h : BitVec d → BitVec v) (x : BitVec d) (p : Packet d v) :
    sealPacket h (keyOf h x p) x = p := by
  unfold sealPacket keyOf
  rw [KeyGrowth.outOf_joinKey, KeyGrowth.padOf_joinKey, xor_cancel_left]
  show (p.1, h p.1 ^^^ (h p.1 ^^^ p.2)) = p
  rw [xor_cancel_left]

/-- A packet under a uniform piece is uniform, and the piece is recovered from the packet: the sum
over pieces equals the sum over packets. -/
theorem mass_seal (h : BitVec d → BitVec v) (x : BitVec d)
    (F : Packet d v → BitVec (d + v) → Nat) :
    mass (words (d + v)) (fun u => F (sealPacket h u x) u) =
      mass (pairs (words d) (words v)) (fun p => F p (keyOf h x p)) := by
  rw [KeyGrowth.mass_split, mass_pairs]
  have e : ∀ (o : BitVec d) (b : BitVec v),
      F (sealPacket h (joinKey o b) x) (joinKey o b) =
        (fun ct => (fun t => F (ct, t) (keyOf h x (ct, t))) (h ct ^^^ b)) (x ^^^ o) := by
    intro o b
    show F (sealPacket h (joinKey o b) x) (joinKey o b) =
      F (x ^^^ o, h (x ^^^ o) ^^^ b) (keyOf h x (x ^^^ o, h (x ^^^ o) ^^^ b))
    unfold keyOf sealPacket
    rw [KeyGrowth.outOf_joinKey, KeyGrowth.padOf_joinKey]
    show F (x ^^^ o, h (x ^^^ o) ^^^ b) (joinKey o b) =
      F (x ^^^ o, h (x ^^^ o) ^^^ b)
        (joinKey (x ^^^ (x ^^^ o)) (h (x ^^^ o) ^^^ (h (x ^^^ o) ^^^ b)))
    rw [xor_cancel_left, xor_cancel_left]
  rw [mass_congr _ (fun o => mass_congr _ (fun b => e o b))]
  refine Eq.trans (xor_mass x (fun ct => mass (words v) (fun b =>
    (fun t => F (ct, t) (keyOf h x (ct, t))) (h ct ^^^ b)))) ?_
  apply mass_congr
  intro ct
  exact xor_mass (h ct) (fun t => F (ct, t) (keyOf h x (ct, t)))

/-- The symbol of a piece in the comparison world, for counting forgeries. `fresh` is a shared piece
that nobody has used. `rcvOnly` is a piece held only by the receiver: Bob's extra piece under which
Bob is the receiver. `sndOnly` is a piece left only with the sender: Bob's extra piece under which
Bob is the sender, or a piece whose receiver has already burned its own. `sent x p` means the sender
sealed `x` into the packet `p` and the receiver has checked nothing yet. `dead` is a piece that no
longer affects anything. -/
inductive ASym (d v : Nat) where
  | fresh : ASym d v
  | rcvOnly : ASym d v
  | sndOnly : ASym d v
  | sent (x : BitVec d) (p : Packet d v) : ASym d v
  | dead (msg : Option (BitVec d)) : ASym d v

/-- The values of a piece with the given symbol. Fresh pieces are uniform; for a shared piece the
two parties hold the same value. The piece under a sent packet is determined by the packet and the
hash function. -/
def aconc (h : BitVec d → BitVec v) : ASym d v → List (Cell d v)
  | .fresh => (words (d + v)).map fun u => ⟨some u, some u, none⟩
  | .rcvOnly => (words (d + v)).map fun u => ⟨none, some u, none⟩
  | .sndOnly => (words (d + v)).map fun u => ⟨some u, none, none⟩
  | .sent x p => [⟨none, some (keyOf h x p), some x⟩]
  | .dead msg => [⟨none, none, msg⟩]

/-- A forgery is still possible under the piece: the receiver has it and it is not burned. -/
def liveOne : ASym d v → Nat
  | .fresh => 1
  | .rcvOnly => 1
  | .sent _ _ => 1
  | _ => 0

/-- The number of pieces under which a forgery is still possible. -/
def live : List (ASym d v) → Nat
  | [] => 0
  | c :: l => liveOne c + live l

/-- The number of values of a piece with the given symbol. -/
def sizeOne : ASym d v → Nat
  | .fresh => 2^(d + v)
  | .rcvOnly => 2^(d + v)
  | .sndOnly => 2^(d + v)
  | _ => 1

/-- The number of assignments of values. -/
def sizeA : List (ASym d v) → Nat
  | [] => 1
  | c :: l => sizeOne c * sizeA l

theorem aconc_length (h : BitVec d → BitVec v) (c : ASym d v) :
    (aconc h c).length = sizeOne c := by
  cases c with
  | fresh => show ((words (d + v)).map _).length = _; rw [List.length_map, WC.words_length]; rfl
  | rcvOnly =>
    show ((words (d + v)).map _).length = _; rw [List.length_map, WC.words_length]; rfl
  | sndOnly =>
    show ((words (d + v)).map _).length = _; rw [List.length_map, WC.words_length]; rfl
  | sent x p => rfl
  | dead msg => rfl

theorem cellsSize_aconc (h : BitVec d → BitVec v) : ∀ (l : List (ASym d v)),
    cellsSize (aconc h) l = sizeA l
  | [] => rfl
  | c :: l => by
    show (aconc h c).length * cellsSize (aconc h) l = sizeOne c * sizeA l
    rw [aconc_length, cellsSize_aconc h l]

theorem live_append (post : List (ASym d v)) : ∀ (pre : List (ASym d v)),
    live (pre ++ post) = live pre + live post
  | [] => (Nat.zero_add _).symm
  | c :: pre => by
    show liveOne c + live (pre ++ post) = liveOne c + live pre + live post
    rw [live_append post pre, Nat.add_assoc]

theorem live_at (pre : List (ASym d v)) (c : ASym d v) (post : List (ASym d v)) :
    live (pre ++ c :: post) = liveOne c + (live pre + live post) := by
  rw [live_append]
  show live pre + (liveOne c + live post) = _
  omega

theorem sizeA_append (post : List (ASym d v)) : ∀ (pre : List (ASym d v)),
    sizeA (pre ++ post) = sizeA pre * sizeA post
  | [] => (Nat.one_mul _).symm
  | c :: pre => by
    show sizeOne c * sizeA (pre ++ post) = sizeOne c * sizeA pre * sizeA post
    rw [sizeA_append post pre, Nat.mul_assoc]

theorem sizeA_at (pre : List (ASym d v)) (c : ASym d v) (post : List (ASym d v)) :
    sizeA (pre ++ c :: post) = sizeOne c * (sizeA pre * sizeA post) := by
  rw [sizeA_append]
  show sizeA pre * (sizeOne c * sizeA post) = _
  ac_rfl

end AuthSyms

/-! ## Authenticity of data on an ideal key: the steps `send` and `deliver` -/

section AuthCells

variable {d v : Nat}

/-- The packets that the adversary can see at the step "send". -/
def sendIdx : ASym d v → List (Packet d v)
  | .fresh => pairs (words d) (words v)
  | .sndOnly => pairs (words d) (words v)
  | _ => [(0, 0)]

/-- The symbol of a piece after the step "send", if the adversary saw the packet `p`. -/
def sendTo (x : BitVec d) : ASym d v → Packet d v → ASym d v
  | .fresh, p => .sent x p
  | .sndOnly, _ => .dead (some x)
  | c, _ => c

/-- The step "send" on one piece: the sum over the values of the piece equals the sum over the
packets seen and the values of the piece with the new symbol. -/
theorem send_cell (h : BitVec d → BitVec v) (x : BitVec d) (c : ASym d v)
    (Ψ : Packet d v → Cell d v → Nat) :
    mass (aconc h c) (fun cell => Ψ (sendCell h x cell).1 (sendCell h x cell).2) =
      mass (sendIdx c) (fun p => mass (aconc h (sendTo x c p)) (fun cell => Ψ p cell)) := by
  cases c with
  | fresh =>
    show mass ((words (d + v)).map _) _ = mass (pairs (words d) (words v)) _
    rw [mass_map]
    refine Eq.trans (mass_seal h x (fun p u => Ψ p ⟨none, some u, some x⟩)) ?_
    apply mass_congr
    intro p
    exact (mass_single _ _).symm
  | sndOnly =>
    show mass ((words (d + v)).map _) _ = mass (pairs (words d) (words v)) _
    rw [mass_map]
    refine Eq.trans (mass_seal h x (fun p _ => Ψ p ⟨none, none, some x⟩)) ?_
    apply mass_congr
    intro p
    exact (mass_single _ _).symm
  | rcvOnly =>
    show mass ((words (d + v)).map _) _ = mass [((0 : BitVec d), (0 : BitVec v))] _
    rw [mass_single]
    show mass ((words (d + v)).map _) _ = mass ((words (d + v)).map _) _
    rw [mass_map, mass_map]
    rfl
  | sent y q =>
    show mass [_] _ = mass [((0 : BitVec d), (0 : BitVec v))] _
    rw [mass_single, mass_single]
    exact (mass_single _ _).symm
  | dead msg =>
    show mass [_] _ = mass [((0 : BitVec d), (0 : BitVec v))] _
    rw [mass_single, mass_single]
    exact (mass_single _ _).symm

theorem sendTo_live (x : BitVec d) (c : ASym d v) (p : Packet d v) :
    liveOne (sendTo x c p) = liveOne c := by
  cases c <;> rfl

theorem send_sizes (x : BitVec d) (c : ASym d v) (A B : Nat) :
    mass (sendIdx c) (fun p => A * (sizeOne (sendTo x c p) * B)) = A * (sizeOne c * B) := by
  cases c with
  | fresh =>
    show mass (pairs (words d) (words v)) (fun _ => A * (1 * B)) = A * (2^(d + v) * B)
    rw [mass_const, pairs_length, WC.words_length, WC.words_length, Nat.one_mul, Nat.pow_add]
    ac_rfl
  | sndOnly =>
    show mass (pairs (words d) (words v)) (fun _ => A * (1 * B)) = A * (2^(d + v) * B)
    rw [mass_const, pairs_length, WC.words_length, WC.words_length, Nat.one_mul, Nat.pow_add]
    ac_rfl
  | rcvOnly => exact mass_single _ _
  | sent y q => exact mass_single _ _
  | dead msg => exact mass_single _ _

/-- A check under a fresh shared piece: the packet passes on `2^d` values of the piece out of
`2^(d+v)`; otherwise the answer is a rejection, and the piece remains only with the sender. -/
theorem check_fresh (h : BitVec d → BitVec v) (p : Packet d v)
    (Ψ : Bool × Bool → Cell d v → Nat) (k : Nat) (hΨ : ∀ o cell, Ψ o cell ≤ k) :
    mass (aconc h .fresh) (fun cell => Ψ (checkCell h p cell).1 (checkCell h p cell).2) ≤
      2^d * k + 1 * mass (aconc h .sndOnly) (fun cell => Ψ (false, false) cell) := by
  show mass ((words (d + v)).map _) _ ≤ 2^d * k + 1 * mass ((words (d + v)).map _) _
  rw [mass_map, mass_map, Nat.one_mul, ← verify_count h p, ← mass_scale, ← mass_add]
  apply mass_mono
  intro u
  show Ψ (verify h u p, verify h u p && true) ⟨some u, none, none⟩ ≤
    (if verify h u p = true then 1 else 0) * k + Ψ (false, false) ⟨some u, none, none⟩
  cases hv : verify h u p with
  | false => exact Nat.le_add_left _ _
  | true =>
    rw [ite_eq_left rfl, Nat.one_mul]
    exact Nat.le_trans (hΨ _ _) (Nat.le_add_right _ _)

/-- A check under the receiver's extra piece: the same, but after the check the piece no longer
affects anything. -/
theorem check_rcvOnly (h : BitVec d → BitVec v) (p : Packet d v)
    (Ψ : Bool × Bool → Cell d v → Nat) (k : Nat) (hΨ : ∀ o cell, Ψ o cell ≤ k) :
    mass (aconc h .rcvOnly) (fun cell => Ψ (checkCell h p cell).1 (checkCell h p cell).2) ≤
      2^d * k + 2^(d + v) * mass (aconc h (.dead none)) (fun cell => Ψ (false, false) cell) := by
  show mass ((words (d + v)).map _) _ ≤ 2^d * k + 2^(d + v) * mass [_] _
  rw [mass_map, mass_single, ← verify_count h p, ← mass_scale,
    ← WC.words_length (d + v), ← mass_const, ← mass_add]
  apply mass_mono
  intro u
  show Ψ (verify h u p, verify h u p && true) ⟨none, none, none⟩ ≤
    (if verify h u p = true then 1 else 0) * k + Ψ (false, false) ⟨none, none, none⟩
  cases hv : verify h u p with
  | false => exact Nat.le_add_left _ _
  | true =>
    rw [ite_eq_left rfl, Nat.one_mul]
    exact Nat.le_trans (hΨ _ _) (Nat.le_add_right _ _)

/-- A check under a piece with which the packet `q` has already been sealed: the answer is
determined by the hash function. -/
theorem check_sent (h : BitVec d → BitVec v) (p : Packet d v) (x : BitVec d) (q : Packet d v)
    (Ψ : Bool × Bool → Cell d v → Nat) :
    mass (aconc h (.sent x q)) (fun cell => Ψ (checkCell h p cell).1 (checkCell h p cell).2) =
      mass [()] (fun _ => mass (aconc h (.dead (some x))) (fun cell =>
        Ψ (verify h (keyOf h x q) p,
          verify h (keyOf h x q) p && decide (p.1 ^^^ outOf (keyOf h x q) ≠ x)) cell)) := by
  show mass [_] _ = mass [()] (fun _ => mass [_] _)
  rw [mass_single, mass_single, mass_single]
  rfl

/-- A check under a piece that the receiver does not have: a rejection, nothing changes. -/
theorem check_void (h : BitVec d → BitVec v) (p : Packet d v) (c : ASym d v)
    (hc : c = .sndOnly ∨ ∃ msg, c = .dead msg) (Ψ : Bool × Bool → Cell d v → Nat) :
    mass (aconc h c) (fun cell => Ψ (checkCell h p cell).1 (checkCell h p cell).2) =
      mass [()] (fun _ => mass (aconc h c) (fun cell => Ψ (false, false) cell)) := by
  rw [mass_single]
  cases hc with
  | inl e =>
    subst e
    show mass ((words (d + v)).map _) _ = mass ((words (d + v)).map _) _
    rw [mass_map, mass_map]
    rfl
  | inr e =>
    obtain ⟨msg, e⟩ := e
    subst e
    rfl

/-- The number of hash keys for which a packet `p` with a different text passes under a piece with
the sent packet `q` is at most the parameter of the family. -/
theorem sent_forgery_count {KD : Type} {bound : Nat} {dkeys : List KD}
    {dhash : KD → BitVec d → BitVec v} (axu : WC.AXU dkeys dhash bound) (x : BitVec d)
    (q p : Packet d v) :
    mass dkeys (fun kd =>
      if (verify (dhash kd) (keyOf (dhash kd) x q) p &&
        decide (p.1 ^^^ outOf (keyOf (dhash kd) x q) ≠ x)) = true then 1 else 0) ≤ bound := by
  by_cases same : p.1 = q.1
  · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
    refine Eq.trans (mass_congr (g := fun _ => 0) _ (fun kd => ?_)) ?_
    · have text : p.1 ^^^ outOf (keyOf (dhash kd) x q) = x := by
        unfold keyOf
        rw [KeyGrowth.outOf_joinKey, same, BitVec.xor_comm x q.1, xor_cancel_left]
      rw [text]
      simp
    · rw [mass_const, Nat.mul_zero]
  · refine Nat.le_trans (mass_mono _ (fun kd => ?_)) (axu q.1 p.1 same (p.2 ^^^ q.2))
    by_cases hit : (verify (dhash kd) (keyOf (dhash kd) x q) p &&
        decide (p.1 ^^^ outOf (keyOf (dhash kd) x q) ≠ x)) = true
    · rw [ite_eq_left hit]
      have ok : verify (dhash kd) (keyOf (dhash kd) x q) p = true := by
        cases hv : verify (dhash kd) (keyOf (dhash kd) x q) p with
        | true => rfl
        | false => rw [hv] at hit; exact absurd hit (by simp)
      have eq : dhash kd p.1 ^^^ dhash kd q.1 = p.2 ^^^ q.2 := by
        have t : dhash kd p.1 ^^^ (dhash kd q.1 ^^^ q.2) = p.2 := by
          have t0 := of_decide_eq_true ok
          unfold keyOf at t0
          rw [KeyGrowth.padOf_joinKey] at t0
          exact t0
        rw [← BitVec.xor_assoc] at t
        exact (xor_eq_iff _ _ _).mp t
      rw [ite_eq_left eq]
      exact Nat.le_refl _
    · rw [ite_eq_right hit]
      exact Nat.zero_le _

/-- If under a piece with the sent packet `q` the forgery did not pass, the receiver's answer is
known to the adversary in advance: the packet is accepted exactly when it is the packet `q`
itself. -/
theorem sent_answer (h : BitVec d → BitVec v) (x : BitVec d) (q p : Packet d v)
    (clean : (verify h (keyOf h x q) p &&
      decide (p.1 ^^^ outOf (keyOf h x q) ≠ x)) = false) :
    verify h (keyOf h x q) p = decide (p = q) := by
  have hq : sealPacket h (keyOf h x q) x = q := seal_keyOf h x q
  have base := honest_answer h (keyOf h x q) x (fun _ => p) clean
  rw [hq] at base
  exact base

end AuthCells

section AuthSteps

variable {KD : Type} {d v w c m : Nat}

/-- The authenticity statement on an ideal key for one strategy and one way of counting `ev`. The
pieces are given by symbols: fresh ones are uniform and independent, shared ones are the same for
both parties, the hash key of the data tag is uniform. Then a forgery occurs in at most the fraction
`(live S + r) · bound / dkeys.length` of the variants: the adversary has one attempt for each piece
under which a forgery is still possible and for each future round. -/
def AuthInv (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool)
    (bound : Nat) {r : Nat} (ev : CExp (d + v) w c m r → Nat) (plan : Plan d v w c m r) :
    Prop :=
  ∀ (S : List (ASym d v)) (log : List (Event d v w c m)),
    mass dkeys (fun kd => cellsSum (aconc (dhash kd)) S (fun cells =>
      ev (compile (dhash kd) dir badV ⟨cells, false, log⟩ plan))) ≤
    (live S + r) * bound * (sizeA S * vol d v w m r)

/-- The step "send" on an ideal key: no forgery occurs in it, and the sender's packet is uniform. -/
theorem send_auth {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (dir : Nat → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat) (n : Nat) (x : BitVec d)
    (next : Packet d v → Plan d v w c m r)
    (ih : ∀ p, AuthInv dkeys dhash dir bound ev (next p)) :
    AuthInv dkeys dhash dir bound ev (.send n x next) := by
  intro S log
  have unfoldL : ∀ (kd : KD) (cells : List (Cell d v)),
      ev (compile (dhash kd) dir badV ⟨cells, false, log⟩ (.send n x next)) =
        (fun (p : Packet d v) (cells' : List (Cell d v)) =>
          ev (compile (dhash kd) dir badV ⟨cells', false, .inr (.sent n p) :: log⟩ (next p)))
          (modifyAt (sendCell (dhash kd) x) (0, 0) n cells).1
          (modifyAt (sendCell (dhash kd) x) (0, 0) n cells).2 := by
    intro kd cells
    rw [compile]
    rfl
  rw [mass_congr _ (fun kd => cellsSum_congr _ S (fun cells => unfoldL kd cells))]
  by_cases hn : n < S.length
  · obtain ⟨pre, c0, post, e, len⟩ := split_at S n hn
    subst e
    subst len
    rw [mass_congr _ (fun kd => cellsSum_step (aconc (dhash kd)) (sendCell (dhash kd) x) (0, 0)
      pre c0 post (sendIdx c0) (sendTo x c0) (fun p => p) (send_cell (dhash kd) x c0)
      (fun (p : Packet d v) (cells' : List (Cell d v)) =>
        ev (compile (dhash kd) dir badV ⟨cells', false, .inr (.sent pre.length p) :: log⟩
          (next p)))),
      mass_swap]
    refine Nat.le_trans (mass_mono _ (fun p =>
      ih p (pre ++ sendTo x c0 p :: post) (.inr (.sent pre.length p) :: log))) (Nat.le_of_eq ?_)
    have e : ∀ p : Packet d v,
        (live (pre ++ sendTo x c0 p :: post) + r) * bound *
            (sizeA (pre ++ sendTo x c0 p :: post) * vol d v w m r) =
          (liveOne c0 + (live pre + live post) + r) * bound *
            (sizeOne (sendTo x c0 p) * (sizeA pre * sizeA post * vol d v w m r)) := by
      intro p
      rw [live_at, sizeA_at, sendTo_live, Nat.mul_assoc (sizeOne (sendTo x c0 p))]
    rw [mass_congr _ e, send_sizes, live_at, sizeA_at, Nat.mul_assoc (sizeOne c0)]
  · have ge : S.length ≤ n := Nat.le_of_not_lt hn
    rw [mass_congr _ (fun kd => cellsSum_len _ S (fun cells hl => by
      rw [modifyAt_ge _ _ n cells (by rw [hl]; exact ge)]))]
    exact ih (0, 0) S (.inr (.sent n (0, 0)) :: log)

/-- The count of the continuation after a check, as a function of the hash key, the outcome of the
check and the pieces. -/
private def afterCheck (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (ev : CExp (d + v) w c m r → Nat) (next : Bool → Plan d v w c m r) (n : Nat)
    (p : Packet d v) (log : List (Event d v w c m)) (kd : KD) (o : Bool × Bool)
    (cells : List (Cell d v)) : Nat :=
  ev (compile (dhash kd) dir badV ⟨cells, false || o.2, .inr (.checked n p o.1) :: log⟩
    (next o.1))

private theorem auth_sum (N bound Z X R : Nat) (hX : X ≤ bound * Z) (hR : R ≤ N * bound * Z) :
    X + R ≤ (1 + N) * bound * Z := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hX hR

/-- The step "deliver" on an ideal key. Under a fresh piece a packet passes on the fraction `1 /
2^v` of the values of the piece; under a piece with a sent packet a foreign text passes on at most
`bound` hash keys. In the remaining variants the receiver's answer is known to the adversary in
advance, and the induction hypothesis applies. The count `ev` is arbitrary as long as it does not
exceed the number of variants. -/
theorem check_auth {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    {r : Nat} (ev : CExp (d + v) w c m r → Nat) (bounded : ∀ t, ev t ≤ vol d v w m r)
    (n : Nat) (p : Packet d v) (next : Bool → Plan d v w c m r)
    (ih : ∀ ok, AuthInv dkeys dhash dir bound ev (next ok)) :
    AuthInv dkeys dhash dir bound ev (.deliver n p next) := by
  intro S log
  have unfoldL : ∀ (kd : KD) (cells : List (Cell d v)),
      ev (compile (dhash kd) dir badV ⟨cells, false, log⟩ (.deliver n p next)) =
        afterCheck dhash dir ev next n p log kd
          (modifyAt (checkCell (dhash kd) p) (false, false) n cells).1
          (modifyAt (checkCell (dhash kd) p) (false, false) n cells).2 := by
    intro kd cells
    rw [compile]
    rfl
  rw [mass_congr _ (fun kd => cellsSum_congr _ S (fun cells => unfoldL kd cells))]
  by_cases hn : n < S.length
  · obtain ⟨pre, c0, post, e, len⟩ := split_at S n hn
    subst e
    subst len
    have first : dkeys.length * (2^d * (sizeA pre * (sizeA post * vol d v w m r))) ≤
        bound * (2^(d + v) * (sizeA pre * sizeA post) * vol d v w m r) :=
      calc dkeys.length * (2^d * (sizeA pre * (sizeA post * vol d v w m r)))
          ≤ bound * 2^v * (2^d * (sizeA pre * (sizeA post * vol d v w m r))) :=
            Nat.mul_le_mul_right _ big
        _ = bound * (2^(d + v) * (sizeA pre * sizeA post) * vol d v w m r) := by
            rw [Nat.pow_add]
            ac_rfl
    cases c0 with
    | fresh =>
      have per : ∀ kd : KD,
          cellsSum (aconc (dhash kd)) (pre ++ ASym.fresh :: post) (fun cells =>
            afterCheck dhash dir ev next pre.length p log kd
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).1
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).2) ≤
          2^d * (sizeA pre * (sizeA post * vol d v w m r)) +
            1 * cellsSum (aconc (dhash kd)) (pre ++ ASym.sndOnly :: post)
              (afterCheck dhash dir ev next pre.length p log kd (false, false)) := by
        intro kd
        have h := cellsSum_step_le (aconc (dhash kd)) (checkCell (dhash kd) p) (false, false)
          pre ASym.fresh post ASym.sndOnly (false, false) (2^d) 1 (check_fresh (dhash kd) p)
          (afterCheck dhash dir ev next pre.length p log kd) (vol d v w m r)
          (fun _ _ => bounded _)
        rw [cellsSize_aconc, cellsSize_aconc] at h
        exact h
      refine Nat.le_trans (mass_mono _ per) ?_
      rw [mass_add, mass_const, mass_congr _ (fun kd => Nat.one_mul _)]
      have hih := ih false (pre ++ ASym.sndOnly :: post)
        (.inr (.checked pre.length p false) :: log)
      rw [live_at pre ASym.sndOnly post, sizeA_at pre ASym.sndOnly post] at hih
      rw [live_at pre ASym.fresh post, sizeA_at pre ASym.fresh post]
      show _ ≤ (1 + (live pre + live post) + r) * bound *
        (2^(d + v) * (sizeA pre * sizeA post) * vol d v w m r)
      have n1 : 1 + (live pre + live post) + r = 1 + (live pre + live post + r) := by omega
      rw [n1]
      refine auth_sum _ _ _ _ _ first (Nat.le_trans hih (Nat.le_of_eq ?_))
      show (0 + (live pre + live post) + r) * bound *
        (2^(d + v) * (sizeA pre * sizeA post) * vol d v w m r) = _
      rw [Nat.zero_add]
    | rcvOnly =>
      have per : ∀ kd : KD,
          cellsSum (aconc (dhash kd)) (pre ++ ASym.rcvOnly :: post) (fun cells =>
            afterCheck dhash dir ev next pre.length p log kd
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).1
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).2) ≤
          2^d * (sizeA pre * (sizeA post * vol d v w m r)) +
            2^(d + v) * cellsSum (aconc (dhash kd)) (pre ++ ASym.dead none :: post)
              (afterCheck dhash dir ev next pre.length p log kd (false, false)) := by
        intro kd
        have h := cellsSum_step_le (aconc (dhash kd)) (checkCell (dhash kd) p) (false, false)
          pre ASym.rcvOnly post (ASym.dead none) (false, false) (2^d) (2^(d + v))
          (check_rcvOnly (dhash kd) p)
          (afterCheck dhash dir ev next pre.length p log kd) (vol d v w m r)
          (fun _ _ => bounded _)
        rw [cellsSize_aconc, cellsSize_aconc] at h
        exact h
      refine Nat.le_trans (mass_mono _ per) ?_
      rw [mass_add, mass_const, mass_scale_left]
      have hih := ih false (pre ++ ASym.dead none :: post)
        (.inr (.checked pre.length p false) :: log)
      rw [live_at pre (ASym.dead none) post, sizeA_at pre (ASym.dead none) post] at hih
      rw [live_at pre ASym.rcvOnly post, sizeA_at pre ASym.rcvOnly post]
      show _ ≤ (1 + (live pre + live post) + r) * bound *
        (2^(d + v) * (sizeA pre * sizeA post) * vol d v w m r)
      have n1 : 1 + (live pre + live post) + r = 1 + (live pre + live post + r) := by omega
      rw [n1]
      refine auth_sum _ _ _ _ _ first
        (Nat.le_trans (Nat.mul_le_mul_left _ hih) (Nat.le_of_eq ?_))
      show 2^(d + v) * ((0 + (live pre + live post) + r) * bound *
        (1 * (sizeA pre * sizeA post) * vol d v w m r)) = _
      rw [Nat.zero_add, Nat.one_mul]
      ac_rfl
    | sent x q =>
      have per : ∀ kd : KD,
          cellsSum (aconc (dhash kd)) (pre ++ ASym.sent x q :: post) (fun cells =>
            afterCheck dhash dir ev next pre.length p log kd
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).1
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).2) ≤
          (if (verify (dhash kd) (keyOf (dhash kd) x q) p &&
              decide (p.1 ^^^ outOf (keyOf (dhash kd) x q) ≠ x)) = true then 1 else 0) *
            (sizeA (pre ++ ASym.dead (some x) :: post) * vol d v w m r) +
          cellsSum (aconc (dhash kd)) (pre ++ ASym.dead (some x) :: post)
            (afterCheck dhash dir ev next pre.length p log kd (decide (p = q), false)) := by
        intro kd
        rw [cellsSum_step (aconc (dhash kd)) (checkCell (dhash kd) p) (false, false) pre
          (ASym.sent x q) post [()] (fun _ => ASym.dead (some x))
          (fun _ => (verify (dhash kd) (keyOf (dhash kd) x q) p,
            verify (dhash kd) (keyOf (dhash kd) x q) p &&
              decide (p.1 ^^^ outOf (keyOf (dhash kd) x q) ≠ x)))
          (check_sent (dhash kd) p x q) _, mass_single]
        cases hf : (verify (dhash kd) (keyOf (dhash kd) x q) p &&
            decide (p.1 ^^^ outOf (keyOf (dhash kd) x q) ≠ x)) with
        | false =>
          rw [sent_answer (dhash kd) x q p hf]
          exact Nat.le_add_left _ _
        | true =>
          rw [ite_eq_left rfl, Nat.one_mul]
          refine Nat.le_trans ?_ (Nat.le_add_right _ _)
          rw [← cellsSize_aconc (dhash kd)]
          exact cellsSum_le _ _ _ _ (fun _ => bounded _)
      refine Nat.le_trans (mass_mono _ per) ?_
      rw [mass_add, mass_scale]
      have hih := ih (decide (p = q)) (pre ++ ASym.dead (some x) :: post)
        (.inr (.checked pre.length p (decide (p = q))) :: log)
      rw [live_at pre (ASym.dead (some x)) post, sizeA_at pre (ASym.dead (some x)) post] at hih
      rw [live_at pre (ASym.sent x q) post, sizeA_at pre (ASym.sent x q) post,
        sizeA_at pre (ASym.dead (some x)) post]
      show _ ≤ (1 + (live pre + live post) + r) * bound *
        (1 * (sizeA pre * sizeA post) * vol d v w m r)
      have n1 : 1 + (live pre + live post) + r = 1 + (live pre + live post + r) := by omega
      rw [n1]
      refine auth_sum _ _ _ _ _
        (Nat.mul_le_mul_right _ (sent_forgery_count axu x q p))
        (Nat.le_trans hih (Nat.le_of_eq ?_))
      show (0 + (live pre + live post) + r) * bound *
        (1 * (sizeA pre * sizeA post) * vol d v w m r) = _
      rw [Nat.zero_add]
    | sndOnly =>
      rw [mass_congr _ (fun kd => (cellsSum_step (aconc (dhash kd)) (checkCell (dhash kd) p)
        (false, false) pre ASym.sndOnly post [()] (fun _ => ASym.sndOnly)
        (fun _ => (false, false)) (check_void (dhash kd) p ASym.sndOnly (Or.inl rfl))
        _).trans (mass_single _ _))]
      exact ih false (pre ++ ASym.sndOnly :: post) (.inr (.checked pre.length p false) :: log)
    | dead msg =>
      rw [mass_congr _ (fun kd => (cellsSum_step (aconc (dhash kd)) (checkCell (dhash kd) p)
        (false, false) pre (ASym.dead msg) post [()] (fun _ => ASym.dead msg)
        (fun _ => (false, false)) (check_void (dhash kd) p (ASym.dead msg) (Or.inr ⟨msg, rfl⟩))
        _).trans (mass_single _ _))]
      exact ih false (pre ++ ASym.dead msg :: post) (.inr (.checked pre.length p false) :: log)
  · have ge : S.length ≤ n := Nat.le_of_not_lt hn
    rw [mass_congr _ (fun kd => cellsSum_len _ S (fun cells hl => by
      rw [modifyAt_ge _ _ n cells (by rw [hl]; exact ge)]))]
    exact ih false S (.inr (.checked n p false) :: log)

end AuthSteps

/-! ## A round in the comparison world under a sum over the values of the pieces -/

section IdealRounds

variable {K : Type} {d v w c m : Nat}

private theorem leaf_ideal (hash : K → BitVec ((d + v) + w) → BitVec w)
    (t : CExp (d + v) w c m 0) (k : K) (padA padB : BitVec w) :
    (if verdictOf t = true then 1 else 0) = expIdealW hash .nil t k padA padB := by
  cases t with
  | leaf b => rfl

theorem vol_succ (d v w m r : Nat) :
    roundSize ((d + v) + w) m * (2^(d + v) * vol d v w m r) = vol d v w m (r+1) := by
  unfold vol
  rw [Nat.pow_succ]
  ac_rfl

/-- A round accepted by both parties in the comparison world: a shared piece appears. -/
theorem push_shared (dir : Nat → Bool) (cells : List (Cell d v)) (b0 : Bool)
    (log : List (Event d v w c m)) (cv : CView ((d + v) + w) c m w) (u : BitVec (d + v)) :
    (State.see ⟨cells, b0, log⟩ cv).push dir (some u) u =
      ⟨cells ++ [⟨some u, some u, none⟩], b0, .inl cv :: log⟩ := by
  show (⟨cells ++ [if dir cells.length then _ else _], b0, _⟩ : State d v w c m) = _
  cases dir cells.length <;> rfl

/-- The count of the continuation after a round in the comparison world while Alice continues. The
verdict is arbitrary. -/
def gMain (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (V : State d v w c m → Bool) {r : Nat}
    (next : CView ((d + v) + w) c m w → Plan d v w c m r) (ρs : Tape (Coin c m) r) (k : K)
    (padA padB : BitVec w) (b0 : Bool) (log : List (Event d v w c m))
    (cv : CView ((d + v) + w) c m w) (cells : List (Cell d v)) : Nat :=
  expIdealW hash ρs (compile h dir V ⟨cells, b0, .inl cv :: log⟩ (next cv)) k padA padB

/-- The count of the continuation in single rounds. -/
def gSolo (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (V : State d v w c m → Bool) {r : Nat}
    (next : CView ((d + v) + w) c m w → Plan d v w c m r) (ρs : Tape (Coin c m) r) (k : K)
    (padB : BitVec w) (b0 : Bool) (log : List (Event d v w c m))
    (cv : CView ((d + v) + w) c m w) (cells : List (Cell d v)) : Nat :=
  expSoloIdealW hash ρs (compile h dir V ⟨cells, b0, .inl cv :: log⟩ (next cv)) k padB

/-- The symbols of new pieces. `fr` is the shared piece of a round accepted by both parties. `ex b`
is Bob's extra piece; `b` says whether Bob is the receiver under it. The values of these symbols are
uniform pieces. -/
structure Fresh (Sym : Type) (conc : Sym → List (Cell d v)) where
  fr : Sym
  ex : Bool → Sym
  shared : ∀ G : Cell d v → Nat,
    mass (words (d + v)) (fun u => G ⟨some u, some u, none⟩) = mass (conc fr) G
  extra : ∀ (b : Bool) (G : Cell d v → Nat),
    mass (words (d + v)) (fun u =>
      G (if b then ⟨none, some u, none⟩ else ⟨some u, none, none⟩)) = mass (conc (ex b)) G

private theorem cells_branch {Sym : Type} {conc : Sym → List (Cell d v)} (fs : Fresh Sym conc)
    (dir : Nat → Bool) (S : List Sym) (ans ok : Prop) [Decidable ans] [Decidable ok]
    (Fm Fs Fp : List (Cell d v) → Nat) (C : Nat) :
    cellsSum conc S (fun cells =>
      if ans then
        (if ok then mass (words (d + v)) (fun u => Fm (cells ++ [⟨some u, some u, none⟩]))
          else mass (words (d + v)) (fun u => Fs (cells ++
            [if dir cells.length then ⟨none, some u, none⟩ else ⟨some u, none, none⟩])))
      else Fp cells * C) =
    if ans then
      (if ok then cellsSum conc (S ++ [fs.fr]) Fm
        else cellsSum conc (S ++ [fs.ex (dir S.length)]) Fs)
    else cellsSum conc S Fp * C := by
  by_cases ha : ans
  · by_cases ho : ok
    · rw [ite_eq_left ha, ite_eq_left ho,
        cellsSum_congr conc S (fun cells => by rw [ite_eq_left ha, ite_eq_left ho]),
        cellsSum_snoc]
      exact cellsSum_congr conc S (fun cells => fs.shared (fun cell => Fm (cells ++ [cell])))
    · rw [ite_eq_left ha, ite_eq_right ho,
        cellsSum_len conc S (fun cells hl => by rw [ite_eq_left ha, ite_eq_right ho, hl]),
        cellsSum_snoc]
      exact cellsSum_congr conc S (fun cells =>
        fs.extra (dir S.length) (fun cell => Fs (cells ++ [cell])))
  · rw [ite_eq_right ha, cellsSum_congr conc S (fun cells => by rw [ite_eq_right ha]),
      cellsSum_scale]

/-- A round in the comparison world while Alice continues, after summation over the values of the
pieces: an accepted round adds one piece, shared or extra. -/
theorem cells_round_main {Sym : Type} {conc : Sym → List (Cell d v)} (fs : Fresh Sym conc)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : State d v w c m → Bool) {r : Nat} (A : CAttack ((d + v) + w) c m w)
    (post : CView ((d + v) + w) c m w → Plan d v w c m 0)
    (next : CView ((d + v) + w) c m w → Plan d v w c m r)
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w)
    (S : List Sym) (b0 : Bool) (log : List (Event d v w c m)) :
    cellsSum conc S (fun cells => expIdealW hash (.cons ρ ρs)
      (compile h dir V ⟨cells, b0, log⟩ (.round A post next)) k padA padB) =
    mass (words ((d + v) + w)) (fun key => mass (tapes (words ((d + v) + w)) m) (fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
        (if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
          cellsSum conc (S ++ [fs.fr]) (gMain hash h dir V next ρs k (padOf key)
            (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) b0 log
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
        else
          cellsSum conc (S ++ [fs.ex (dir S.length)]) (gSolo hash h dir V next ρs k
            (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) b0 log
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))))
      else
        cellsSum conc S (gMain hash h dir V post Tape.nil k padA padB b0 log
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) *
          (2^(d + v) * vol d v w m r))) := by
  have unfoldL : ∀ cells : List (Cell d v),
      expIdealW hash (.cons ρ ρs)
          (compile h dir V ⟨cells, b0, log⟩ (.round A post next)) k padA padB =
        mass (words ((d + v) + w)) (fun key => mass (tapes (words ((d + v) + w)) m)
          (fun masks =>
            if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
              (if aliceOk A ρ
                  (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
                mass (words (d + v)) (fun u =>
                  gMain hash h dir V next ρs k (padOf key)
                    (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) b0 log
                    (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                    (cells ++ [⟨some u, some u, none⟩]))
              else
                mass (words (d + v)) (fun u =>
                  gSolo hash h dir V next ρs k
                    (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) b0 log
                    (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                    (cells ++ [if dir cells.length then ⟨none, some u, none⟩
                      else ⟨some u, none, none⟩])))
            else
              gMain hash h dir V post Tape.nil k padA padB b0 log
                  (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) cells *
                (2^(d + v) * vol d v w m r))) := by
    intro cells
    rw [compile, expIdealW]
    apply mass_congr
    intro key
    apply mass_congr
    intro masks
    by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
    · rw [ite_eq_left ans, ite_eq_left ans]
      by_cases ok :
          aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
      · rw [ite_eq_left ok, ite_eq_left ok]
        apply mass_congr
        intro u
        unfold gMain
        rw [push_shared]
      · rw [ite_eq_right ok, ite_eq_right ok]
        rfl
    · rw [ite_eq_right ans, ite_eq_right ans, leaf_ideal hash _ k padA padB]
      rfl
  rw [cellsSum_congr conc S unfoldL, cellsSum_mass]
  apply mass_congr
  intro key
  rw [cellsSum_mass]
  apply mass_congr
  intro masks
  exact cells_branch fs dir S _ _ _ _ _ _

/-- A single round in the comparison world after summation over the values of the pieces. -/
theorem cells_round_solo {Sym : Type} {conc : Sym → List (Cell d v)} (fs : Fresh Sym conc)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : State d v w c m → Bool) {r : Nat} (A : CAttack ((d + v) + w) c m w)
    (post : CView ((d + v) + w) c m w → Plan d v w c m 0)
    (next : CView ((d + v) + w) c m w → Plan d v w c m r)
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w)
    (S : List Sym) (b0 : Bool) (log : List (Event d v w c m)) :
    cellsSum conc S (fun cells => expSoloIdealW hash (.cons ρ ρs)
      (compile h dir V ⟨cells, b0, log⟩ (.round A post next)) k padB) =
    if soloAccepts hash A k padB = true then
      roundSize ((d + v) + w) m *
        cellsSum conc (S ++ [fs.ex (dir S.length)]) (gSolo hash h dir V next ρs k
          (padOf (soloKey A)) b0 log (soloView A true))
    else
      cellsSum conc S (gMain hash h dir V post Tape.nil k padB padB b0 log
        (soloView A false)) * vol d v w m (r+1) := by
  have unfoldL : ∀ cells : List (Cell d v),
      expSoloIdealW hash (.cons ρ ρs)
          (compile h dir V ⟨cells, b0, log⟩ (.round A post next)) k padB =
        if soloAccepts hash A k padB = true then
          roundSize ((d + v) + w) m * mass (words (d + v)) (fun u =>
            gSolo hash h dir V next ρs k (padOf (soloKey A)) b0 log (soloView A true)
              (cells ++ [if dir cells.length then ⟨none, some u, none⟩
                else ⟨some u, none, none⟩]))
        else
          gMain hash h dir V post Tape.nil k padB padB b0 log (soloView A false) cells *
            vol d v w m (r+1) := by
    intro cells
    rw [compile, expSoloIdealW]
    by_cases acc : soloAccepts hash A k padB = true
    · rw [ite_eq_left acc, ite_eq_left acc]
      rfl
    · rw [ite_eq_right acc, ite_eq_right acc, leaf_ideal hash _ k padB padB]
      rfl
  rw [cellsSum_congr conc S unfoldL]
  by_cases acc : soloAccepts hash A k padB = true
  · rw [ite_eq_left acc,
      cellsSum_len conc S (fun cells hl => by rw [ite_eq_left acc, hl]),
      cellsSum_scale_left, cellsSum_snoc]
    exact congrArg _ (cellsSum_congr conc S (fun cells =>
      fs.extra (dir S.length) (fun cell =>
        gSolo hash h dir V next ρs k (padOf (soloKey A)) b0 log (soloView A true)
          (cells ++ [cell]))))
  · rw [ite_eq_right acc, cellsSum_congr conc S (fun cells => by rw [ite_eq_right acc]),
      cellsSum_scale]

end IdealRounds

/-! ## Authenticity of data on an ideal key: rounds and the total -/

section AuthRounds

variable {KD K : Type} {d v w c m : Nat}

/-- The symbol of Bob's extra piece: Bob is the receiver under it or the sender. -/
def extraSym (toBob : Bool) : ASym d v := if toBob then .rcvOnly else .sndOnly

/-- The symbols of new pieces for counting forgeries. -/
def afresh (h : BitVec d → BitVec v) : Fresh (ASym d v) (aconc h) where
  fr := .fresh
  ex := extraSym
  shared := fun G => (mass_map _ _ G).symm
  extra := fun b G => by
    cases b with
    | true => exact (mass_map _ _ G).symm
    | false => exact (mass_map _ _ G).symm

theorem live_snoc (S : List (ASym d v)) (c0 : ASym d v) :
    live (S ++ [c0]) = live S + liveOne c0 := by
  rw [live_append]
  rfl

theorem sizeA_snoc (S : List (ASym d v)) (c0 : ASym d v) :
    sizeA (S ++ [c0]) = sizeA S * sizeOne c0 := by
  rw [sizeA_append]
  show sizeA S * (sizeOne c0 * 1) = _
  rw [Nat.mul_one]

theorem extraSym_live (b : Bool) : liveOne (extraSym (d := d) (v := v) b) ≤ 1 := by
  cases b with
  | true => exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

theorem extraSym_size (b : Bool) : sizeOne (extraSym (d := d) (v := v) b) = 2^(d + v) := by
  cases b <;> rfl

private theorem swap3 {A B C : Type} (as : List A) (bs : List B) (cs : List C)
    (f : A → B → C → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun x => f a b x))) =
      mass bs (fun b => mass cs (fun x => mass as (fun a => f a b x))) := by
  refine Eq.trans (mass_swap as bs _) ?_
  exact mass_congr _ (fun b => mass_swap as cs _)

private theorem round_main (hash : K → BitVec ((d + v) + w) → BitVec w) {bound : Nat}
    {dkeys : List KD} {dhash : KD → BitVec d → BitVec v} (dir : Nat → Bool) {r : Nat}
    (A : CAttack ((d + v) + w) c m w)
    (post : CView ((d + v) + w) c m w → Plan d v w c m 0)
    (next : CView ((d + v) + w) c m w → Plan d v w c m r)
    (ihPost : ∀ (cv : CView ((d + v) + w) c m w) (k : K) (padA padB : BitVec w),
      AuthInv dkeys dhash dir bound (fun t => expIdealW hash .nil t k padA padB) (post cv))
    (ihMain : ∀ (cv : CView ((d + v) + w) c m w) (ρs : Tape (Coin c m) r) (k : K)
      (padA padB : BitVec w),
      AuthInv dkeys dhash dir bound (fun t => expIdealW hash ρs t k padA padB) (next cv))
    (ihSolo : ∀ (cv : CView ((d + v) + w) c m w) (ρs : Tape (Coin c m) r) (k : K)
      (padB : BitVec w),
      AuthInv dkeys dhash dir bound (fun t => expSoloIdealW hash ρs t k padB) (next cv))
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w) :
    AuthInv dkeys dhash dir bound (fun t => expIdealW hash (.cons ρ ρs) t k padA padB)
      (.round A post next) := by
  intro S log
  rw [mass_congr _ (fun kd => cells_round_main (afresh (dhash kd)) hash (dhash kd) dir badV
    A post next ρ ρs k padA padB S false log), swap3]
  have step : ∀ (key : BitVec ((d + v) + w)) (masks : Tape (BitVec ((d + v) + w)) m),
      mass dkeys (fun kd =>
        if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
          (if aliceOk A ρ
              (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
            cellsSum (aconc (dhash kd)) (S ++ [(afresh (dhash kd)).fr])
              (gMain hash (dhash kd) dir badV next ρs k (padOf key)
                (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) false log
                (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
          else
            cellsSum (aconc (dhash kd)) (S ++ [(afresh (dhash kd)).ex (dir S.length)])
              (gSolo hash (dhash kd) dir badV next ρs k
                (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) false log
                (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))))
        else
          cellsSum (aconc (dhash kd)) S
              (gMain hash (dhash kd) dir badV post Tape.nil k padA padB false log
                (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) *
            (2^(d + v) * vol d v w m r)) ≤
      (live S + (r + 1)) * bound * (sizeA S * (2^(d + v) * vol d v w m r)) := by
    intro key masks
    by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
    · by_cases ok :
          aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
      · rw [mass_congr _ (fun kd => by rw [ite_eq_left ans, ite_eq_left ok])]
        refine Nat.le_trans (ihMain _ ρs k _ _ (S ++ [ASym.fresh]) _) (Nat.le_of_eq ?_)
        rw [live_snoc, sizeA_snoc]
        show (live S + 1 + r) * bound * (sizeA S * 2^(d + v) * vol d v w m r) = _
        have n1 : live S + 1 + r = live S + (r + 1) := by omega
        rw [n1, Nat.mul_assoc (sizeA S)]
      · rw [mass_congr _ (fun kd => by rw [ite_eq_left ans, ite_eq_right ok])]
        refine Nat.le_trans (ihSolo _ ρs k _ (S ++ [extraSym (dir S.length)]) _) ?_
        rw [live_snoc, sizeA_snoc, extraSym_size, Nat.mul_assoc (sizeA S)]
        have le1 := extraSym_live (d := d) (v := v) (dir S.length)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [mass_congr _ (fun kd => by rw [ite_eq_right ans]), mass_scale]
      have hp := ihPost
        (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) k padA padB S
        (.inl (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) :: log)
      have v0 : vol d v w m 0 = 1 := rfl
      rw [v0, Nat.mul_one, Nat.add_zero] at hp
      calc _ ≤ live S * bound * sizeA S * (2^(d + v) * vol d v w m r) :=
            Nat.mul_le_mul_right _ hp
        _ ≤ (live S + (r + 1)) * bound * sizeA S * (2^(d + v) * vol d v w m r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.le_add_right _ _)))
        _ = _ := Nat.mul_assoc _ _ _
  refine Nat.le_trans (mass_mono _ (fun key => mass_mono _ (fun masks => step key masks))) ?_
  rw [mass_congr _ (fun _ => mass_const _ _), mass_const, WC.words_length, WC.tapes_length,
    WC.words_length, ← vol_succ]
  refine Nat.le_of_eq ?_
  show 2^((d + v) + w) * ((2^((d + v) + w))^m * _) = _ * _ * (_ * (roundSize ((d + v) + w) m * _))
  unfold roundSize
  ac_rfl

private theorem round_solo (hash : K → BitVec ((d + v) + w) → BitVec w) {bound : Nat}
    {dkeys : List KD} {dhash : KD → BitVec d → BitVec v} (dir : Nat → Bool) {r : Nat}
    (A : CAttack ((d + v) + w) c m w)
    (post : CView ((d + v) + w) c m w → Plan d v w c m 0)
    (next : CView ((d + v) + w) c m w → Plan d v w c m r)
    (ihPost : ∀ (cv : CView ((d + v) + w) c m w) (k : K) (padA padB : BitVec w),
      AuthInv dkeys dhash dir bound (fun t => expIdealW hash .nil t k padA padB) (post cv))
    (ihSolo : ∀ (cv : CView ((d + v) + w) c m w) (ρs : Tape (Coin c m) r) (k : K)
      (padB : BitVec w),
      AuthInv dkeys dhash dir bound (fun t => expSoloIdealW hash ρs t k padB) (next cv))
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w) :
    AuthInv dkeys dhash dir bound (fun t => expSoloIdealW hash (.cons ρ ρs) t k padB)
      (.round A post next) := by
  intro S log
  rw [mass_congr _ (fun kd => cells_round_solo (afresh (dhash kd)) hash (dhash kd) dir badV
    A post next ρ ρs k padB S false log)]
  by_cases acc : soloAccepts hash A k padB = true
  · rw [mass_congr _ (fun kd => by rw [ite_eq_left acc]), mass_scale_left]
    refine Nat.le_trans (Nat.mul_le_mul_left _
      (ihSolo _ ρs k _ (S ++ [extraSym (dir S.length)]) _)) ?_
    rw [live_snoc, sizeA_snoc, extraSym_size, ← vol_succ]
    have le1 := extraSym_live (d := d) (v := v) (dir S.length)
    have mono : (live S + liveOne (extraSym (d := d) (v := v) (dir S.length)) + r) * bound *
          (sizeA S * 2^(d + v) * vol d v w m r) ≤
        (live S + (r + 1)) * bound * (sizeA S * 2^(d + v) * vol d v w m r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    refine Nat.le_trans (Nat.mul_le_mul_left _ mono) (Nat.le_of_eq ?_)
    ac_rfl
  · rw [mass_congr _ (fun kd => by rw [ite_eq_right acc]), mass_scale]
    have hp := ihPost (soloView A false) k padB padB S (.inl (soloView A false) :: log)
    have v0 : vol d v w m 0 = 1 := rfl
    rw [v0, Nat.mul_one, Nat.add_zero] at hp
    calc _ ≤ live S * bound * sizeA S * vol d v w m (r+1) :=
          Nat.mul_le_mul_right _ hp
      _ ≤ (live S + (r + 1)) * bound * sizeA S * vol d v w m (r+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.le_add_right _ _)))
      _ = _ := Nat.mul_assoc _ _ _

/-- Authenticity of data on an ideal key when packets are lost, repeated and arrive in any order.
The hash key of the data tag is uniform on `dkeys`, the family is AXU with a parameter `bound` not
less than the fraction `1 / 2^v`; fresh pieces are uniform and independent, shared ones are the same
for both parties. Then for any strategy, for any randomness of the confirmations, any round hash key
and any masks of the parties, a forgery occurs in at most the fraction `(live S + r) · bound /
dkeys.length` of the variants: `live S` counts the pieces under which a forgery is still possible,
`r` the remaining rounds. This holds for ordinary rounds as well as for single rounds. -/
theorem auth_inv (hash : K → BitVec ((d + v) + w) → BitVec w) {bound : Nat} {dkeys : List KD}
    {dhash : KD → BitVec d → BitVec v} (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) :
    ∀ {r : Nat} (plan : Plan d v w c m r),
      (∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
        AuthInv dkeys dhash dir bound (fun t => expIdealW hash ρs t k padA padB) plan) ∧
      (∀ (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w),
        AuthInv dkeys dhash dir bound (fun t => expSoloIdealW hash ρs t k padB) plan) := by
  intro r plan
  induction plan with
  | done =>
    constructor
    · intro ρs k padA padB S log
      cases ρs
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
      have z : ∀ kd : KD, cellsSum (aconc (dhash kd)) S (fun cells =>
          expIdealW hash Tape.nil
            (compile (dhash kd) dir badV ⟨cells, false, log⟩ Plan.done) k padA padB) = 0 := by
        intro kd
        refine Eq.trans (cellsSum_congr (G := fun _ => 0) _ S (fun cells => ?_)) ?_
        · rfl
        · rw [cellsSum_const, Nat.mul_zero]
      exact (mass_congr _ z).trans (by rw [mass_const, Nat.mul_zero])
    · intro ρs k padB S log
      cases ρs
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
      have z : ∀ kd : KD, cellsSum (aconc (dhash kd)) S (fun cells =>
          expSoloIdealW hash Tape.nil
            (compile (dhash kd) dir badV ⟨cells, false, log⟩ Plan.done) k padB) = 0 := by
        intro kd
        refine Eq.trans (cellsSum_congr (G := fun _ => 0) _ S (fun cells => ?_)) ?_
        · rfl
        · rw [cellsSum_const, Nat.mul_zero]
      exact (mass_congr _ z).trans (by rw [mass_const, Nat.mul_zero])
  | send n x next ih =>
    constructor
    · intro ρs k padA padB
      exact send_auth dir _ n x next (fun p => (ih p).1 ρs k padA padB)
    · intro ρs k padB
      exact send_auth dir _ n x next (fun p => (ih p).2 ρs k padB)
  | deliver n p next ih =>
    constructor
    · intro ρs k padA padB
      exact check_auth axu big dir _ (fun t => expIdealW_le hash t ρs k padA padB) n p next
        (fun ok => (ih ok).1 ρs k padA padB)
    · intro ρs k padB
      exact check_auth axu big dir _ (fun t => expSoloIdealW_le hash t ρs k padB) n p next
        (fun ok => (ih ok).2 ρs k padB)
  | round A post next ihPost ihNext =>
    constructor
    · intro ρs k padA padB
      cases ρs with
      | cons ρ ρs =>
        exact round_main hash dir A post next
          (fun cv k padA padB => (ihPost cv).1 .nil k padA padB)
          (fun cv ρs k padA padB => (ihNext cv).1 ρs k padA padB)
          (fun cv ρs k padB => (ihNext cv).2 ρs k padB) ρ ρs k padA padB
    · intro ρs k padB
      cases ρs with
      | cons ρ ρs =>
        exact round_solo hash dir A post next
          (fun cv k padA padB => (ihPost cv).1 .nil k padA padB)
          (fun cv ρs k padB => (ihNext cv).2 ρs k padB) ρ ρs k padB

end AuthRounds

/-! ## Secrecy of data on an ideal key: piece symbols and steps -/

section SecCells

variable {d v : Nat}

/-- A step by index for a step whose result the function is taken from. -/
theorem modifyAt_map {α β γ : Type} (f : α → β × α) (dflt : β) (g : β → γ) :
    ∀ (n : Nat) (l : List α),
      modifyAt (fun a => (g (f a).1, (f a).2)) (g dflt) n l =
        (g (modifyAt f dflt n l).1, (modifyAt f dflt n l).2)
  | n, [] => by cases n <;> rfl
  | 0, _ :: _ => rfl
  | n+1, a :: as => by
    show ((modifyAt (fun a => (g (f a).1, (f a).2)) (g dflt) n as).1,
      a :: (modifyAt (fun a => (g (f a).1, (f a).2)) (g dflt) n as).2) = _
    rw [modifyAt_map f dflt g n as]
    rfl

/-- The symbol of a piece in the comparison world, for secrecy. `fresh` is a shared piece that
nobody has used. `rcvAny` and `sndAny` are Bob's extra piece, under which he is the receiver or the
sender. `sent x p` means the sender sealed `x` into the packet `p` and the receiver has not yet
checked. `sndPad b` means the receiver has burned its piece, and the sender holds a piece with tag
mask `b`. `dead` is a piece that no longer affects anything. -/
inductive ZSym (d v : Nat) where
  | fresh : ZSym d v
  | rcvAny : ZSym d v
  | sndAny : ZSym d v
  | sent (x : BitVec d) (p : Packet d v) : ZSym d v
  | sndPad (b : BitVec v) : ZSym d v
  | dead (msg : Option (BitVec d)) : ZSym d v

/-- The values of a piece with the given symbol. -/
def zconc (h : BitVec d → BitVec v) : ZSym d v → List (Cell d v)
  | .fresh => (words (d + v)).map fun u => ⟨some u, some u, none⟩
  | .rcvAny => (words (d + v)).map fun u => ⟨none, some u, none⟩
  | .sndAny => (words (d + v)).map fun u => ⟨some u, none, none⟩
  | .sent x p => [⟨none, some (keyOf h x p), some x⟩]
  | .sndPad b => (words d).map fun o => ⟨some (joinKey o b), none, none⟩
  | .dead msg => [⟨none, none, msg⟩]

/-- The same symbol if all messages are replaced by zeros. -/
def blankSym : ZSym d v → ZSym d v
  | .sent _ p => .sent 0 p
  | .dead msg => .dead (msg.map fun _ => 0)
  | c => c

/-- The outcomes of the step "send": the packet seen and the new symbol of the piece. -/
def zsend (h : BitVec d → BitVec v) (x : BitVec d) : ZSym d v → List (Packet d v × ZSym d v)
  | .fresh => (pairs (words d) (words v)).map fun p => (p, .sent x p)
  | .sndAny => (pairs (words d) (words v)).map fun p => (p, .dead (some x))
  | .sndPad b => (words d).map fun ct => ((ct, tag h b ct), .dead (some x))
  | c => [((0, 0), c)]

/-- The outcomes of the step "deliver": the receiver's answer and the new symbol of the piece. -/
def zcheck (h : BitVec d → BitVec v) (p : Packet d v) : ZSym d v → List (Bool × ZSym d v)
  | .fresh => (words v).map fun b => (decide (tag h b p.1 = p.2), .sndPad b)
  | .rcvAny => (words (d + v)).map fun u => (verify h u p, .dead none)
  | .sent x q => [(decide (tag h (h q.1 ^^^ q.2) p.1 = p.2), .dead (some x))]
  | c => [(false, c)]

/-- The step "send" on one piece: the sum over the values of the piece equals the sum over the
outcomes. -/
theorem zsend_cell (h : BitVec d → BitVec v) (x : BitVec d) (c : ZSym d v)
    (Ψ : Packet d v → Cell d v → Nat) :
    mass (zconc h c) (fun cell => Ψ (sendCell h x cell).1 (sendCell h x cell).2) =
      mass (zsend h x c) (fun j => mass (zconc h j.2) (fun cell => Ψ j.1 cell)) := by
  cases c with
  | fresh =>
    show mass ((words (d + v)).map _) _ = mass ((pairs (words d) (words v)).map _) _
    rw [mass_map, mass_map]
    refine Eq.trans (mass_seal h x (fun p u => Ψ p ⟨none, some u, some x⟩)) ?_
    apply mass_congr
    intro p
    exact (mass_single _ _).symm
  | sndAny =>
    show mass ((words (d + v)).map _) _ = mass ((pairs (words d) (words v)).map _) _
    rw [mass_map, mass_map]
    refine Eq.trans (mass_seal h x (fun p _ => Ψ p ⟨none, none, some x⟩)) ?_
    apply mass_congr
    intro p
    exact (mass_single _ _).symm
  | sndPad b =>
    show mass ((words d).map _) _ = mass ((words d).map _) _
    rw [mass_map, mass_map]
    have e : ∀ o : BitVec d,
        Ψ (sendCell h x ⟨some (joinKey o b), none, none⟩).1
            (sendCell h x ⟨some (joinKey o b), none, none⟩).2 =
          (fun ct => Ψ (ct, tag h b ct) ⟨none, none, some x⟩) (x ^^^ o) := by
      intro o
      show Ψ (sealPacket h (joinKey o b) x) ⟨none, none, some x⟩ = _
      unfold sealPacket
      rw [KeyGrowth.outOf_joinKey, KeyGrowth.padOf_joinKey]
    rw [mass_congr _ e]
    refine Eq.trans (xor_mass x (fun ct => Ψ (ct, tag h b ct) ⟨none, none, some x⟩)) ?_
    apply mass_congr
    intro ct
    exact (mass_single _ _).symm
  | rcvAny =>
    show mass ((words (d + v)).map _) _ = mass [_] _
    rw [mass_single]
    show mass ((words (d + v)).map _) _ = mass ((words (d + v)).map _) _
    rw [mass_map, mass_map]
    rfl
  | sent y q =>
    show mass [_] _ = mass [_] _
    rw [mass_single, mass_single]
    exact (mass_single _ _).symm
  | dead msg =>
    show mass [_] _ = mass [_] _
    rw [mass_single, mass_single]
    exact (mass_single _ _).symm

/-- The receiver's answer under a piece with a sent packet depends only on the tag mask. -/
theorem verify_keyOf (h : BitVec d → BitVec v) (x : BitVec d) (q p : Packet d v) :
    verify h (keyOf h x q) p = decide (tag h (h q.1 ^^^ q.2) p.1 = p.2) := by
  unfold verify keyOf
  rw [KeyGrowth.padOf_joinKey]

/-- The step "deliver" on one piece: the sum over the values of the piece equals the sum over the
outcomes. -/
theorem zcheck_cell (h : BitVec d → BitVec v) (p : Packet d v) (c : ZSym d v)
    (Ψ : Bool → Cell d v → Nat) :
    mass (zconc h c) (fun cell => Ψ (checkCell h p cell).1.1 (checkCell h p cell).2) =
      mass (zcheck h p c) (fun j => mass (zconc h j.2) (fun cell => Ψ j.1 cell)) := by
  cases c with
  | fresh =>
    show mass ((words (d + v)).map _) _ = mass ((words v).map _) _
    rw [mass_map, mass_map]
    refine Eq.trans (KeyGrowth.mass_split (fun u => Ψ (verify h u p) ⟨some u, none, none⟩)) ?_
    rw [mass_swap]
    apply mass_congr
    intro b
    show _ = mass ((words d).map _) _
    rw [mass_map]
    apply mass_congr
    intro o
    unfold verify
    rw [KeyGrowth.padOf_joinKey]
  | rcvAny =>
    show mass ((words (d + v)).map _) _ = mass ((words (d + v)).map _) _
    rw [mass_map, mass_map]
    apply mass_congr
    intro u
    exact (mass_single _ _).symm
  | sent x q =>
    show mass [_] _ = mass [_] _
    rw [mass_single, mass_single]
    refine Eq.trans ?_ (mass_single _ _).symm
    show Ψ (verify h (keyOf h x q) p) ⟨none, none, some x⟩ = _
    rw [verify_keyOf]
  | sndAny =>
    show mass ((words (d + v)).map _) _ = mass [_] _
    rw [mass_single]
    show mass ((words (d + v)).map _) _ = mass ((words (d + v)).map _) _
    rw [mass_map, mass_map]
    rfl
  | sndPad b =>
    show mass ((words d).map _) _ = mass [_] _
    rw [mass_single]
    show mass ((words d).map _) _ = mass ((words d).map _) _
    rw [mass_map, mass_map]
    rfl
  | dead msg =>
    show mass [_] _ = mass [_] _
    rw [mass_single, mass_single]
    exact (mass_single _ _).symm

/-- The outcomes of the step "send" do not depend on the message. -/
theorem zsend_blank (h : BitVec d → BitVec v) (x : BitVec d) (c : ZSym d v) :
    zsend h 0 (blankSym c) = (zsend h x c).map (fun j => (j.1, blankSym j.2)) := by
  cases c with
  | fresh =>
    show (pairs (words d) (words v)).map _ = ((pairs (words d) (words v)).map _).map _
    rw [List.map_map]
    rfl
  | sndAny =>
    show (pairs (words d) (words v)).map _ = ((pairs (words d) (words v)).map _).map _
    rw [List.map_map]
    rfl
  | sndPad b =>
    show (words d).map _ = ((words d).map _).map _
    rw [List.map_map]
    rfl
  | rcvAny => rfl
  | sent y q => rfl
  | dead msg => rfl

/-- The outcomes of the step "deliver" do not depend on the messages. -/
theorem zcheck_blank (h : BitVec d → BitVec v) (p : Packet d v) (c : ZSym d v) :
    zcheck h p (blankSym c) = (zcheck h p c).map (fun j => (j.1, blankSym j.2)) := by
  cases c with
  | fresh =>
    show (words v).map _ = ((words v).map _).map _
    rw [List.map_map]
    rfl
  | rcvAny =>
    show (words (d + v)).map _ = ((words (d + v)).map _).map _
    rw [List.map_map]
    rfl
  | sent x q => rfl
  | sndAny => rfl
  | sndPad b => rfl
  | dead msg => rfl

end SecCells

section Secrecy

variable {K : Type} {d v w c m : Nat}

/-- A step on the piece with number `n` equal to the length of the head of the list. -/
theorem cellsSum_step_at {S C β ι : Type} (conc : S → List C) (f : C → β × C) (dflt : β)
    (pre : List S) (c0 : S) (post : List S) (J : List ι) (c' : ι → S) (obs : ι → β)
    (cell_eq : ∀ Ψ : β → C → Nat,
      mass (conc c0) (fun cell => Ψ (f cell).1 (f cell).2) =
        mass J (fun j => mass (conc (c' j)) (fun cell => Ψ (obs j) cell)))
    (F : β → List C → Nat) (n : Nat) (hn : pre.length = n) :
    cellsSum conc (pre ++ c0 :: post)
        (fun cells => F (modifyAt f dflt n cells).1 (modifyAt f dflt n cells).2) =
      mass J (fun j => cellsSum conc (pre ++ c' j :: post) (F (obs j))) := by
  subst hn
  exact cellsSum_step conc f dflt pre c0 post J c' obs cell_eq F

/-- If the verdict is passed on the log alone, the game does not depend on the forgery flag. -/
theorem compile_bad (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) : ∀ {r : Nat} (plan : Plan d v w c m r)
      (cells : List (Cell d v)) (b₁ b₂ : Bool) (log : List (Event d v w c m)),
      compile h dir (logV T) ⟨cells, b₁, log⟩ plan =
        compile h dir (logV T) ⟨cells, b₂, log⟩ plan := by
  intro r plan
  induction plan with
  | done =>
    intro cells b₁ b₂ log
    rfl
  | send n x next ih =>
    intro cells b₁ b₂ log
    rw [compile, compile]
    exact ih _ _ _ _ _
  | deliver n p next ih =>
    intro cells b₁ b₂ log
    rw [compile, compile]
    exact ih _ _ _ _ _
  | round A post next ihPost ihNext =>
    intro cells b₁ b₂ log
    rw [compile, compile]
    congr 1
    · funext cv
      exact congrArg verdictOf (ihPost cv cells b₁ b₂ (.inl cv :: log))
    · funext cv oa ob
      exact ihNext cv _ b₁ b₂ (.inl cv :: log)

theorem zconc_blank_length (h : BitVec d → BitVec v) (c0 : ZSym d v) :
    (zconc h (blankSym c0)).length = (zconc h c0).length := by
  cases c0 <;> rfl

theorem cellsSize_blank (h : BitVec d → BitVec v) : ∀ (S : List (ZSym d v)),
    cellsSize (zconc h) (S.map blankSym) = cellsSize (zconc h) S
  | [] => rfl
  | c0 :: S => by
    show (zconc h (blankSym c0)).length * cellsSize (zconc h) (S.map blankSym) =
      (zconc h c0).length * cellsSize (zconc h) S
    rw [zconc_blank_length, cellsSize_blank h S]

/-- The secrecy statement on an ideal key for one strategy and one way of counting: the number of
variants in which a test on the log fires does not change if all messages are replaced by zeros. The
tag hash function is arbitrary and may be known to the adversary. -/
def SecInv (h : BitVec d → BitVec v) (dir : Nat → Bool) (T : List (Event d v w c m) → Bool)
    {r : Nat} (ev : CExp (d + v) w c m r → Nat) (plan : Plan d v w c m r) : Prop :=
  ∀ (S : List (ZSym d v)) (log : List (Event d v w c m)),
    cellsSum (zconc h) S (fun cells =>
      ev (compile h dir (logV T) ⟨cells, false, log⟩ plan)) =
    cellsSum (zconc h) (S.map blankSym) (fun cells =>
      ev (compile h dir (logV T) ⟨cells, false, log⟩ plan.blank))

private def zAfterSend (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (nx : Packet d v → Plan d v w c m r) (n : Nat) (log : List (Event d v w c m))
    (p : Packet d v) (cells : List (Cell d v)) : Nat :=
  ev (compile h dir (logV T) ⟨cells, false, .inr (.sent n p) :: log⟩ (nx p))

private def zAfterCheck (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (nx : Bool → Plan d v w c m r) (n : Nat) (p : Packet d v) (log : List (Event d v w c m))
    (ok : Bool) (cells : List (Cell d v)) : Nat :=
  ev (compile h dir (logV T) ⟨cells, false, .inr (.checked n p ok) :: log⟩ (nx ok))

/-- The step "send" on an ideal key: the adversary's observations do not depend on the message. -/
theorem send_sec (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (n : Nat) (x : BitVec d) (next : Packet d v → Plan d v w c m r)
    (ih : ∀ p, SecInv h dir T ev (next p)) :
    SecInv h dir T ev (.send n x next) := by
  intro S log
  have unfoldX : ∀ (y : BitVec d) (nx : Packet d v → Plan d v w c m r)
      (cells : List (Cell d v)),
      ev (compile h dir (logV T) ⟨cells, false, log⟩ (.send n y nx)) =
        zAfterSend h dir T ev nx n log
          (modifyAt (sendCell h y) (0, 0) n cells).1
          (modifyAt (sendCell h y) (0, 0) n cells).2 := by
    intro y nx cells
    rw [compile]
    rfl
  show cellsSum (zconc h) S (fun cells =>
      ev (compile h dir (logV T) ⟨cells, false, log⟩ (.send n x next))) =
    cellsSum (zconc h) (S.map blankSym) (fun cells =>
      ev (compile h dir (logV T) ⟨cells, false, log⟩
        (.send n 0 (fun p => (next p).blank))))
  rw [cellsSum_congr _ S (unfoldX x next),
    cellsSum_congr _ (S.map blankSym) (unfoldX 0 (fun p => (next p).blank))]
  by_cases hn : n < S.length
  · obtain ⟨pre, c0, post, e, len⟩ := split_at S n hn
    subst e
    rw [List.map_append, List.map_cons,
      cellsSum_step_at (zconc h) (sendCell h x) (0, 0) pre c0 post (zsend h x c0)
        Prod.snd Prod.fst (zsend_cell h x c0) _ n len,
      cellsSum_step_at (zconc h) (sendCell h 0) (0, 0) (pre.map blankSym) (blankSym c0)
        (post.map blankSym) (zsend h 0 (blankSym c0)) Prod.snd Prod.fst
        (zsend_cell h 0 (blankSym c0)) _ n ((List.length_map _).trans len),
      zsend_blank h x c0, mass_map]
    apply mass_congr
    intro j
    have hih := ih j.1 (pre ++ j.2 :: post) (.inr (.sent n j.1) :: log)
    rw [List.map_append, List.map_cons] at hih
    exact hih
  · have ge : S.length ≤ n := Nat.le_of_not_lt hn
    rw [cellsSum_len _ S (fun cells hl => by
        rw [modifyAt_ge _ _ n cells (by rw [hl]; exact ge)]),
      cellsSum_len _ (S.map blankSym) (fun cells hl => by
        rw [modifyAt_ge _ _ n cells (by rw [hl, List.length_map]; exact ge)])]
    exact ih (0, 0) S (.inr (.sent n (0, 0)) :: log)

/-- The step "deliver" on an ideal key: the receiver's answer does not depend on the messages. -/
theorem check_sec (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (n : Nat) (p : Packet d v) (next : Bool → Plan d v w c m r)
    (ih : ∀ ok, SecInv h dir T ev (next ok)) :
    SecInv h dir T ev (.deliver n p next) := by
  intro S log
  have unfoldC : ∀ (nx : Bool → Plan d v w c m r) (cells : List (Cell d v)),
      ev (compile h dir (logV T) ⟨cells, false, log⟩ (.deliver n p nx)) =
        zAfterCheck h dir T ev nx n p log
          (modifyAt (fun a => (Prod.fst (checkCell h p a).1, (checkCell h p a).2))
            (Prod.fst (false, false)) n cells).1
          (modifyAt (fun a => (Prod.fst (checkCell h p a).1, (checkCell h p a).2))
            (Prod.fst (false, false)) n cells).2 := by
    intro nx cells
    rw [compile, modifyAt_map (checkCell h p) (false, false) Prod.fst n cells]
    exact congrArg ev (compile_bad h dir T _ _ _ false _)
  show cellsSum (zconc h) S (fun cells =>
      ev (compile h dir (logV T) ⟨cells, false, log⟩ (.deliver n p next))) =
    cellsSum (zconc h) (S.map blankSym) (fun cells =>
      ev (compile h dir (logV T) ⟨cells, false, log⟩
        (.deliver n p (fun ok => (next ok).blank))))
  rw [cellsSum_congr _ S (unfoldC next),
    cellsSum_congr _ (S.map blankSym) (unfoldC (fun ok => (next ok).blank))]
  by_cases hn : n < S.length
  · obtain ⟨pre, c0, post, e, len⟩ := split_at S n hn
    subst e
    rw [List.map_append, List.map_cons,
      cellsSum_step_at (zconc h)
        (fun a => (Prod.fst (checkCell h p a).1, (checkCell h p a).2))
        (Prod.fst (false, false)) pre c0 post (zcheck h p c0)
        Prod.snd Prod.fst (zcheck_cell h p c0) _ n len,
      cellsSum_step_at (zconc h)
        (fun a => (Prod.fst (checkCell h p a).1, (checkCell h p a).2))
        (Prod.fst (false, false)) (pre.map blankSym) (blankSym c0)
        (post.map blankSym) (zcheck h p (blankSym c0)) Prod.snd Prod.fst
        (zcheck_cell h p (blankSym c0)) _ n ((List.length_map _).trans len),
      zcheck_blank h p c0, mass_map]
    apply mass_congr
    intro j
    have hih := ih j.1 (pre ++ j.2 :: post) (.inr (.checked n p j.1) :: log)
    rw [List.map_append, List.map_cons] at hih
    exact hih
  · have ge : S.length ≤ n := Nat.le_of_not_lt hn
    rw [cellsSum_len _ S (fun cells hl => by
        rw [modifyAt_ge _ _ n cells (by rw [hl]; exact ge)]),
      cellsSum_len _ (S.map blankSym) (fun cells hl => by
        rw [modifyAt_ge _ _ n cells (by rw [hl, List.length_map]; exact ge)])]
    exact ih false S (.inr (.checked n p false) :: log)

/-- The symbol of Bob's extra piece: Bob is the receiver under it or the sender. -/
def zextra (toBob : Bool) : ZSym d v := if toBob then .rcvAny else .sndAny

/-- The symbols of new pieces for secrecy. -/
def zfresh (h : BitVec d → BitVec v) : Fresh (ZSym d v) (zconc h) where
  fr := .fresh
  ex := zextra
  shared := fun G => (mass_map _ _ G).symm
  extra := fun b G => by
    cases b with
    | true => exact (mass_map _ _ G).symm
    | false => exact (mass_map _ _ G).symm

theorem blank_zextra (b : Bool) : blankSym (zextra (d := d) (v := v) b) = zextra b := by
  cases b <;> rfl

/-- Secrecy of data on an ideal key when packets are lost, repeated and arrive in any order. Fresh
pieces are uniform and independent, shared ones are the same for both parties; the tag hash function
is arbitrary and may be known to the adversary. Then for any strategy and any test on everything
that the adversary saw (the observations of rounds, the senders' packets and the receivers'
answers), the number of variants in which the test fires does not change if all messages are
replaced by zeros. This holds for any randomness of the confirmations, any round hash key and any
masks of the parties, for ordinary rounds as well as for single rounds. -/
theorem sec_inv (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (T : List (Event d v w c m) → Bool) :
    ∀ {r : Nat} (plan : Plan d v w c m r),
      (∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
        SecInv h dir T (fun t => expIdealW hash ρs t k padA padB) plan) ∧
      (∀ (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w),
        SecInv h dir T (fun t => expSoloIdealW hash ρs t k padB) plan) := by
  intro r plan
  induction plan with
  | done =>
    constructor
    · intro ρs k padA padB S log
      show cellsSum (zconc h) S (fun _ =>
          expIdealW hash ρs (CExp.leaf (T log)) k padA padB) =
        cellsSum (zconc h) (S.map blankSym) (fun _ =>
          expIdealW hash ρs (CExp.leaf (T log)) k padA padB)
      rw [cellsSum_const, cellsSum_const, cellsSize_blank]
    · intro ρs k padB S log
      show cellsSum (zconc h) S (fun _ =>
          expSoloIdealW hash ρs (CExp.leaf (T log)) k padB) =
        cellsSum (zconc h) (S.map blankSym) (fun _ =>
          expSoloIdealW hash ρs (CExp.leaf (T log)) k padB)
      rw [cellsSum_const, cellsSum_const, cellsSize_blank]
  | send n x next ih =>
    constructor
    · intro ρs k padA padB
      exact send_sec h dir T _ n x next (fun p => (ih p).1 ρs k padA padB)
    · intro ρs k padB
      exact send_sec h dir T _ n x next (fun p => (ih p).2 ρs k padB)
  | deliver n p next ih =>
    constructor
    · intro ρs k padA padB
      exact check_sec h dir T _ n p next (fun ok => (ih ok).1 ρs k padA padB)
    · intro ρs k padB
      exact check_sec h dir T _ n p next (fun ok => (ih ok).2 ρs k padB)
  | round A post next ihPost ihNext =>
    constructor
    · intro ρs k padA padB
      cases ρs with
      | cons ρ ρs =>
        intro S log
        show cellsSum (zconc h) S (fun cells => expIdealW hash (.cons ρ ρs)
            (compile h dir (logV T) ⟨cells, false, log⟩ (.round A post next)) k padA padB) =
          cellsSum (zconc h) (S.map blankSym) (fun cells => expIdealW hash (.cons ρ ρs)
            (compile h dir (logV T) ⟨cells, false, log⟩
              (.round A (fun cv => (post cv).blank) (fun cv => (next cv).blank))) k padA padB)
        rw [cells_round_main (zfresh h), cells_round_main (zfresh h), List.length_map]
        apply mass_congr
        intro key
        apply mass_congr
        intro masks
        have hm := (ihNext
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))).1 ρs k
          (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
          (S ++ [ZSym.fresh])
          (.inl (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) :: log)
        have hs := (ihNext
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))).2 ρs k
          (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
          (S ++ [zextra (dir S.length)])
          (.inl (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) :: log)
        have hp := (ihPost
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))).1
          Tape.nil k padA padB S
          (.inl (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) :: log)
        rw [List.map_append] at hm
        rw [List.map_append, List.map_cons, List.map_nil, blank_zextra] at hs
        by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
        · by_cases ok :
              aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
          · rw [ite_eq_left ans, ite_eq_left ok, ite_eq_left ans, ite_eq_left ok]
            exact hm
          · rw [ite_eq_left ans, ite_eq_right ok, ite_eq_left ans, ite_eq_right ok]
            exact hs
        · rw [ite_eq_right ans, ite_eq_right ans]
          exact congrArg (fun t => t * _) hp
    · intro ρs k padB
      cases ρs with
      | cons ρ ρs =>
        intro S log
        show cellsSum (zconc h) S (fun cells => expSoloIdealW hash (.cons ρ ρs)
            (compile h dir (logV T) ⟨cells, false, log⟩ (.round A post next)) k padB) =
          cellsSum (zconc h) (S.map blankSym) (fun cells => expSoloIdealW hash (.cons ρ ρs)
            (compile h dir (logV T) ⟨cells, false, log⟩
              (.round A (fun cv => (post cv).blank) (fun cv => (next cv).blank))) k padB)
        rw [cells_round_solo (zfresh h), cells_round_solo (zfresh h), List.length_map]
        have hs := (ihNext (soloView A true)).2 ρs k (padOf (soloKey A))
          (S ++ [zextra (dir S.length)]) (.inl (soloView A true) :: log)
        have hp := (ihPost (soloView A false)).1 Tape.nil k padB padB S
          (.inl (soloView A false) :: log)
        rw [List.map_append, List.map_cons, List.map_nil, blank_zextra] at hs
        by_cases acc : soloAccepts hash A k padB = true
        · rw [ite_eq_left acc, ite_eq_left acc]
          exact congrArg (roundSize ((d + v) + w) m * ·) hs
        · rw [ite_eq_right acc, ite_eq_right acc]
          exact congrArg (fun t => t * _) hp

end Secrecy

/-! ## Data with losses on the grown key -/

section Real

variable {K KD : Type} {d v w c m : Nat}

private theorem sum_affine {X : Type} (xs : List X) (a b c : Nat) (F G : X → Nat)
    (h : ∀ x, a * F x ≤ b * G x + c) : a * mass xs F ≤ b * mass xs G + xs.length * c := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs c, ← mass_add]
  exact mass_mono xs h

private theorem sum_le_const {X : Type} (xs : List X) (c d : Nat) (F : X → Nat)
    (h : ∀ x, c * F x ≤ d) : c * mass xs F ≤ xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d]
  exact mass_mono xs h

private theorem swap_out {A B C D : Type} (as : List A) (bs : List B) (cs : List C)
    (ds : List D) (f : A → B → C → D → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun x => mass ds (fun y => f a b x y)))) =
      mass bs (fun b => mass cs (fun x => mass ds (fun y => mass as (fun a => f a b x y)))) := by
  refine Eq.trans (mass_swap as bs _) ?_
  exact mass_congr _ (fun b => swap3 as cs ds (fun a x y => f a b x y))

/-- The forgery counter on an ideal key in the game from the start: at most `r · bound` for each
variant of the randomness of the confirmations, the round hash key and the mask. -/
private theorem ideal_forged_sum {bound : Nat} {keys : List K} {dkeys : List KD}
    (hash : K → BitVec ((d + v) + w) → BitVec w) {dhash : KD → BitVec d → BitVec v}
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    {r : Nat} (plan : Plan d v w c m r) :
    mass dkeys (fun kd =>
        expIdealSum keys hash (compile (dhash kd) dir badV State.start plan)) ≤
      ((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r))) := by
  unfold expIdealSum
  rw [swap_out]
  have each : ∀ (ρ : Tape (Coin c m) r) (k : K) (pad : BitVec w),
      mass dkeys (fun kd => expIdealW hash ρ
        (compile (dhash kd) dir badV State.start plan) k pad pad) ≤
      r * bound * vol d v w m r := by
    intro ρ k pad
    have h := (auth_inv hash axu big dir plan).1 ρ k pad pad [] []
    have e : (live ([] : List (ASym d v)) + r) * bound *
        (sizeA ([] : List (ASym d v)) * vol d v w m r) = r * bound * vol d v w m r := by
      show (0 + r) * bound * (1 * vol d v w m r) = _
      rw [Nat.zero_add, Nat.one_mul]
    rw [e] at h
    exact h
  calc mass (tapes (coins c m) r) (fun ρ => mass keys (fun k => mass (words w) (fun pad =>
          mass dkeys (fun kd => expIdealW hash ρ
            (compile (dhash kd) dir badV State.start plan) k pad pad))))
      ≤ mass (tapes (coins c m) r) (fun _ => mass keys (fun _ => mass (words w) (fun _ =>
          r * bound * vol d v w m r))) :=
        mass_mono _ (fun ρ => mass_mono _ (fun k => mass_mono _ (fun pad => each ρ k pad)))
    _ = ((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r))) := by
        rw [mass_congr _ (fun _ => (mass_congr _ (fun _ => mass_const _ _)).trans
          (mass_const _ _)), mass_const, WC.tapes_length, WC.words_length]

/-- Authenticity of data when data packets are lost, repeated, arrive in any order and under any
number. Model: a session with confirmation from `Confirmation.lean`; the adversary replaces Bob's
answer arbitrarily and in each round reads not all channels. A data packet carries the number of a
piece; the sender under a piece is determined by its number (`dir`), and data go in both directions.
The adversary orders the sender to seal any message with any of its unused pieces, brings the
receiver any packet under any number, at any moment between rounds and any number of times, sees the
answers, and chooses the next steps and the attacks on rounds by all of this. There are no data
steps in the middle of a round: this is fixed by the type of the strategy. The receiver checks one
packet under each of its pieces and does not use the piece after the check. The hash key of the data
tag is uniform on `dkeys`, the family is AXU with a parameter `bound` not less than the fraction `1
/ 2^v`. A forgery is the receiver accepting a packet under a piece with which the sender sealed
nothing, or sealed a different text. The fraction of variants with at least one forgery is at most
`r · bound / dkeys.length + 4r · (1 / 2^(d+v+w) + 1 / 2^w)`. The total number of variants is
`dkeys.length · keys.length · 2^w · (coins.length · roundSize)^r`. This is a bound for the game
`compile`. The game coincides with the protocol in the variants without a false acknowledgment; the
variants in which Alice continued after a round rejected by Bob are counted as bad in full in
`loss_total_bound`. -/
theorem loss_forgery_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) {r : Nat}
    (plan : Plan d v w c m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd =>
          expSum keys hash (compile (dhash kd) dir badV State.start plan)) ≤
      (keys.length * 2^((d + v) + w))^r *
          (((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r)))) +
        dkeys.length * (((coins c m).length)^r * slack keys share (d + v) w m r) := by
  have summed := sum_affine dkeys _ _ _ _ _ (fun kd =>
    exp_upper xu (compile (dhash kd) dir badV State.start plan)
      (compile_incomplete (dhash kd) dir badV plan State.start incomplete))
  exact Nat.le_trans summed (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (ideal_forged_sum hash axu big dir plan)) _)

/-- On an ideal key a test on the log does not distinguish two strategies that differ only in their
messages. -/
private theorem ideal_same (keys : List K) (hash : K → BitVec ((d + v) + w) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (T : List (Event d v w c m) → Bool) {r : Nat}
    (plan0 plan1 : Plan d v w c m r) (same : plan0.blank = plan1.blank) :
    expIdealSum keys hash (compile h dir (logV T) State.start plan0) =
      expIdealSum keys hash (compile h dir (logV T) State.start plan1) := by
  unfold expIdealSum
  apply mass_congr
  intro ρ
  apply mass_congr
  intro k
  apply mass_congr
  intro pad
  have h0 : expIdealW hash ρ (compile h dir (logV T) State.start plan0) k pad pad =
      expIdealW hash ρ (compile h dir (logV T) State.start plan0.blank) k pad pad :=
    (sec_inv hash h dir T plan0).1 ρ k pad pad [] []
  have h1 : expIdealW hash ρ (compile h dir (logV T) State.start plan1) k pad pad =
      expIdealW hash ρ (compile h dir (logV T) State.start plan1.blank) k pad pad :=
    (sec_inv hash h dir T plan1).1 ρ k pad pad [] []
  rw [same] at h0
  exact h0.trans h1.symm

/-- Secrecy of data when data packets are lost, repeated, arrive in any order and under any number.
The model is the same as in `loss_forgery_bound`; nothing is required of the data tag hash. Two
strategies differ only in their messages. The test is given everything that the adversary saw: the
observations of rounds, the senders' packets and the receivers' answers, in order of appearance. It
fires on the first strategy at most as often as on the second, with a tolerance of `8r · (1 /
2^(d+v+w) + 1 / 2^w)` as a fraction. This is a bound for the game `compile`; the variants with a
false acknowledgment, which the game does not describe as the protocol, are accounted for in
`loss_total_secrecy`. -/
theorem loss_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) (dir : Nat → Bool) {r : Nat}
    (plan0 plan1 : Plan d v w c m r) (inc0 : plan0.Incomplete) (inc1 : plan1.Incomplete)
    (same : plan0.blank = plan1.blank) (T : List (Event d v w c m) → Bool) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd =>
          expSum keys hash (compile (dhash kd) dir (logV T) State.start plan0)) ≤
      (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          mass dkeys (fun kd =>
            expSum keys hash (compile (dhash kd) dir (logV T) State.start plan1)) +
        dkeys.length * (2 * (((coins c m).length)^r * slack keys share (d + v) w m r)) := by
  apply sum_affine
  intro kd
  have up := exp_upper xu (compile (dhash kd) dir (logV T) State.start plan0)
    (compile_incomplete (dhash kd) dir (logV T) plan0 State.start inc0)
  have low := exp_lower xu (compile (dhash kd) dir (logV T) State.start plan1)
    (compile_incomplete (dhash kd) dir (logV T) plan1 State.start inc1)
  rw [ideal_same keys hash (dhash kd) dir T plan0 plan1 same] at up
  omega

/-! ### Total bounds -/

private theorem total_arith' (e P X A Y D B1 B2 : Nat) (split : X ≤ A + Y)
    (forged : P * Y ≤ B1) (ack : e * A ≤ D * B2) :
    e * (P * X) ≤ e * B1 + P * (D * B2) :=
  calc e * (P * X) ≤ e * (P * (A + Y)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ split)
    _ = e * (P * Y) + P * (e * A) := by
        rw [Nat.mul_add, Nat.mul_add]
        ac_rfl
    _ ≤ e * B1 + P * (D * B2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ forged) (Nat.mul_le_mul_left _ ack)

private theorem secrecy_arith' (e P X A Y0 Y1 D S2 B2 : Nat) (split : X ≤ A + Y0)
    (sec : P * Y0 ≤ P * Y1 + S2) (ack : e * A ≤ D * B2) :
    e * (P * X) ≤ e * (P * Y1) + (e * S2 + P * (D * B2)) :=
  calc e * (P * X) ≤ e * (P * (A + Y0)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ split)
    _ = e * (P * Y0) + P * (e * A) := by
        rw [Nat.mul_add, Nat.mul_add]
        ac_rfl
    _ ≤ e * (P * Y1 + S2) + P * (D * B2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ sec) (Nat.mul_le_mul_left _ ack)
    _ = e * (P * Y1) + (e * S2 + P * (D * B2)) := by
        rw [Nat.mul_add, Nat.add_assoc]

private theorem mass_le_add' {X : Type} (xs : List X) (f g₁ g₂ : X → Nat)
    (h : ∀ x, f x ≤ g₁ x + g₂ x) : mass xs f ≤ mass xs g₁ + mass xs g₂ := by
  rw [← mass_add]
  exact mass_mono xs h

/-- A false acknowledgment in the game for any hash key of the data tag: at most `1 / 2^c`. -/
private theorem ack_sum {keys : List K} (dkeys : List KD)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (dhash : KD → BitVec d → BitVec v)
    (dir : Nat → Bool) (V : State d v w c m → Bool) {r : Nat}
    (plan : Plan d v w c m r) (incomplete : plan.Incomplete) :
    2^c * mass dkeys (fun kd =>
        expAckSum keys hash (compile (dhash kd) dir V State.start plan)) ≤
      dkeys.length *
        (keys.length * (2^w * ((coins c m).length * roundSize ((d + v) + w) m)^r)) :=
  sum_le_const dkeys _ _ _ (fun kd =>
    exp_false_ack_sum keys hash (compile (dhash kd) dir V State.start plan)
      (compile_incomplete (dhash kd) dir V plan State.start incomplete))

/-- The total authenticity bound with a ready shared secret, when data packets are lost, repeated,
arrive in any order and under any number. The model is the same as in `loss_forgery_bound`. A bad
outcome is: Alice continued at least once after a round rejected by Bob, or the receiver accepted a
packet under a piece with which the sender sealed nothing or sealed a different text. The fraction
of variants with a bad outcome is at most `r · bound / dkeys.length + 4r · (1 / 2^(d+v+w) + 1 / 2^w)
+ 1 / 2^c`. -/
theorem loss_total_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) {r : Nat}
    (plan : Plan d v w c m r) (incomplete : plan.Incomplete) :
    2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd =>
          expSum keys hash (compile (dhash kd) dir badV State.start plan).withAck)) ≤
      2^c * ((keys.length * 2^((d + v) + w))^r *
            (((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r)))) +
          dkeys.length * (((coins c m).length)^r * slack keys share (d + v) w m r)) +
        (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          (dkeys.length * (keys.length * (2^w * ((coins c m).length *
            roundSize ((d + v) + w) m)^r))) :=
  total_arith' (2^c) _ _ _ _ _ _ _
    (mass_le_add' dkeys _ _ _ (fun kd =>
      expSum_withAck_le keys hash (compile (dhash kd) dir badV State.start plan)))
    (loss_forgery_bound xu axu big dir plan incomplete)
    (ack_sum dkeys hash dhash dir badV plan incomplete)

/-- The total secrecy bound with a ready shared secret. The model is the same as in `loss_secrecy`.
The model asserts nothing about what the adversary sees after a false acknowledgment, so such
variants are accounted for in the worst direction. On the left, for the first strategy, the verdict
"yes" is a false acknowledgment or a test that fired. On the right, for the second, it is: there was
no false acknowledgment and the test fired. Then the left count is at most the right one with a
tolerance of `8r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c` as a fraction. -/
theorem loss_total_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) (dir : Nat → Bool) {r : Nat}
    (plan0 plan1 : Plan d v w c m r) (inc0 : plan0.Incomplete) (inc1 : plan1.Incomplete)
    (same : plan0.blank = plan1.blank) (T : List (Event d v w c m) → Bool) :
    2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd => expSum keys hash
          (compile (dhash kd) dir (logV (quietT T)) State.start plan0).withAck)) ≤
      2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          mass dkeys (fun kd => expSum keys hash
            (compile (dhash kd) dir (logV (quietT T)) State.start plan1))) +
        (2^c * (dkeys.length *
            (2 * (((coins c m).length)^r * slack keys share (d + v) w m r))) +
          (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
            (dkeys.length * (keys.length * (2^w * ((coins c m).length *
              roundSize ((d + v) + w) m)^r)))) :=
  secrecy_arith' (2^c) _ _ _ _ _ _ _ _
    (mass_le_add' dkeys _ _ _ (fun kd =>
      expSum_withAck_le keys hash (compile (dhash kd) dir (logV (quietT T)) State.start plan0)))
    (loss_secrecy dkeys dhash xu dir plan0 plan1 inc0 inc1 same (quietT T))
    (ack_sum dkeys hash dhash dir (logV (quietT T)) plan0 inc0)

end Real

/-! ## The whole run: the broker only at the start -/

section BootLoss

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {d v w c m : Nat}

private theorem swap_coins₃ {X Y Z : Type} (xs : List X) (ys : List Y) (zs : List Z)
    (f : Z → X → Y → Nat) :
    mass xs (fun x => mass ys (fun y => mass zs (fun z => f z x y))) =
      mass zs (fun z => mass xs (fun x => mass ys (fun y => f z x y))) := by
  refine Eq.trans (mass_congr _ (fun x => mass_swap ys zs _)) ?_
  exact mass_swap xs zs _

private theorem seedSum_exp (dkeys : List KD) (keys : List K)
    (hash : K → BitVec ((d + v) + w) → BitVec w) {r : Nat}
    (tree : KD → CExp (d + v) w c m r) :
    Boot.seedSum dkeys keys w (fun kd k pad => mass (tapes (coins c m) r) (fun ρ =>
        expW hash ρ (tree kd) k pad pad)) =
      mass dkeys (fun kd => expSum keys hash (tree kd)) := by
  unfold Boot.seedSum expSum
  exact mass_congr _ (fun kd => swap_coins₃ keys (words w) (tapes (coins c m) r)
    (fun ρ k pad => expW hash ρ (tree kd) k pad pad))

/-- The total authenticity bound for the whole run, when data packets are lost, repeated, arrive in
any order and under any number, and the broker takes part only at the start. The initial session:
the model of `PD.session_secrecy` and `PD.session_forgery_bound`. After it comes the game of
`loss_total_bound`; the adversary's strategy in it depends on the whole history of the initial
session. A bad outcome is: in the initial session Bob accepted a foreign output, whatever happens
afterwards; or the secrets of the parties coincide and at least one of two things happened: Alice
continued after a round rejected by Bob; the receiver accepted a packet under a piece with which the
sender sealed nothing or sealed a different text. The fraction of variants with a bad outcome is at
most `r · bound / dkeys.length + 4r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c + r₀ · share₀ /
keys₀.length`. The total number of variants is `roundCount^r₀ · coins.length^r · roundSize^r`. -/
theorem boot_loss_total_bound (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share bound : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → Plan d v w c m r)
    (incomplete : ∀ hist, (plan hist).Incomplete) :
    keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            expW hash ρ (compile (dhash kd) dir badV State.start (plan hist)).withAck
              k pad pad)) plan₀ +
          ((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            PD.forgeW keys₀ hash₀ plan₀))) ≤
      (keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r *
              (((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r)))) +
            dkeys.length * (((coins c m).length)^r * slack keys share (d + v) w m r)) +
          (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
            (dkeys.length * (keys.length * (2^w * ((coins c m).length *
              roundSize ((d + v) + w) m)^r)))) +
        2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
          ((2^g₀)^r₀ * (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            (r₀ * share₀)))) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_total keys₀ hash₀ lin plan₀ incomplete₀ xu₀ fair
    (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
      expW hash ρ (compile (dhash kd) dir badV State.start (plan hist)).withAck k pad pad))
    (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r)) _
    (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r)
    (fun hist => by
      rw [seedSum_exp dkeys keys hash
        (fun kd => (compile (dhash kd) dir badV State.start (plan hist)).withAck),
        Nat.mul_assoc]
      exact loss_total_bound xu axu big dir (plan hist) (incomplete hist))

/-- The total secrecy bound for the whole run, when data packets are lost, repeated and arrive in
any order and under any number. The model is the same as in `boot_loss_total_bound`; nothing is
required of the data tag hash. Two strategies differ only in their messages. The test is given the
history of the initial session and everything that the adversary saw afterwards. The variants not
covered, a forgery in the initial session and a false acknowledgment, are accounted for in the worst
direction: on the left, for the first strategy, the test is counted as fired in all such variants,
on the right, for the second, in none. Then the left count is at most the right one with a tolerance
of `8r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c + 2 · r₀ · share₀ / keys₀.length` as a fraction. The
variants in which the initial session is rejected are in neither side: the parties stopped, there
are no data, and the adversary's observations do not depend on the messages. -/
theorem boot_loss_total_secrecy (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) (dir : Nat → Bool) {r : Nat}
    (plan0 plan1 : List (PD.View KH g₀ w₀ m₀) → Plan d v w c m r)
    (inc0 : ∀ hist, (plan0 hist).Incomplete) (inc1 : ∀ hist, (plan1 hist).Incomplete)
    (same : ∀ hist, (plan0 hist).blank = (plan1 hist).blank)
    (T : List (PD.View KH g₀ w₀ m₀) → List (Event d v w c m) → Bool) :
    keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            expW hash ρ
              (compile (dhash kd) dir (logV (quietT (T hist))) State.start
                (plan0 hist)).withAck k pad pad)) plan₀ +
          ((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            PD.forgeW keys₀ hash₀ plan₀))) ≤
      keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
          ((2^g₀)^r₀ * Boot.bootW keys₀ hash₀ dec
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              expW hash ρ
                (compile (dhash kd) dir (logV (quietT (T hist))) State.start (plan1 hist))
                k pad pad)) plan₀)) +
        (keys₀.length * (2^c * (dkeys.length *
              (2 * (((coins c m).length)^r * slack keys share (d + v) w m r))) +
            (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
              (dkeys.length * (keys.length * (2^w * ((coins c m).length *
                roundSize ((d + v) + w) m)^r)))) +
          2 * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
            ((2^g₀)^r₀ * (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
              (r₀ * share₀))))) *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_total_indist keys₀ hash₀ lin plan₀ incomplete₀ xu₀ fair
    (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
      expW hash ρ
        (compile (dhash kd) dir (logV (quietT (T hist))) State.start (plan0 hist)).withAck
        k pad pad))
    (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
      expW hash ρ
        (compile (dhash kd) dir (logV (quietT (T hist))) State.start (plan1 hist)) k pad pad))
    (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r)) _
    (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r)
    (fun hist kd k pad => by
      have h := mass_mono (tapes (coins c m) r) (fun ρ =>
        expW_le hash
          (compile (dhash kd) dir (logV (quietT (T hist))) State.start (plan1 hist)) ρ k pad pad)
      rw [mass_const, WC.tapes_length] at h
      exact h)
    (fun hist => by
      rw [seedSum_exp dkeys keys hash (fun kd =>
          (compile (dhash kd) dir (logV (quietT (T hist))) State.start (plan0 hist)).withAck),
        seedSum_exp dkeys keys hash (fun kd =>
          compile (dhash kd) dir (logV (quietT (T hist))) State.start (plan1 hist)),
        Nat.mul_assoc (2^c) ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) _,
        Nat.mul_assoc (2^c) ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) _]
      exact loss_total_secrecy dkeys dhash xu dir (plan0 hist) (plan1 hist) (inc0 hist)
        (inc1 hist) (same hist) (T hist))

end BootLoss

/-! ## Matrix hash -/

/-- The whole run with matrix hashes, when data packets are lost, repeated, arrive in any order and
under any number. The broker takes part only in the initial session (`r₀` rounds, output of `g₀ + 1`
bits, verification string of `w₀` bits); its outputs are cut by the parser `Boot.matrixSeed` into
the hash key of the data tag, the round hash key and the first tag mask. Then comes the growth
session with a confirmation string of `c` bits, and between its rounds and after it come data: a
message of `d + 1` bits, a data tag of `v` bits, a round tag of `w + 1` bits. A data packet carries
the number of a piece; the sender under a piece is determined by its number (`dir`). The adversary
replaces Bob's answer arbitrarily, orders the sender to seal any message with any of its unused
pieces, brings the receiver any packet under any number, at any moment between rounds and any number
of times, and in each round of both sessions reads not all channels. There are no data steps in the
middle of a round: this is fixed by the type of the strategy. The receiver checks one packet under
each of its pieces. Here `ε = 1 / 2^((d+1)+v+(w+1)) + 1 / 2^(w+1)`. Two statements. The first,
authenticity. A bad outcome is: in the initial session Bob accepted a foreign output, or the secrets
coincide and at least one of two things happened: Alice continued after a round rejected by Bob; the
receiver accepted a packet under a piece with which the sender sealed nothing or sealed a different
text. The fraction of variants with a bad outcome is at most `r / 2^v + 4r · ε + 1 / 2^c + r₀ /
2^w₀`. The second, secrecy. The variants not covered, a forgery in the initial session and a false
acknowledgment, are accounted for in the worst direction. Two strategies that differ only in their
messages are distinguishable no better than by `8r · ε + 1 / 2^c + 2r₀ / 2^w₀`. -/
theorem matrix_loss {g₀ w₀ m₀ r₀ d v w c m r : Nat}
    (size : (g₀+1) * r₀ = (v * (d+1) + (w+1) * (((d+1) + v) + (w+1))) + (w+1))
    (plan₀ : PD.Plan (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀ r₀)
    (incomplete₀ : plan₀.Incomplete) (dir : Nat → Bool)
    (plan plan' : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      Plan (d+1) v (w+1) c m r)
    (incomplete : ∀ hist, (plan hist).Incomplete) (incomplete' : ∀ hist, (plan' hist).Incomplete)
    (same : ∀ hist, (plan hist).blank = (plan' hist).blank)
    (T : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (Event (d+1) v (w+1) c m) → Bool) :
    (WC.matrixKeys w₀ (g₀+1)).length *
        (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
              2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              expW bitHash ρ
                (compile (bitHash kd) dir badV State.start (plan hist)).withAck k pad pad))
            plan₀ +
            ((coins c m).length)^r * (roundSize (((d+1) + v) + (w+1)) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀))) ≤
      ((WC.matrixKeys w₀ (g₀+1)).length *
          (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                  2^(((d+1) + v) + (w+1)))^r *
                (((coins c m).length)^r *
                  ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                    (2^(w+1) * (r * (2^v)^d * vol (d+1) v (w+1) m r)))) +
              (WC.matrixKeys v (d+1)).length * (((coins c m).length)^r *
                slack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
                  ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r)) +
            ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r *
              ((WC.matrixKeys v (d+1)).length *
                ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                  (2^(w+1) * ((coins c m).length *
                    roundSize (((d+1) + v) + (w+1)) m)^r)))) +
          2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
              2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
            ((2^(g₀+1))^r₀ * (((coins c m).length)^r *
              (roundSize (((d+1) + v) + (w+1)) m)^r * (r₀ * (2^w₀)^g₀)))) *
        (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ ∧
    (WC.matrixKeys w₀ (g₀+1)).length *
        (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
              2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              expW bitHash ρ
                (compile (bitHash kd) dir (logV (quietT (T hist))) State.start
                  (plan hist)).withAck k pad pad)) plan₀ +
            ((coins c m).length)^r * (roundSize (((d+1) + v) + (w+1)) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀))) ≤
      (WC.matrixKeys w₀ (g₀+1)).length *
          (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
            ((2^(g₀+1))^r₀ * Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash
              (Boot.matrixSeed size)
              (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
                expW bitHash ρ
                  (compile (bitHash kd) dir (logV (quietT (T hist))) State.start (plan' hist))
                  k pad pad)) plan₀)) +
        ((WC.matrixKeys w₀ (g₀+1)).length *
            (2^c * ((WC.matrixKeys v (d+1)).length *
                (2 * (((coins c m).length)^r *
                  slack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
                    ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r))) +
              ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                  2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r *
                ((WC.matrixKeys v (d+1)).length *
                  ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                    (2^(w+1) * ((coins c m).length *
                      roundSize (((d+1) + v) + (w+1)) m)^r)))) +
            2 * (2^c * (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
                2^(((d+1) + v) + (w+1)))^r * (2^((d+1) + v))^r) *
              ((2^(g₀+1))^r₀ * (((coins c m).length)^r *
                (roundSize (((d+1) + v) + (w+1)) m)^r * (r₀ * (2^w₀)^g₀))))) *
          (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ :=
  have axu : WC.AXU (WC.matrixKeys v (d+1)) (bitHash (w := v) (n := d+1)) ((2^v)^d) :=
    fun msg x ne delta => Nat.le_of_eq ((matrix_exact_xu v d).2 msg x ne delta)
  have lin : PD.Linear (bitHash (w := w₀) (n := g₀+1)) := fun k x y => PD.bitHash_linear k x y
  ⟨boot_loss_total_bound (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (Boot.matrixSeed_fair size)
      (matrix_exact_xu (w+1) (((d+1) + v) + w)) axu (Nat.le_of_eq (matrix_exact_xu v d).1)
      dir plan incomplete,
    boot_loss_total_secrecy (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (Boot.matrixSeed_fair size) bitHash
      (matrix_exact_xu (w+1) (((d+1) + v) + w)) dir plan plan' incomplete incomplete' same T⟩

/-! ## A run without interference under loss, duplication and reordering of packets -/

section Lists

variable {α β γ : Type}

/-- The list element with number `n`. -/
def getAt : Nat → List α → Option α
  | _, [] => none
  | 0, a :: _ => some a
  | n+1, _ :: as => getAt n as

/-- The list in which the element with number `n` is replaced by `b`. -/
def setAt (b : α) : Nat → List α → List α
  | _, [] => []
  | 0, _ :: as => b :: as
  | n+1, a :: as => a :: setAt b n as

/-- Two lists of the same length whose elements are pairwise related by a relation. -/
def AllRel (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ AllRel R as bs
  | _, _ => False

theorem getAt_setAt (b : α) : ∀ (n k : Nat) (l : List α) (a : α),
    getAt k (setAt b n l) = some a → (k = n ∧ a = b) ∨ getAt k l = some a
  | n, k, [], a, h => by cases n <;> exact Or.inr h
  | 0, 0, _ :: _, a, h => Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | 0, k+1, _ :: _, _, h => Or.inr h
  | n+1, 0, _ :: _, _, h => Or.inr h
  | n+1, k+1, _ :: as, a, h => by
    cases getAt_setAt b n k as a h with
    | inl e => exact Or.inl ⟨congrArg (· + 1) e.1, e.2⟩
    | inr e => exact Or.inr e

theorem getAt_snoc (b : α) : ∀ (k : Nat) (l : List α) (a : α),
    getAt k (l ++ [b]) = some a → a = b ∨ getAt k l = some a
  | 0, [], a, h => Or.inl (Option.some.inj h).symm
  | k+1, [], _, h => by cases k <;> exact absurd h (by simp [getAt])
  | 0, _ :: _, _, h => Or.inr h
  | k+1, _ :: as, a, h => getAt_snoc b k as a h

/-- A step on the element with number `n` preserves the relation between the lists if the new
element is related to the new mark. -/
theorem allRel_step (R : α → β → Prop) (f : α → γ × α) (dflt : γ) (g : γ → β) :
    ∀ (n : Nat) (as : List α) (bs : List β) (b : β),
      AllRel R as bs → getAt n bs = some b → (∀ a, R a b → R (f a).2 (g (f a).1)) →
        AllRel R (modifyAt f dflt n as).2 (setAt (g (modifyAt f dflt n as).1) n bs)
  | n, [], [], _, _, hg, _ => by cases n <;> cases hg
  | _, [], _ :: _, _, hr, _, _ => by cases hr
  | _, _ :: _, [], _, hr, _, _ => by cases hr
  | 0, a :: as, b0 :: bs, b, hr, hg, hf => by
    have e : b0 = b := Option.some.inj hg
    subst e
    exact ⟨hf a hr.1, hr.2⟩
  | n+1, a :: as, b0 :: bs, b, hr, hg, hf =>
    ⟨hr.1, allRel_step R f dflt g n as bs b hr.2 hg hf⟩

/-- The same if the mark does not change. -/
theorem allRel_keep (R : α → β → Prop) (f : α → γ × α) (dflt : γ) :
    ∀ (n : Nat) (as : List α) (bs : List β) (b : β),
      AllRel R as bs → getAt n bs = some b → (∀ a, R a b → R (f a).2 b) →
        AllRel R (modifyAt f dflt n as).2 bs
  | n, [], [], _, _, hg, _ => by cases n <;> cases hg
  | _, [], _ :: _, _, hr, _, _ => by cases hr
  | _, _ :: _, [], _, hr, _, _ => by cases hr
  | 0, a :: as, b0 :: bs, b, hr, hg, hf => by
    have e : b0 = b := Option.some.inj hg
    subst e
    exact ⟨hf a hr.1, hr.2⟩
  | n+1, a :: as, b0 :: bs, b, hr, hg, hf =>
    ⟨hr.1, allRel_keep R f dflt n as bs b hr.2 hg hf⟩

/-- The result of a step on the element with number `n` is determined by the mark of this
element. -/
theorem allRel_obs (R : α → β → Prop) (f : α → γ × α) (dflt o : γ) :
    ∀ (n : Nat) (as : List α) (bs : List β) (b : β),
      AllRel R as bs → getAt n bs = some b → (∀ a, R a b → (f a).1 = o) →
        (modifyAt f dflt n as).1 = o
  | n, [], [], _, _, hg, _ => by cases n <;> cases hg
  | _, [], _ :: _, _, hr, _, _ => by cases hr
  | _, _ :: _, [], _, hr, _, _ => by cases hr
  | 0, a :: as, b0 :: bs, b, hr, hg, hf => by
    have e : b0 = b := Option.some.inj hg
    subst e
    exact hf a hr.1
  | n+1, _ :: as, _ :: bs, b, hr, hg, hf => allRel_obs R f dflt o n as bs b hr.2 hg hf

theorem allRel_snoc (R : α → β → Prop) (a : α) (b : β) (hab : R a b) :
    ∀ (as : List α) (bs : List β), AllRel R as bs → AllRel R (as ++ [a]) (bs ++ [b])
  | [], [], _ => ⟨hab, trivial⟩
  | [], _ :: _, hr => by cases hr
  | _ :: _, [], hr => by cases hr
  | _ :: as, _ :: bs, hr => ⟨hr.1, allRel_snoc R a b hab as bs hr.2⟩

end Lists

section Relay

variable {d v w c m : Nat}

/-- What is known about a piece to someone who only carries packets: the piece is unused; the sender
released a packet `p` and the receiver has not seen it yet; the packet `p` has already been brought
to the receiver. -/
inductive St (d v : Nat) where
  | fresh : St d v
  | sent (p : Packet d v) : St d v
  | got (p : Packet d v) : St d v

/-- A data step of a run without interference: the sender of piece `n` seals a message, or the
receiver of piece `n` is brought the packet that was released under this piece. -/
inductive Step (d : Nat) where
  | send (n : Nat) (x : BitVec d) : Step d
  | pass (n : Nat) : Step d

/-- Data without interference under any losses, duplications and reorderings. The list of steps is
executed in order; packets arrive unchanged and only under their own number. A loss: there is no
step `pass` for the packet. A duplication: a step `pass` for one number occurs twice. A reordering:
the steps `pass` do not go in the order of sending. A step that cannot be executed is skipped. After
the list the game continues by `k`. -/
def relayThen {r : Nat} : List (Step d) → List (St d v) →
    (List (St d v) → Plan d v w c m r) → Plan d v w c m r
  | [], sts, k => k sts
  | .send n x :: rest, sts, k =>
    match getAt n sts with
    | some .fresh => .send n x (fun p => relayThen rest (setAt (.sent p) n sts) k)
    | _ => relayThen rest sts k
  | .pass n :: rest, sts, k =>
    match getAt n sts with
    | some (.sent p) => .deliver n p (fun _ => relayThen rest (setAt (.got p) n sts) k)
    | some (.got p) => .deliver n p (fun _ => relayThen rest sts k)
    | _ => relayThen rest sts k

/-- A run without interference. Before each round and after the last one a list of data steps is
executed: `script i` is the steps after `i` rounds. In the rounds the adversary only reads the
channels `taps` and passes Bob's answer on as is. -/
def honestL (taps : Tape Bool (m+1)) (script : Nat → List (Step d)) :
    (r : Nat) → Nat → List (St d v) → Plan d v w c m r
  | 0, i, sts => relayThen (script i) sts (fun _ => .done)
  | r+1, i, sts => relayThen (script i) sts (fun sts' =>
      .round (honestAttack taps) (fun _ => .done)
        (fun _ => honestL taps script r (i + 1) (sts' ++ [.fresh])))

/-- Under number `n` the receiver has already checked something. -/
def checkedBefore (n : Nat) (log : List (Event d v w c m)) : Bool :=
  log.any (fun e =>
    match e with
    | .inr (.checked k _ _) => k == n
    | _ => false)

/-- The log contains a first check under some number that ended in a rejection. -/
def firstRejected : List (Event d v w c m) → Bool
  | [] => false
  | .inr (.checked n _ ok) :: older =>
    firstRejected older || (!ok && !checkedBefore n older)
  | _ :: older => firstRejected older

/-- The verdict "there was a forgery, or a first check under some number ended in a rejection". -/
def wrongV (s : State d v w c m) : Bool := s.bad || firstRejected s.log

/-- The relation of a piece to a mark in a run without interference. -/
def Tie (h : BitVec d → BitVec v) (cell : Cell d v) : St d v → Prop
  | .fresh => ∃ u, cell = ⟨some u, some u, none⟩
  | .sent p => ∃ u x, cell = ⟨none, some u, some x⟩ ∧ p = sealPacket h u x
  | .got _ => cell.snd = none ∧ cell.rcv = none

/-- A state without consequences of interference: there are no forgeries, the pieces are related to
the marks, under each number with the mark `got` there is a check in the log, and no first check
ended in a rejection. -/
def Hon (h : BitVec d → BitVec v) (s : State d v w c m) (sts : List (St d v)) : Prop :=
  s.bad = false ∧ AllRel (Tie h) s.cells sts ∧
    (∀ n p, getAt n sts = some (.got p) → checkedBefore n s.log = true) ∧
    firstRejected s.log = false

theorem hon_start (h : BitVec d → BitVec v) : Hon h (State.start : State d v w c m) [] :=
  ⟨rfl, trivial, (fun n p hg => by cases n <;> cases hg), rfl⟩

theorem hon_send (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d) (s : State d v w c m)
    (sts : List (St d v)) (hon : Hon h s sts) (hg : getAt n sts = some .fresh) :
    Hon h (stepSend h n x s).2 (setAt (.sent (stepSend h n x s).1) n sts) := by
  obtain ⟨hb, hr, hgot, hfr⟩ := hon
  refine ⟨hb, ?_, ?_, hfr⟩
  · exact allRel_step (Tie h) (sendCell h x) (0, 0) (fun p => St.sent p) n s.cells sts .fresh
      hr hg (fun cell hc => by
        obtain ⟨u, e⟩ := hc
        subst e
        exact ⟨u, x, rfl, rfl⟩)
  · intro k q hk
    cases getAt_setAt _ n k sts _ hk with
    | inl e => cases e.2
    | inr old => exact hgot k q old

theorem hon_pass (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m)
    (sts : List (St d v)) (hon : Hon h s sts) (hg : getAt n sts = some (.sent p)) :
    Hon h (stepCheck h n p s).2 (setAt (.got p) n sts) := by
  obtain ⟨hb, hr, hgot, hfr⟩ := hon
  have obs : (modifyAt (checkCell h p) (false, false) n s.cells).1 = (true, false) :=
    allRel_obs (Tie h) (checkCell h p) (false, false) (true, false) n s.cells sts (.sent p)
      hr hg (fun cell hc => by
        obtain ⟨u, x, e, ep⟩ := hc
        subst e
        subst ep
        show (verify h u (sealPacket h u x),
          verify h u (sealPacket h u x) &&
            decide ((sealPacket h u x).1 ^^^ outOf u ≠ x)) = (true, false)
        have t : (sealPacket h u x).1 ^^^ outOf u = x := xor_cancel_right x (outOf u)
        rw [KeyUse.verify_seal, t]
        simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (s.bad || (modifyAt (checkCell h p) (false, false) n s.cells).1.2) = false
    rw [obs, hb]
    rfl
  · exact allRel_step (Tie h) (checkCell h p) (false, false) (fun _ => St.got p) n s.cells sts
      (.sent p) hr hg (fun cell hc => by
        obtain ⟨u, x, e, _⟩ := hc
        subst e
        exact ⟨rfl, rfl⟩)
  · intro k q hk
    show (n == k || checkedBefore k s.log) = true
    cases getAt_setAt _ n k sts _ hk with
    | inl e =>
      rw [e.1, beq_self_eq_true]
      rfl
    | inr old => rw [hgot k q old, Bool.or_true]
  · show (firstRejected s.log ||
      (!(modifyAt (checkCell h p) (false, false) n s.cells).1.1 && !checkedBefore n s.log)) =
        false
    rw [obs, hfr]
    rfl

end Relay

section RelayRun

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {d v w c m : Nat}

theorem hon_again (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m)
    (sts : List (St d v)) (hon : Hon h s sts) (hg : getAt n sts = some (.got p)) :
    Hon h (stepCheck h n p s).2 sts := by
  obtain ⟨hb, hr, hgot, hfr⟩ := hon
  have obs : (modifyAt (checkCell h p) (false, false) n s.cells).1 = (false, false) :=
    allRel_obs (Tie h) (checkCell h p) (false, false) (false, false) n s.cells sts (.got p)
      hr hg (fun cell hc => by
        obtain ⟨_, er⟩ := hc
        unfold checkCell
        rw [er])
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (s.bad || (modifyAt (checkCell h p) (false, false) n s.cells).1.2) = false
    rw [obs, hb]
    rfl
  · exact allRel_keep (Tie h) (checkCell h p) (false, false) n s.cells sts (.got p) hr hg
      (fun cell hc => by
        obtain ⟨es, er⟩ := hc
        show (checkCell h p cell).2.snd = none ∧ (checkCell h p cell).2.rcv = none
        unfold checkCell
        rw [er]
        exact ⟨es, er⟩)
  · intro k q hk
    show (n == k || checkedBefore k s.log) = true
    rw [hgot k q hk, Bool.or_true]
  · show (firstRejected s.log ||
      (!(modifyAt (checkCell h p) (false, false) n s.cells).1.1 && !checkedBefore n s.log)) =
        false
    rw [obs, hfr, hgot n p hg]
    rfl

theorem hon_push (h : BitVec d → BitVec v) (dir : Nat → Bool) (s : State d v w c m)
    (sts : List (St d v)) (cv : CView ((d + v) + w) c m w) (o : BitVec (d + v))
    (hon : Hon h s sts) : Hon h ((s.see cv).push dir (some o) o) (sts ++ [.fresh]) := by
  obtain ⟨cells, bad, log⟩ := s
  obtain ⟨hb, hr, hgot, hfr⟩ := hon
  rw [push_shared]
  refine ⟨hb, allRel_snoc (Tie h) ⟨some o, some o, none⟩ St.fresh ⟨o, rfl⟩ cells sts hr,
    ?_, hfr⟩
  intro k q hk
  cases getAt_snoc _ k sts _ hk with
  | inl e => cases e
  | inr old => exact hgot k q old

/-- A list of steps without interference preserves a state without consequences of interference:
whatever holds for the continuation in all such states holds also for the game with the list of
steps. -/
theorem relay_keeps (h : BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (X : CExp (d + v) w c m r → Prop) :
    ∀ (script : List (Step d)) (sts : List (St d v)) (s : State d v w c m)
      (k : List (St d v) → Plan d v w c m r),
      Hon h s sts → (∀ sts' s', Hon h s' sts' → X (compile h dir wrongV s' (k sts'))) →
        X (compile h dir wrongV s (relayThen script sts k))
  | [], sts, s, _, hon, hk => hk sts s hon
  | .send n x :: rest, sts, s, k, hon, hk => by
    rw [relayThen]
    split
    · rename_i hg
      rw [compile]
      exact relay_keeps h dir X rest _ _ k (hon_send h n x s sts hon hg) hk
    · exact relay_keeps h dir X rest sts s k hon hk
  | .pass n :: rest, sts, s, k, hon, hk => by
    rw [relayThen]
    split
    · rename_i p hg
      rw [compile]
      exact relay_keeps h dir X rest _ _ k (hon_pass h n p s sts hon hg) hk
    · rename_i p hg
      rw [compile]
      exact relay_keeps h dir X rest _ _ k (hon_again h n p s sts hon hg) hk
    · exact relay_keeps h dir X rest sts s k hon hk

/-- A run without interference under any losses, duplications and reordering of data packets. In the
rounds the adversary only reads the channels and passes Bob's answers on as is; data packets arrive
unchanged and under their own number, but in any order, any number of times, or not at all. Then for
any randomness of the confirmations, any hash keys, mask and Alice's personal randomness there is no
variant in which Alice continued after Bob's rejection, a forgery happened, or a first check under
some number ended in a rejection. In other words, every packet that reaches the receiver for the
first time is accepted, and the accepted text is the sender's text. Lost and repeated packets do not
affect the others. The direction of the pieces is arbitrary. -/
theorem honest_loss_run (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (taps : Tape Bool (m+1)) (script : Nat → List (Step d)) :
    ∀ (r i : Nat) (sts : List (St d v)) (s : State d v w c m), Hon h s sts →
      ∀ (ρs : Tape (Coin c m) r) (k : K) (pad : BitVec w),
        expW hash ρs (compile h dir wrongV s (honestL taps script r i sts)).withAck
          k pad pad = 0 := by
  intro r
  induction r with
  | zero =>
    intro i sts s hon ρs k pad
    cases ρs
    show expW hash Tape.nil
      (compile h dir wrongV s (relayThen (script i) sts (fun _ => Plan.done))).withAck
      k pad pad = 0
    refine relay_keeps h dir (fun t => expW hash Tape.nil t.withAck k pad pad = 0)
      (script i) sts s _ hon ?_
    intro sts' s' hon'
    show expW hash Tape.nil (CExp.leaf (wrongV s')).withAck k pad pad = 0
    have e : wrongV s' = false := by
      unfold wrongV
      rw [hon'.1, hon'.2.2.2]
      rfl
    rw [e]
    rfl
  | succ r ih =>
    intro i sts s hon ρs k pad
    cases ρs with
    | cons ρ ρs =>
      show expW hash (.cons ρ ρs)
        (compile h dir wrongV s (relayThen (script i) sts (fun sts' =>
          .round (honestAttack taps) (fun _ => .done)
            (fun _ => honestL taps script r (i + 1) (sts' ++ [.fresh]))))).withAck
        k pad pad = 0
      refine relay_keeps h dir (fun t => expW hash (.cons ρ ρs) t.withAck k pad pad = 0)
        (script i) sts s _ hon ?_
      intro sts' s' hon'
      show expW hash (.cons ρ ρs)
        (compile h dir wrongV s' (.round (honestAttack taps) (fun _ => .done)
          (fun _ => honestL taps script r (i + 1) (sts' ++ [.fresh])))).withAck
        k pad pad = 0
      rw [compile, CExp.withAck, expW]
      refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words ((d + v) + w)) m)
        (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
      · obtain ⟨ans, bk, ok⟩ := honest_round hash taps ρ k pad key masks
        rw [ite_eq_left ans, ite_eq_left ok, bk]
        exact ih (i + 1) (sts' ++ [.fresh]) _ (hon_push h dir s' sts' _ (outOf key) hon')
          ρs k (padOf key)
      · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- The same from the start of the game, with uniform randomness of the confirmations, round hash
key and mask. -/
theorem honest_loss_zero (keys : List K) (hash : K → BitVec ((d + v) + w) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1))
    (script : Nat → List (Step d)) (r : Nat) :
    expSum keys hash
      (compile h dir wrongV (State.start (c := c)) (honestL taps script r 0 [])).withAck =
        0 := by
  unfold expSum
  rw [mass_congr _ (fun ρ => mass_congr _ (fun k => mass_congr _ (fun pad =>
    honest_loss_run hash h dir taps script r 0 [] State.start (hon_start h) ρ k pad)))]
  simp [mass_const]

/-- The whole run without interference under any losses, duplications and reordering of data
packets. For any strategy of the adversary in the initial session there is no variant in which the
secrets of the parties coincide and afterwards a bad outcome happened or a first check under some
number ended in a rejection. -/
theorem boot_honest_loss_zero (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (dhash : KD → BitVec d → BitVec v)
    (dir : Nat → Bool) (taps : Tape Bool (m+1)) (script : Nat → List (Step d)) (r : Nat) :
    Boot.bootW keys₀ hash₀ dec
      (fun _ kd k pad => mass (tapes (coins c m) r) (fun ρ =>
        expW hash ρ
          (compile (dhash kd) dir wrongV State.start (honestL taps script r 0 [])).withAck
          k pad pad))
      plan₀ = 0 :=
  Boot.bootW_zero keys₀ hash₀ dec _ plan₀ (fun _ kd k pad => by
    rw [mass_congr _ (fun ρ => honest_loss_run hash (dhash kd) dir taps script r 0 []
      State.start (hon_start (dhash kd)) ρ k pad), mass_const, Nat.mul_zero])

end RelayRun

/-! ## Boundaries of the assumptions and examples -/

section Bounds

variable {d v w c m : Nat}

/-- A repetition does not pass: after the first check under a piece, every next check under it ends
in a rejection and does not count as a forgery, whatever is brought to the receiver. -/
theorem checkCell_burned (h : BitVec d → BitVec v) (p q : Packet d v) (cell : Cell d v) :
    (checkCell h q (checkCell h p cell).2).1 = (false, false) := by
  obtain ⟨s, r, msg⟩ := cell
  cases r <;> rfl

/-- Why the receiver checks only one packet under a piece. Two different tags for one ciphertext
pass on different masks. If both were checked under one piece, `2 · 2^d` values of the piece would
suit the adversary instead of `2^d`: its chance would double. -/
theorem two_checks_double (h : BitVec d → BitVec v) (ct : BitVec d) (t₁ t₂ : BitVec v)
    (ne : t₁ ≠ t₂) :
    mass (words (d + v)) (fun u =>
      if (verify h u (ct, t₁) || verify h u (ct, t₂)) = true then 1 else 0) = 2 * 2^d := by
  have split : ∀ u : BitVec (d + v),
      (if (verify h u (ct, t₁) || verify h u (ct, t₂)) = true then 1 else 0) =
        (if verify h u (ct, t₁) = true then 1 else 0) +
          (if verify h u (ct, t₂) = true then 1 else 0) := by
    intro u
    cases h1 : verify h u (ct, t₁) with
    | false => cases h2 : verify h u (ct, t₂) <;> rfl
    | true =>
      have n2 : verify h u (ct, t₂) = false := by
        cases h2 : verify h u (ct, t₂) with
        | false => rfl
        | true => exact absurd ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2)) ne
      rw [n2]
      rfl
  rw [mass_congr _ split, mass_add, verify_count, verify_count]
  omega

/-- The number of checks in the log that ended in acceptance. -/
def acceptedChecks : List (Event d v w c m) → Nat
  | [] => 0
  | .inr (.checked _ _ ok) :: l => (if ok then 1 else 0) + acceptedChecks l
  | _ :: l => acceptedChecks l

/-- The verdict "the receivers did not accept exactly `n` packets". -/
def lostV (n : Nat) (s : State d v w c m) : Bool := decide (acceptedChecks s.log ≠ n)

end Bounds

/-- Steps for the example. After two rounds both messages are sent, then the packets arrive in the
reverse order. -/
def demoSwap (i : Nat) : List (Step 1) :=
  if i = 2 then [.send 0 1, .send 1 0, .pass 1, .pass 0] else []

/-- Steps for the example. After two rounds both messages are sent; the first packet is lost, the
second arrives twice. -/
def demoDrop (i : Nat) : List (Step 1) :=
  if i = 2 then [.send 0 1, .send 1 0, .pass 1, .pass 1] else []

/-- The definitions are not empty, and losses with duplications do not hinder the other packets. Two
rounds, the piece of the first round is for Alice's message, that of the second for Bob's message.
If the packets arrived in the reverse order, the verdict "not exactly two packets accepted" is
passed in none of the 1024 variants. If the first packet is lost and the second arrived twice, the
verdict "not exactly one packet accepted" is not passed: the second packet is accepted once, the
repetition is rejected. -/
theorem demoLoss_counts :
    expSum (WC.matrixKeys 1 ((1 + 1) + 1)) bitHash
      (compile (bitHash (.cons 1 .nil)) (fun n => n == 0) (lostV 2) (State.start (c := 0))
        (honestL (m := 0) (.cons false .nil) demoSwap 2 0 [])) = 0 ∧
    expSum (WC.matrixKeys 1 ((1 + 1) + 1)) bitHash
      (compile (bitHash (.cons 1 .nil)) (fun n => n == 0) (lostV 1) (State.start (c := 0))
        (honestL (m := 0) (.cons false .nil) demoDrop 2 0 [])) = 0 ∧
    (WC.matrixKeys 1 ((1 + 1) + 1)).length * (2^1 *
      ((coins 0 0).length * roundSize ((1 + 1) + 1) 0)^2) = 1024 := by
  decide

/-- The strategy for the example: after an honest round the receiver is brought the packet `(0, 0)`
under the number of a piece with which the sender has sealed nothing yet. -/
def demoEarly : Plan 1 1 1 0 0 1 :=
  .round (honestAttack (.cons false .nil)) (fun _ => .done)
    (fun _ => .deliver 0 (0, 0) (fun _ => .done))

/-- The strategy for the example: after two honest rounds the sender seals a message with the piece
of the first round, and the packet is brought to the receiver under the number of the second. -/
def demoStray : Plan 1 1 1 0 0 2 :=
  .round (honestAttack (.cons false .nil)) (fun _ => .done)
    (fun _ => .round (honestAttack (.cons false .nil)) (fun _ => .done)
      (fun _ => .send 0 1 (fun p => .deliver 1 p (fun _ => .done))))

theorem demoEarly_incomplete : demoEarly.Incomplete :=
  ⟨Nat.le_refl 0, fun _ => trivial, fun _ _ => trivial⟩

theorem demoStray_incomplete : demoStray.Incomplete :=
  ⟨Nat.le_refl 0, fun _ => trivial,
    fun _ => ⟨Nat.le_refl 0, fun _ => trivial, fun _ _ _ => trivial⟩⟩

/-- The forgery bound cannot be replaced by zero, and the packet number by itself protects nothing.
The data tag hash function here is one and the same, a given one. A packet brought before sending
passes in 64 variants out of 128: exactly the fraction `1 / 2^v`. A packet brought under a foreign
number passes in 512 variants out of 1024: also exactly the fraction `1 / 2^v`, as a forgery attempt
under an independent piece. -/
theorem demoForge_counts :
    expSum (WC.matrixKeys 1 ((1 + 1) + 1)) bitHash
      (compile (bitHash (.cons 1 .nil)) (fun _ => true) badV State.start demoEarly) = 64 ∧
    (WC.matrixKeys 1 ((1 + 1) + 1)).length * (2^1 *
      ((coins 0 0).length * roundSize ((1 + 1) + 1) 0)) = 128 ∧
    expSum (WC.matrixKeys 1 ((1 + 1) + 1)) bitHash
      (compile (bitHash (.cons 1 .nil)) (fun _ => true) badV State.start demoStray) = 512 ∧
    (WC.matrixKeys 1 ((1 + 1) + 1)).length * (2^1 *
      ((coins 0 0).length * roundSize ((1 + 1) + 1) 0)^2) = 1024 := by
  decide

end Loss
end Confirm
