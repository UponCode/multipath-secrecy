import Defer
import Records
import Toeplitz
import PilotWire

set_option autoImplicit false

/-!
# A wrong publication of a record implies a bad outcome of the game

The question. One session with a shared secret already loaded, one direction (from Alice to
Bob), a given stream of records. What is the probability that the receiver releases a list of
records that is not a prefix of the one sent?

`Records.lean` answered it conditionally: if every accepted block is a block of the sender
(the hypothesis `auth`). `Defer.lean` carried the bounds over to deferred delivery for a tree
for which an equality with the game of a strategy is presented separately (the hypothesis
`same`). Here the hypothesis `auth` is derived from the execution of the game. Instead of the
hypothesis `same` of `Defer.defer_forgery`, which refers to the game of `Resume.lean` with
deferred confirmation and restarts, the equality `settle_fly` is proved for a narrower game:
the game with data from `RetryData.lean` with confirmation on delivery, without restarts, all
pieces from Alice to Bob. For the game of `Resume.lean` the condition `same` is still not
derived.

The game. The basis is the game with data from `RetryData.lean` with attempts, confirmation
inside an attempt, losses, repeats and permutation of data packets. The following is added.

* The strategy `LPlan`. The step of an attempt is split into sending `emit` and delivery
  `land`, as in `Defer.lean`. The step `send n j`: the sender seals block number `j` of its
  stream under piece number `n`; the strategy chooses only the block number and the piece
  number, the text itself is the code of block number `j` of the stream. The other steps are
  the same: `deliver` - the adversary brings the receiver a data packet, `solo` - its own sending.
* The receiver's private history: the list of texts that the receiver opened in successful
  packet checks, in the order of the checks (`opened`, `note`). The continuation of the
  strategy does not receive it: the strategy sees only the sender's packets, the receiver's
  answers and the observations of attempts.
* Publication: the history is translated into bytes, parsed into blocks and assembled into
  records by the rule `Records.released` (`published`). The event of a wrong publication
  (`wrongV`): the released list of records is not a prefix of the list of records of the stream.
  By `Records.released_grows` the release only grows, so a verdict on the history at the end of
  the game also catches a wrong release that happened earlier; this is not stated as a separate
  theorem here.
* The event in the bounds (`failV`): a wrong publication or a bad outcome of the game. If Bob
  accepted an own sending of the adversary, the game ends there, and what the receiver would release
  next is not played out by the model; such variants are counted entirely as a bad outcome.

Three different numbers. The block number in the stream stands inside the protected text
(`Records.Block.seq`) and determines the place of the block in the stream. The piece number `n`
in the game is the ordinal number of an attempt in the order of its delivery to Bob; with
delivery in the reverse order the piece of the attempt under mask 1 gets number 0. The name of
the material on the device is derived from the name of the attempt's mask (`PilotWire.lean`).
`Devices.lean` links the devices' memory by names with the accounting of places in the game
`Resume.lean` (an atomic attempt; the links are proved separately). For the piece numbers of the
game of this module, that is, for the order of delivery, the link with the names is not proved.

What is proved.

* `settle_fly`: the settled tree of the real game with sending and delivery (`fly`) coincides
  with the game of the settled strategy (`pcompile` of `lower`) for any strategy `LPlan`. The
  equality follows from the construction and is not a condition.
* `Inv`, `inv_send`, `inv_check`, `inv_grow`: as long as there is no bad outcome, every text in
  the receiver's history is one of the texts of the stream, at any course of the game, including
  deliveries under pieces with which nothing was sealed. `pcompile_le`: for a strategy that
  seals only texts of the stream, a verdict that does not fire on such a history without a bad
  outcome fires no more often than a bad outcome.
* `publish_le_bad`: for every hash key and every supply of masks, the number of variants with
  the event `failV` (a wrong publication or a bad outcome) is at most `roundSize^e` times the
  number of variants with a bad outcome in the game of the settled strategy. In fractions: this
  event is no more frequent than a bad outcome, that is, a wrong publication without a bad
  outcome does not happen.
* `publish_bound`, `toeplitz_publish`: the quantitative bound. For the Toeplitz hash, the
  fraction of variants with the event `failV` is at most
  `r / 2^v + 4r · (1 / 2^(8(s+1)+v+c+2(w+1)) + 1 / 2^(w+1))`, where a block occupies `s + 1`
  bytes, `v` is the width of the data tag, `w + 1` is the width of the round tag, `c` is the
  length of the confirmation string, and `r` is the bound on the number of steps `land` and
  `solo` on each path (an index of the type `LPlan`): deliveries of attempts to Bob (including
  attempts started at the moment of delivery) and own sendings of the adversary. Sendings, sealing
  of blocks and deliveries of data packets are not included in `r`. The first summand in the
  parentheses depends on the block length and decreases as it grows.
* `bytes_text`, `bytes_code`: a list of `size` bytes written into the text of the game is read
  back unchanged, the first byte is the most significant; the bytes of the text of a block are
  its code `Records.encode`.
* `swap_publishes`, `gap_holds`: two substantive examples for any values of the randomness;
  `stray_example` is an example on the boundary of the condition on the source.

Assumptions, which stand in the statements and in the definitions.

* The shared secret is already loaded: the start is `p` shared masks (`Retry.start p`), the hash
  keys of the round and of the data tag are uniform, independent and unknown to the adversary.
  Start-up through a broker with a Toeplitz hash is not included here.
* The source. The stream `files` is a fixed input. The sender seals only codes of blocks of this
  stream; which block, under which piece and when is chosen by the strategy. Therefore a real
  sender that seals blocks in order, once each or with a repeat after a loss, is a special case
  if its choice depends only on what the strategy sees (packets, the receiver's answers,
  observations and confirmations of attempts), and not on the values of pieces and masks. If the
  sender has no piece under the named number or there is no block with such a number, nothing is
  sealed. The blocks of the stream satisfy the condition `Fits`: the number is less than `2^32`, the
  body is shorter than `2^15` bytes and together with the six bytes of the header fits in a block.
  Without the condition on the source the statement is false: `stray_example`.
* Pieces. The sender seals at most one text with a piece. The receiver checks one packet under
  each piece; after the check the piece is used up for any answer (`sendCell`, `checkCell`), and
  a repeated delivery under it opens nothing. The receiver's device is obliged to behave in the
  same way.
* Observations, as in `Defer.lean`: before the delivery of an attempt the strategy receives no
  observations of it, an attempt that is not delivered is never seen, and the strategy is not
  told whether the sending took place.
* Confirmation is part of the delivery of an attempt (the rule `echo`), as in `RetryData.lean`.
  Deferred confirmation and restarts of devices (`Resume.lean`) do not take part in this
  theorem. An answer brought to Alice before the attempt is delivered to Bob is inexpressible in
  the model; the real Alice waits for an answer from the moment of sending, and the bound does
  not cover such moves (`Defer.lean`).
* Channels and edits, as in `Retry.lean`: in each attempt at most `m` channels out of `m + 1`
  are read, a packet is shifted or replaced only as a whole, the mask number is not substituted.
  The attack on delivery edits only the packets of this attempt: the adversary cannot carry a
  packet of another attempt into it. A repeated delivery of the same attempt goes by the branch
  `idle`. Under which mask each attempt goes is chosen by the strategy.
* All pieces go in one direction (`toBob`), one stream per session.

What is not here. Delivery: if a block did not arrive or its frame was altered, no record is
released. Confirmations to the sender that a record was released. An adversary that uses
observation of an attempt in flight. A link with the code of the bench: the correspondence of
the Python processes to this model is checked by reference bytes and scenarios, not by a proof.
-/

namespace Retry
namespace Publish

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize)
open Retry.Data
open Retry.Defer
open Retry.Fidelity (realX_leaf realX_round realX_solo tryRound_mono trySolo_mono)
open Retry.Pilot (lowBytes lowValue)

/-- All pieces go from Alice to Bob: the sender under each piece is Alice. -/
def toBob : Nat → Bool := fun _ => true

section Game

variable {d v w c m : Nat}

/-- The text that the receiver opens when checking packet `p` under piece number `n`: it exists
only if the receiver has the piece and the tag matches. It is computed before the check step,
from the state at that moment. -/
def opened (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m) :
    Option (BitVec d) :=
  (getAt n s.cells).bind fun cell => cell.rcv.bind fun k => openPacket h k p

/-- A choice by an optional value. -/
def feed {α β : Type} (o : Option α) (f : α → β) (g : β) : β :=
  match o with
  | some x => f x
  | none => g

/-- The receiver's private history after a check: the opened text is appended to the end. -/
def note (hist : List (BitVec d)) : Option (BitVec d) → List (BitVec d)
  | some x => hist ++ [x]
  | none => hist

/-- The game of `RetryData.lean` with the receiver's private history. The shape of the tree is
the same as that of `Retry.Data.compile` with the direction `toBob`; only the verdicts in the
leaves and in the `solo` steps differ. At every packet check the opened text is appended to the
history, if the check matched. The verdict `V` is issued from the state and the history. The
continuation of the strategy does not receive the history. If Bob accepted an own sending of the
adversary, the game ends with a verdict on the state with the mark of a forgery and on the history
at that moment. -/
def pcompile (h : BitVec d → BitVec v) (V : State d v w c m → List (BitVec d) → Bool) :
    {r : Nat} → State d v w c m → List (BitVec d) → Plan d v w c m r →
      Retry.Exp ((d + v) + c) w m r
  | _, s, hist, .done => .leaf (V s hist)
  | _, s, hist, .send n x next =>
    pcompile h V (stepSend h n x s).2 hist (next (stepSend h n x s).1)
  | _, s, hist, .deliver n p next =>
    pcompile h V (stepCheck h n p s).2 (note hist (opened h n p s))
      (next (stepCheck h n p s).1)
  | _, s, hist, .attempt i attack echo next idle =>
    .round i attack (fun vw a b => ackOf echo vw a b)
      (fun vw a b => pcompile h V
        (s.grow toBob i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b)) hist
        (next vw (replyOf vw b) (ackOf echo vw a b)))
      (pcompile h V s hist idle)
  | _, s, hist, .solo i key tg next =>
    .solo i key tg (V ⟨s.cells, true, s.log⟩ hist) (pcompile h V s hist next)

/-- The adversary's strategy for a stream: at most `e` early sendings and at most `r` deliveries
of attempts and own sendings on a path. `send n j`: the sender seals block number `j` of its stream
under piece `n`; the continuation receives the packet. `deliver n p`: the packet `p` is brought
to the receiver of piece `n`; the continuation receives the answer. `emit i`: Alice sends an
attempt under mask `i`; the continuation receives nothing. `land i`: the attempt under mask `i`
is delivered to Bob: the attack, the rule `echo` and the continuation are those of
`Retry.Data.Plan.attempt`. `solo`: the adversary's own sending. There are no texts in the
strategy: they are given by the stream. If there is no attempt under number `i` in flight, the
step `land i` sends and delivers it at the same moment; the branch `idle` is taken if Alice has
no mask either. If the sender has no piece `n` or there is no block `j` in the stream, the step
`send n j` seals nothing, and the continuation receives the zero packet. -/
inductive LPlan (d v w c m : Nat) : Nat → Nat → Type where
  | done {e r : Nat} : LPlan d v w c m e r
  | send {e r : Nat} (n : Nat) (j : Nat) (next : Packet d v → LPlan d v w c m e r) :
      LPlan d v w c m e r
  | deliver {e r : Nat} (n : Nat) (packet : Packet d v) (next : Bool → LPlan d v w c m e r) :
      LPlan d v w c m e r
  | emit {e r : Nat} (i : Nat) (next : LPlan d v w c m e r) : LPlan d v w c m (e+1) r
  | land {e r : Nat} (i : Nat) (attack : Attack (((d + v) + c) + (w + w)) m w)
      (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Option (BitVec c))
      (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool →
        LPlan d v w c m e r)
      (idle : LPlan d v w c m e r) : LPlan d v w c m e (r+1)
  | solo {e r : Nat} (i : Nat) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w)
      (next : LPlan d v w c m e r) : LPlan d v w c m e (r+1)

/-- In every delivery of an attempt the adversary reads at most `m` channels out of `m + 1`. -/
def LPlan.Incomplete : {e r : Nat} → LPlan d v w c m e r → Prop
  | _, _, .done => True
  | _, _, .send _ _ next => ∀ p, (next p).Incomplete
  | _, _, .deliver _ _ next => ∀ ok, (next ok).Incomplete
  | _, _, .emit _ next => next.Incomplete
  | _, _, .land _ attack _ next idle =>
    Multipath.tapped attack.taps ≤ m ∧ (∀ vw rp ak, (next vw rp ak).Incomplete) ∧
      idle.Incomplete
  | _, _, .solo _ _ _ next => next.Incomplete

/-- The settled strategy: the sending steps are removed, the delivery of an attempt has become an
atomic attempt, and the text of block number `j` from the list `codes` is substituted in the
step `send n j`. If there is no block with such a number, the step does nothing, and the
continuation receives the zero packet. -/
def lower (codes : List (BitVec d)) : {e r : Nat} → LPlan d v w c m e r → Plan d v w c m r
  | _, _, .done => .done
  | _, _, .send n j next =>
    feed codes[j]? (fun x => .send n x (fun p => lower codes (next p)))
      (lower codes (next (0, 0)))
  | _, _, .deliver n p next => .deliver n p (fun ok => lower codes (next ok))
  | _, _, .emit _ next => lower codes next
  | _, _, .land i attack echo next idle =>
    .attempt i attack echo (fun vw rp ak => lower codes (next vw rp ak)) (lower codes idle)
  | _, _, .solo i key tg next => .solo i key tg (lower codes next)

/-- The real game for a stream: the tree `Retry.Defer.DExp` with sending and delivery steps, the
state of the game with data and the receiver's private history. The steps with data are executed
immediately, as in `pcompile`; a step `send` with a block number outside the stream does
nothing. -/
def fly (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) :
    {e r : Nat} → State d v w c m → List (BitVec d) → LPlan d v w c m e r →
      DExp ((d + v) + c) w m e r
  | _, _, s, hist, .done => .leaf (V s hist)
  | _, _, s, hist, .send n j next =>
    feed codes[j]? (fun x => fly h codes V (stepSend h n x s).2 hist (next (stepSend h n x s).1))
      (fly h codes V s hist (next (0, 0)))
  | _, _, s, hist, .deliver n p next =>
    fly h codes V (stepCheck h n p s).2 (note hist (opened h n p s))
      (next (stepCheck h n p s).1)
  | _, _, s, hist, .emit i next => .emit i (fly h codes V s hist next)
  | _, _, s, hist, .land i attack echo next idle =>
    .deliver i attack (fun vw a b => ackOf echo vw a b)
      (fun vw a b => fly h codes V
        (s.grow toBob i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b)) hist
        (next vw (replyOf vw b) (ackOf echo vw a b)))
      (fly h codes V s hist idle)
  | _, _, s, hist, .solo i key tg next =>
    .solo i key tg (V ⟨s.cells, true, s.log⟩ hist) (fly h codes V s hist next)

/-- In the strategy the sender seals only texts from the list `codes`. -/
def Fed (codes : List (BitVec d)) : {r : Nat} → Plan d v w c m r → Prop
  | _, .done => True
  | _, .send _ x next => x ∈ codes ∧ ∀ p, Fed codes (next p)
  | _, .deliver _ _ next => ∀ ok, Fed codes (next ok)
  | _, .attempt _ _ _ next idle => (∀ vw rp ak, Fed codes (next vw rp ak)) ∧ Fed codes idle
  | _, .solo _ _ _ next => Fed codes next

/-- The settled strategy seals only texts of the stream. -/
theorem fed_lower (codes : List (BitVec d)) :
    ∀ {e r : Nat} (P : LPlan d v w c m e r), Fed codes (lower codes P)
  | _, _, .done => trivial
  | _, _, .send n j next => by
    show Fed codes (feed codes[j]? (fun x => Plan.send n x (fun p => lower codes (next p)))
      (lower codes (next (0, 0))))
    cases hj : codes[j]? with
    | none => exact fed_lower codes (next (0, 0))
    | some x => exact ⟨List.mem_of_getElem? hj, fun p => fed_lower codes (next p)⟩
  | _, _, .deliver _ _ next => fun ok => fed_lower codes (next ok)
  | _, _, .emit _ next => fed_lower codes next
  | _, _, .land _ _ _ next idle =>
    ⟨fun vw rp ak => fed_lower codes (next vw rp ak), fed_lower codes idle⟩
  | _, _, .solo _ _ _ next => fed_lower codes next

/-- The settled strategy reads the same number of channels in each attempt. -/
theorem lower_incomplete (codes : List (BitVec d)) :
    ∀ {e r : Nat} (P : LPlan d v w c m e r), P.Incomplete → (lower codes P).Incomplete
  | _, _, .done, _ => trivial
  | _, _, .send n j next, inc => by
    show Plan.Incomplete (feed codes[j]? (fun x => Plan.send n x (fun p => lower codes (next p)))
      (lower codes (next (0, 0))))
    cases codes[j]? with
    | none => exact lower_incomplete codes (next (0, 0)) (inc (0, 0))
    | some x => exact fun p => lower_incomplete codes (next p) (inc p)
  | _, _, .deliver _ _ next, inc => fun ok => lower_incomplete codes (next ok) (inc ok)
  | _, _, .emit _ next, inc => lower_incomplete codes next inc
  | _, _, .land _ _ _ next idle, inc =>
    ⟨inc.1, fun vw rp ak => lower_incomplete codes (next vw rp ak) (inc.2.1 vw rp ak),
      lower_incomplete codes idle inc.2.2⟩
  | _, _, .solo _ _ _ next, inc => lower_incomplete codes next inc

/-- The settled tree of the real game for a stream is the game of the settled strategy with the
same history and the same verdict. It holds for any strategy, state and history: this is a
property of the construction, not a condition. -/
theorem settle_fly (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool) :
    ∀ {e r : Nat} (P : LPlan d v w c m e r) (s : State d v w c m) (hist : List (BitVec d)),
      settle (fly h codes V s hist P) = pcompile h V s hist (lower codes P)
  | _, _, .done, _, _ => rfl
  | _, _, .send n j next, s, hist => by
    show settle (feed codes[j]?
        (fun x => fly h codes V (stepSend h n x s).2 hist (next (stepSend h n x s).1))
        (fly h codes V s hist (next (0, 0)))) =
      pcompile h V s hist (feed codes[j]?
        (fun x => Plan.send n x (fun p => lower codes (next p))) (lower codes (next (0, 0))))
    cases codes[j]? with
    | none => exact settle_fly h codes V (next (0, 0)) s hist
    | some x => exact settle_fly h codes V (next _) _ hist
  | _, _, .deliver _ _ next, _, _ => settle_fly h codes V (next _) _ _
  | _, _, .emit _ next, s, hist => settle_fly h codes V next s hist
  | _, _, .land i attack echo next idle, s, hist => by
    show Exp.round i attack (fun vw a b => ackOf echo vw a b)
        (fun vw a b => settle (fly h codes V
          (s.grow toBob i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b)) hist
          (next vw (replyOf vw b) (ackOf echo vw a b))))
        (settle (fly h codes V s hist idle)) =
      Exp.round i attack (fun vw a b => ackOf echo vw a b)
        (fun vw a b => pcompile h V
          (s.grow toBob i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b)) hist
          (lower codes (next vw (replyOf vw b) (ackOf echo vw a b))))
        (pcompile h V s hist (lower codes idle))
    rw [settle_fly h codes V idle s hist]
    congr 1
    funext vw a b
    exact settle_fly h codes V (next _ _ _) _ hist
  | _, _, .solo i key tg next, s, hist => by
    show Exp.solo i key tg (V ⟨s.cells, true, s.log⟩ hist) (settle (fly h codes V s hist next)) =
      Exp.solo i key tg (V ⟨s.cells, true, s.log⟩ hist) (pcompile h V s hist (lower codes next))
    rw [settle_fly h codes V next s hist]

/-! ## Invariant -/

/-- After a step by number, every element of the list is the former one or the result of the step
over a former one. -/
theorem mem_modifyAt {α β : Type} (f : α → β × α) (dflt : β) :
    ∀ (n : Nat) (l : List α) (x : α), x ∈ (modifyAt f dflt n l).2 →
      x ∈ l ∨ ∃ a, a ∈ l ∧ x = (f a).2
  | n, [], x, hx => by
    cases n <;> exact nomatch hx
  | 0, a :: as, x, hx => by
    have hx' : x ∈ (f a).2 :: as := hx
    rcases List.mem_cons.mp hx' with e | e
    · exact Or.inr ⟨a, List.mem_cons_self, e⟩
    · exact Or.inl (List.mem_cons_of_mem a e)
  | n+1, a :: as, x, hx => by
    have hx' : x ∈ a :: (modifyAt f dflt n as).2 := hx
    rcases List.mem_cons.mp hx' with e | e
    · rw [e]
      exact Or.inl List.mem_cons_self
    · rcases mem_modifyAt f dflt n as x e with mm | ⟨b, hb, eb⟩
      · exact Or.inl (List.mem_cons_of_mem a mm)
      · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, eb⟩

/-- The result of a step by number is the result of the function on the element with that
number. -/
theorem modifyAt_fst {α β : Type} (f : α → β × α) (dflt : β) :
    ∀ (n : Nat) (l : List α) (a : α), getAt n l = some a → (modifyAt f dflt n l).1 = (f a).1
  | n, [], _, hg => by
    cases n <;> exact nomatch hg
  | 0, b :: _, a, hg => by
    have e : b = a := Option.some.inj hg
    rw [← e]
    rfl
  | n+1, _ :: as, a, hg => modifyAt_fst f dflt n as a hg

/-- The element with the given number belongs to the list. -/
theorem getAt_mem {α : Type} : ∀ (n : Nat) (l : List α) (a : α), getAt n l = some a → a ∈ l
  | n, [], _, hg => by
    cases n <;> exact nomatch hg
  | 0, b :: _, a, hg => by
    have e : b = a := Option.some.inj hg
    rw [← e]
    exact List.mem_cons_self
  | n+1, b :: as, a, hg => List.mem_cons_of_mem b (getAt_mem n as a hg)

/-- After sealing text `x`, the cell records either it or what was there before. -/
theorem sendCell_msg (h : BitVec d → BitVec v) (x : BitVec d) (cell : Cell d v) (y : BitVec d)
    (hy : (sendCell h x cell).2.msg = some y) : y = x ∨ cell.msg = some y := by
  unfold sendCell at hy
  cases hs : cell.snd with
  | none =>
    rw [hs] at hy
    exact Or.inr hy
  | some k =>
    rw [hs] at hy
    exact Or.inl (Option.some.inj hy).symm

/-- Checking a packet does not change the record of the text sealed by the sender. -/
theorem checkCell_msg (h : BitVec d → BitVec v) (p : Packet d v) (cell : Cell d v) :
    (checkCell h p cell).2.msg = cell.msg := by
  unfold checkCell
  cases cell.rcv <;> rfl

/-- If the receiver opened text `y` and the check step did not mark a forgery, then `y` is the
text that the sender sealed in this cell. -/
theorem clean_open (h : BitVec d → BitVec v) (p : Packet d v) (cell : Cell d v)
    (k : BitVec (d + v)) (y : BitVec d) (hr : cell.rcv = some k)
    (ho : openPacket h k p = some y) (flag : (checkCell h p cell).1.2 = false) :
    cell.msg = some y := by
  cases hv : verify h k p with
  | false =>
    have e : openPacket h k p = none := by
      unfold openPacket
      rw [hv]
      rfl
    rw [e] at ho
    exact nomatch ho
  | true =>
    have ey : p.1 ^^^ outOf k = y := by
      unfold openPacket at ho
      rw [ite_eq_left hv] at ho
      exact Option.some.inj ho
    have u : (checkCell h p cell).1.2 = (verify h k p && (match cell.msg with
        | none => true
        | some x => decide (p.1 ^^^ outOf k ≠ x))) := by
      unfold checkCell
      rw [hr]
      rfl
    rw [u, hv] at flag
    cases hm : cell.msg with
    | none =>
      rw [hm] at flag
      exact nomatch flag
    | some x =>
      rw [hm] at flag
      have f : decide (p.1 ^^^ outOf k ≠ x) = false := flag
      have e : p.1 ^^^ outOf k = x := Decidable.not_not.mp (of_decide_eq_false f)
      rw [← e, ey]

/-- An opened text exists only if the cell exists, the receiver has the piece, and the packet is
opened by this piece. -/
theorem opened_some (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m)
    (y : BitVec d) (ho : opened h n p s = some y) :
    ∃ cell k, getAt n s.cells = some cell ∧ cell.rcv = some k ∧ openPacket h k p = some y := by
  unfold opened at ho
  cases hg : getAt n s.cells with
  | none =>
    rw [hg] at ho
    exact nomatch ho
  | some cell =>
    rw [hg] at ho
    have ho1 : (cell.rcv.bind fun k => openPacket h k p) = some y := ho
    cases hr : cell.rcv with
    | none =>
      rw [hr] at ho1
      exact nomatch ho1
    | some k =>
      rw [hr] at ho1
      exact ⟨cell, k, rfl, hr, ho1⟩

/-- The invariant of the game for a stream with texts `codes`: in every cell the sender has
sealed only a text from `codes`; as long as there has been no bad outcome, every text of the
receiver's history is from `codes`. -/
def Inv (codes : List (BitVec d)) (s : State d v w c m) (hist : List (BitVec d)) : Prop :=
  (∀ cell, cell ∈ s.cells → ∀ x, cell.msg = some x → x ∈ codes) ∧
    (s.bad = false → ∀ x, x ∈ hist → x ∈ codes)

/-- At the start of the game the invariant holds. -/
theorem inv_start (codes : List (BitVec d)) :
    Inv codes (State.start : State d v w c m) [] :=
  ⟨fun _ hc => (nomatch hc), fun _ _ hx => (nomatch hx)⟩

/-- Sealing a text of the stream preserves the invariant. -/
theorem inv_send (codes : List (BitVec d)) (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d)
    (hx : x ∈ codes) (s : State d v w c m) (hist : List (BitVec d)) (inv : Inv codes s hist) :
    Inv codes (stepSend h n x s).2 hist := by
  refine ⟨?_, inv.2⟩
  intro cell hc y hy
  have hc' : cell ∈ (modifyAt (sendCell h x) (0, 0) n s.cells).2 := hc
  rcases mem_modifyAt (sendCell h x) (0, 0) n s.cells cell hc' with mm | ⟨a, ha, ea⟩
  · exact inv.1 cell mm y hy
  · rw [ea] at hy
    rcases sendCell_msg h x a y hy with e | e
    · rw [e]
      exact hx
    · exact inv.1 a ha y e

/-- Checking a packet preserves the invariant: a text opened without a forgery mark is the text
sealed by the sender in this cell, that is, a text of the stream. -/
theorem inv_check (codes : List (BitVec d)) (h : BitVec d → BitVec v) (n : Nat)
    (p : Packet d v) (s : State d v w c m) (hist : List (BitVec d)) (inv : Inv codes s hist) :
    Inv codes (stepCheck h n p s).2 (note hist (opened h n p s)) := by
  refine ⟨?_, ?_⟩
  · intro cell hc y hy
    have hc' : cell ∈ (modifyAt (checkCell h p) (false, false) n s.cells).2 := hc
    rcases mem_modifyAt (checkCell h p) (false, false) n s.cells cell hc' with mm | ⟨a, ha, ea⟩
    · exact inv.1 cell mm y hy
    · rw [ea, checkCell_msg] at hy
      exact inv.1 a ha y hy
  · intro hb x hx
    have hb' : (s.bad || (modifyAt (checkCell h p) (false, false) n s.cells).1.2) = false := hb
    have b0 : s.bad = false := by
      cases hs : s.bad with
      | false => rfl
      | true =>
        rw [hs] at hb'
        exact nomatch hb'
    have f0 : (modifyAt (checkCell h p) (false, false) n s.cells).1.2 = false := by
      rw [b0] at hb'
      exact hb'
    cases ho : opened h n p s with
    | none =>
      rw [ho] at hx
      exact inv.2 b0 x hx
    | some y =>
      rw [ho] at hx
      have hx' : x ∈ hist ++ [y] := hx
      rcases List.mem_append.mp hx' with mm | mm
      · exact inv.2 b0 x mm
      · have e : x = y := List.mem_singleton.mp mm
        rw [e]
        obtain ⟨cell, k, hg, hr, hk⟩ := opened_some h n p s y ho
        have fl : (checkCell h p cell).1.2 = false := by
          rw [← modifyAt_fst (checkCell h p) (false, false) n s.cells cell hg]
          exact f0
        exact inv.1 cell (getAt_mem n s.cells cell hg) y (clean_open h p cell k y hr hk fl)

/-- A new piece of an attempt preserves the invariant: nothing has been sealed in it yet. -/
theorem inv_grow (codes : List (BitVec d)) (i : Nat) (s : State d v w c m)
    (t : Tried d v w c m) (ca cb : BitVec (d + v)) (hist : List (BitVec d))
    (inv : Inv codes s hist) : Inv codes (s.grow toBob i t ca cb) hist := by
  refine ⟨?_, inv.2⟩
  intro cell hc y hy
  have hc' : cell ∈ s.cells ++ [newChunk true t.ack t.view.2.2 ca cb] := hc
  rcases List.mem_append.mp hc' with mm | mm
  · exact inv.1 cell mm y hy
  · have e : cell = newChunk true t.ack t.view.2.2 ca cb := List.mem_singleton.mp mm
    rw [e] at hy
    exact nomatch hy

/-- Let the verdict `V` not fire when there is no bad outcome and all the texts of the history
are texts from `codes`. Then for a strategy that seals only texts from `codes` (`Fed`), from a
state with the invariant `Inv`, for a given hash key and supply of masks, the number of variants
with the verdict `V` is at most the number of variants with a bad outcome in the game of
`RetryData.lean`. -/
theorem pcompile_le {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (V : State d v w c m → List (BitVec d) → Bool)
    (hV : ∀ s hist, s.bad = false → (∀ x, x ∈ hist → x ∈ codes) → V s hist = false) (k : K) :
    ∀ {r : Nat} (plan : Plan d v w c m r) (s : State d v w c m) (hist : List (BitVec d))
      (pool : List (MCell w)), Fed codes plan → Inv codes s hist →
      realX hash (pcompile h V s hist plan) k pool ≤
        realX hash (compile h toBob badV s plan) k pool
  | r, .done, s, hist, pool, _, inv => by
    show (if V s hist then 1 else 0) * _ ≤ (if s.bad then 1 else 0) * _
    apply Nat.mul_le_mul_right
    cases hv : V s hist with
    | false => exact Nat.zero_le _
    | true =>
      cases hb : s.bad with
      | true => exact Nat.le_refl _
      | false =>
        rw [hV s hist hb (inv.2 hb)] at hv
        exact nomatch hv
  | _, .send n x next, s, hist, pool, fed, inv =>
    pcompile_le hash h codes V hV k (next _) _ hist pool (fed.2 _)
      (inv_send codes h n x fed.1 s hist inv)
  | _, .deliver n p next, s, hist, pool, fed, inv =>
    pcompile_le hash h codes V hV k (next _) _ _ pool (fed _) (inv_check codes h n p s hist inv)
  | _, .attempt i attack echo next idle, s, hist, pool, fed, inv => by
    show realX hash (Exp.round i attack (fun vw a b => ackOf echo vw a b)
        (fun vw a b => pcompile h V
          (s.grow toBob i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b)) hist
          (next vw (replyOf vw b) (ackOf echo vw a b)))
        (pcompile h V s hist idle)) k pool ≤
      realX hash (Exp.round i attack (fun vw a b => ackOf echo vw a b)
        (fun vw a b => compile h toBob badV
          (s.grow toBob i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
          (next vw (replyOf vw b) (ackOf echo vw a b)))
        (compile h toBob badV s idle)) k pool
    rw [realX_round, realX_round]
    apply tryRound_mono
    · intro rs vw y z
      exact pcompile_le hash h codes V hV k (next _ _ _) _ hist _ (fed.1 _ _ _)
        (inv_grow codes i s _ _ _ hist inv)
    · intro rs
      exact Nat.mul_le_mul_left _ (pcompile_le hash h codes V hV k idle s hist rs fed.2 inv)
  | r+1, .solo i key tg next, s, hist, pool, fed, inv => by
    show realX hash (Exp.solo i key tg (V ⟨s.cells, true, s.log⟩ hist)
        (pcompile h V s hist next)) k pool ≤
      realX hash (Exp.solo i key tg (badV (⟨s.cells, true, s.log⟩ : State d v w c m))
        (compile h toBob badV s next)) k pool
    rw [realX_solo, realX_solo]
    apply trySolo_mono
    · apply Nat.mul_le_mul_right
      show (if V ⟨s.cells, true, s.log⟩ hist then 1 else 0) ≤ 1
      cases V ⟨s.cells, true, s.log⟩ hist
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    · intro rs
      exact Nat.mul_le_mul_left _ (pcompile_le hash h codes V hV k next s hist rs fed inv)

end Game

/-! ## Bytes and text -/

section Bytes

/-- The value of a list of bytes is less than `256` to the power of its length. -/
theorem lowValue_lt (bs : List (BitVec 8)) : lowValue bs < 256^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.isLt
    simp only [lowValue, List.length_cons, Nat.pow_succ]
    omega

/-- The bytes of the value of a list are the list itself. -/
theorem lowBytes_lowValue (bs : List (BitVec 8)) : lowBytes bs.length (lowValue bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.isLt
    have hd : (b.toNat + 256 * lowValue bs) / 256 = lowValue bs := by omega
    show BitVec.ofNat 8 (b.toNat + 256 * lowValue bs) ::
      lowBytes bs.length ((b.toNat + 256 * lowValue bs) / 256) = b :: bs
    rw [hd, ih]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    show (b.toNat + 256 * lowValue bs) % 256 = b.toNat
    omega

/-- The text of the game of `size` bytes: the first byte of the list is the most significant. -/
def textOf (size : Nat) (l : List (BitVec 8)) : BitVec (8 * size) :=
  BitVec.ofNat (8 * size) (lowValue l.reverse)

/-- The bytes of the text of the game, the most significant first. -/
def bytesOf (size : Nat) (x : BitVec (8 * size)) : List (BitVec 8) :=
  (lowBytes size x.toNat).reverse

/-- A list of `size` bytes written into the text is read back from it unchanged. -/
theorem bytes_text (size : Nat) (l : List (BitVec 8)) (len : l.length = size) :
    bytesOf size (textOf size l) = l := by
  have lt : lowValue l.reverse < 2^(8 * size) := by
    have h := lowValue_lt l.reverse
    rw [List.length_reverse, len] at h
    have e : (2 : Nat)^(8 * size) = 256^size := by rw [Nat.pow_mul]
    rw [e]
    exact h
  unfold bytesOf textOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have e := lowBytes_lowValue l.reverse
  rw [List.length_reverse, len] at e
  rw [e, List.reverse_reverse]

/-- The text of the game with which the sender seals a block: the code of the block
`Records.encode` as a string of bits. -/
def code (size : Nat) (b : Records.Block (BitVec 8)) : BitVec (8 * size) :=
  textOf size (Records.encode size b)

/-- The texts of all blocks of the stream in the order of their numbers. -/
def codes (size : Nat) (files : List (List (List (BitVec 8)))) : List (BitVec (8 * size)) :=
  (Records.sent files).map (code size)

/-- The records that the receiver releases from its history of opened texts: the texts are
translated into bytes, parsed into blocks (a text that cannot be parsed is skipped) and
assembled by the rule `Records.released`. -/
def published (size : Nat) (hist : List (BitVec (8 * size))) : List (List (BitVec 8)) :=
  Records.released (Records.parsed size (hist.map (bytesOf size)))

/-- The condition on the stream: for each block the number is less than `2^32`, the body is
shorter than `2^15` bytes and together with the six bytes of the header fits in `size` bytes. -/
def Fits (size : Nat) (files : List (List (List (BitVec 8)))) : Prop :=
  ∀ b, b ∈ Records.sent files →
    b.seq < 4294967296 ∧ b.body.length + 6 ≤ size ∧ b.body.length < 32768

/-- The code of a block whose body fits occupies exactly `size` bytes. -/
theorem encode_length (size : Nat) (b : Records.Block (BitVec 8))
    (fit : b.body.length + 6 ≤ size) : (Records.encode size b).length = size := by
  unfold Records.encode
  simp only [List.length_cons, List.length_append, List.length_replicate]
  omega

/-- The bytes of the text of a block are its code. -/
theorem bytes_code (size : Nat) (b : Records.Block (BitVec 8))
    (fit : b.body.length + 6 ≤ size) : bytesOf size (code size b) = Records.encode size b :=
  bytes_text size _ (encode_length size b fit)

/-- The event of a wrong publication: the list of records released by the receiver from its
history is not a prefix of the list of records of the stream. The verdict does not depend on
the state of the game. -/
def wrongV {v w c m : Nat} (size : Nat) (files : List (List (List (BitVec 8))))
    (_ : State (8 * size) v w c m) (hist : List (BitVec (8 * size))) : Bool :=
  !(published size hist).isPrefixOf (files.map List.flatten)

/-- If every text in the receiver's history is the text of one of the blocks of the stream, the
released records form a prefix of the list of records of the stream. -/
theorem published_prefix (size : Nat) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (hist : List (BitVec (8 * size)))
    (clean : ∀ x, x ∈ hist → x ∈ codes size files) :
    published size hist <+: files.map List.flatten := by
  apply Records.texts_sound size files _ fits
  intro t ht
  obtain ⟨x, hx, e⟩ := List.mem_map.mp ht
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp (clean x hx)
  refine ⟨b, hb, ?_⟩
  rw [← e, ← eb]
  exact bytes_code size b (fits b hb).2.1

/-- As long as every text in the history is a text of the stream, there is no wrong
publication. -/
theorem wrong_clean {v w c m : Nat} (size : Nat) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (s : State (8 * size) v w c m) (hist : List (BitVec (8 * size)))
    (clean : ∀ x, x ∈ hist → x ∈ codes size files) : wrongV size files s hist = false := by
  unfold wrongV
  rw [List.isPrefixOf_iff_prefix.mpr (published_prefix size files fits hist clean)]
  rfl

/-- The event in the bounds: a wrong publication or a bad outcome of the game. After an accepted own
sending of the adversary the game does not continue, and what the receiver would release next is not
played out by the model; therefore such variants are counted entirely. -/
def failV {v w c m : Nat} (size : Nat) (files : List (List (List (BitVec 8))))
    (s : State (8 * size) v w c m) (hist : List (BitVec (8 * size))) : Bool :=
  wrongV size files s hist || s.bad

/-- As long as there is no bad outcome and every text in the history is a text of the stream,
the event `failV` does not occur. -/
theorem fail_clean {v w c m : Nat} (size : Nat) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (s : State (8 * size) v w c m) (hist : List (BitVec (8 * size)))
    (hb : s.bad = false) (clean : ∀ x, x ∈ hist → x ∈ codes size files) :
    failV size files s hist = false := by
  unfold failV
  rw [wrong_clean size files fits s hist clean, hb]
  rfl

end Bytes

/-! ## A wrong publication implies a bad outcome -/

section Main

variable {K KD : Type} {size v w c m : Nat}

/-- A wrong publication implies a bad outcome, by execution. A stream `files` with the condition
`Fits`, any strategy `P` with sending and delivery of attempts, any round hash, any data-tag
hash, any hash key `k` and supply of masks. The number of variants of the real game with the
event `failV` - the receiver released a list of records that is not a prefix of the stream, or a
bad outcome happened - is at most the number of variants with a bad outcome in the game of the
settled strategy from `RetryData.lean`, multiplied by `roundSize^e`; the real game has
`roundSize^e` times more variants, so in fractions this event is no more frequent than a bad
outcome. In other words, there is no wrong publication without a bad outcome. A bad outcome:
the receiver accepted a packet under a piece with which the sender sealed nothing or sealed
another text, or Bob accepted an own sending of the adversary; in the latter case the game ends, and
further releases are not played out. The assumption on observations is the same as in
`Defer.lean`: before the delivery of an attempt the strategy receives no observations of it. -/
theorem publish_le_bad (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (files : List (List (List (BitVec 8))))
    (fits : Fits size files) (k : K) {e r : Nat} (P : LPlan (8 * size) v w c m e r)
    (pool : List (MCell w)) :
    flyX hash (fly h (codes size files) (failV size files) State.start [] P) k pool
        (noFlights _ _ _) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        realX hash (compile h toBob badV State.start (lower (codes size files) P)) k pool := by
  rw [defer_exact, settle_fly]
  exact Nat.mul_le_mul_left _ (pcompile_le hash h (codes size files) (failV size files)
    (fun s hist hb clean => fail_clean size files fits s hist hb clean) k _ State.start [] pool
    (fed_lower _ P) (inv_start _))

/-- A bound on the probability of a wrong publication for one session with a ready shared secret
of `p` shared masks. The round hash is an exact XOR-universal family, the data-tag hash is a
family with bound `bound`; the hash keys, the supply of masks and Alice's randomness are uniform
and independent. The strategy `P` is arbitrary and in every delivery of an attempt reads at most
`m` channels out of `m + 1`. The fraction of variants with the event `failV` - the receiver
released a list of records that is not a prefix of the stream `files`, or a bad outcome of the
game happened - is at most
`r · bound / dkeys.length + 4r · (1 / 2^(8·size+v+c+2w) + share / keys.length)`, where `r` is
the bound on the number of deliveries of attempts and own sendings of the adversary on each path.
The inequality is written in counts: on the left the count of the real game with the former
factors, on the right the former right-hand side multiplied by `roundSize^e`. The model and the
assumptions are listed in the header of the module. -/
theorem publish_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec (8 * size) → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v)
    (files : List (List (List (BitVec 8)))) (fits : Fits size files) (p : Nat) {e r : Nat}
    (P : LPlan (8 * size) v w c m e r) (incomplete : P.Incomplete) :
    (keys.length * 2^(((8 * size + v) + c) + (w + w)))^r * (2^((8 * size + v) + c))^r *
        mass dkeys (fun kd => flySum keys hash (start p)
          (fly (dhash kd) (codes size files) (failV size files) State.start [] P)) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e *
        ((keys.length * 2^(((8 * size + v) + c) + (w + w)))^r *
            (keys.length * (cellsSize (mconc w) (start p) *
              (r * bound * vol (8 * size) v w c m r))) +
          dkeys.length *
            (cellsSize (mconc w) (start p) * slack keys share ((8 * size + v) + c) w m r)) := by
  have each : ∀ kd, flySum keys hash (start p)
      (fly (dhash kd) (codes size files) (failV size files) State.start [] P) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e * realSum keys hash (start p)
        (compile (dhash kd) toBob badV State.start (lower (codes size files) P)) := by
    intro kd
    unfold flySum realSum
    rw [← mass_scale_left]
    apply mass_mono
    intro k
    rw [← Confirm.Loss.cellsSum_scale_left]
    apply Confirm.Loss.cellsSum_mono
    intro pool
    exact publish_le_bad hash (dhash kd) files fits k P pool
  have summed : mass dkeys (fun kd => flySum keys hash (start p)
      (fly (dhash kd) (codes size files) (failV size files) State.start [] P)) ≤
      (roundSize (((8 * size + v) + c) + (w + w)) m)^e * mass dkeys (fun kd =>
        realSum keys hash (start p)
          (compile (dhash kd) toBob badV State.start (lower (codes size files) P))) := by
    rw [← mass_scale_left]
    exact mass_mono _ each
  have old := retry_forgery_bound xu axu big toBob (start p) (lower (codes size files) P)
    (lower_incomplete _ P incomplete)
  have step1 := Nat.mul_le_mul_left
    ((keys.length * 2^(((8 * size + v) + c) + (w + w)))^r * (2^((8 * size + v) + c))^r) summed
  have step2 := Nat.mul_le_mul_left ((roundSize (((8 * size + v) + c) + (w + w)) m)^e) old
  have el : ∀ A B R X : Nat, A * B * (R * X) = R * (A * B * X) := by
    intro A B R X
    ac_rfl
  rw [el] at step1
  exact Nat.le_trans step1 step2

end Main

/-! ## The Toeplitz profile -/

section Profile

variable {s v w c m : Nat}

/-- The message length of the round hash, minus one bit, for a block of `s + 1` bytes. -/
abbrev pubBits (s v w c : Nat) : Nat := ((8 * (s+1) + v) + c) + ((w+1) + w)

/-- The keys of the round hash for the Toeplitz profile: all lists of
`8(s+1) + v + c + 2(w+1) + w` bits. -/
abbrev pubKeys (s v w c : Nat) : List (List Bool) :=
  Toeplitz.lists (pubBits s v w c + (w+1))

/-- The keys of the data-tag hash for the Toeplitz profile: all lists of `8(s+1) - 1 + v`
bits. -/
abbrev pubDataKeys (s v : Nat) : List (List Bool) := Toeplitz.lists ((8 * s + 7) + v)

/-- A bound on the probability of a wrong publication for the Toeplitz profile. A block of
`s + 1` bytes, a data tag of `v` bits, a round tag of `w + 1` bits, a confirmation string of `c`
bits; both hashes are Toeplitz, the keys are uniform and unknown to the adversary; at the start
there are `p` shared masks. For any stream `files` with the condition `Fits` and any strategy
`P` that in every delivery of an attempt reads at most `m` channels out of `m + 1`, the
fraction of variants with the event `failV` - the receiver released a list of records that is
not a prefix of the stream, or a bad outcome of the game happened - is at most
`r / 2^v + 4r · (1 / 2^(8(s+1)+v+c+2(w+1)) + 1 / 2^(w+1))`. Here `r` is the bound on the number
of steps `land` and `solo` on each path: deliveries of attempts to Bob and own sendings of the
adversary; sendings, sealing of blocks and deliveries of data packets are not included in it. For
the bench profile `IC-PILOT-2` (Toeplitz hash, `s + 1 = 1024`, `v = c = w + 1 = 64`) this is at most
`5r / 2^64` plus the summand `r / 2^8446`. The profile `IC-PILOT-1` with a matrix hash is not named
by this theorem; `publish_bound` with a matrix family is suitable for it, and there is no separate
theorem. The model and the assumptions are listed in the header of the module; among them: the
shared secret is already loaded, before the delivery of an attempt the strategy receives no
observations of it, and confirmation is part of the delivery of an attempt. -/
theorem toeplitz_publish (files : List (List (List (BitVec 8)))) (fits : Fits (s+1) files)
    (p : Nat) {e r : Nat} (P : LPlan (8 * (s+1)) v (w+1) c m e r) (incomplete : P.Incomplete) :
    ((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
        (2^((8 * (s+1) + v) + c))^r *
        mass (pubDataKeys s v) (fun kd => flySum (pubKeys s v w c) (Toeplitz.hash (w+1))
          (start p) (fly (Toeplitz.hash v kd) (codes (s+1) files) (failV (s+1) files)
            State.start [] P)) ≤
      (roundSize (((8 * (s+1) + v) + c) + ((w+1) + (w+1))) m)^e *
        (((pubKeys s v w c).length * 2^(((8 * (s+1) + v) + c) + ((w+1) + (w+1))))^r *
            ((pubKeys s v w c).length * (cellsSize (mconc (w+1)) (start p) *
              (r * 2^(8 * s + 7) * vol (8 * (s+1)) v (w+1) c m r))) +
          (pubDataKeys s v).length * (cellsSize (mconc (w+1)) (start p) *
            slack (pubKeys s v w c) (2^(pubBits s v w c)) ((8 * (s+1) + v) + c) (w+1) m r)) :=
  publish_bound (Toeplitz.exact_xu (w+1) (pubBits s v w c)) (Toeplitz.axu v (8 * s + 7))
    (by rw [Toeplitz.lists_length, Nat.pow_add]; exact Nat.le_refl _) files fits p P incomplete

end Profile

/-! ## A play without interference -/

section Honest

open Multipath (split observe)

variable {K : Type} {g w m : Nat}

/-- An attempt without interference under a shared mask: if the count after it is zero for any
round key and any splitting masks, then the count together with it is zero. -/
theorem honest_zero (hash : K → BitVec (g + (w + w)) → BitVec w) (taps : Tape Bool (m+1))
    {r : Nat} (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r) (idle : Exp g w m r)
    (k : K) (pre post : List (MCell w)) (x : BitVec w)
    (zero : ∀ (key : BitVec (g + (w + w))) (masks : Tape (BitVec (g + (w + w))) m),
      realX hash
        (next (observe taps (split key masks), tag (hash k) x key, true) (outOf key)
          (outOf key)) k
        (grown (pre ++ (none, none) :: post)
          (ack (observe taps (split key masks), tag (hash k) x key, true) (outOf key)
            (outOf key)) true key key) = 0) :
    realX hash (.round pre.length (Attack.passive taps) ack next idle) k
      (pre ++ (some x, some x) :: post) = 0 := by
  rw [honest_round_step]
  rw [mass_congr _ (fun key => mass_congr _ (fun masks => zero key masks))]
  rw [mass_congr _ (fun _ => mass_const _ 0), mass_const, Nat.mul_zero, Nat.mul_zero]

end Honest

section Demo

open Multipath (split observe)

variable {K : Type} {d v w c m : Nat}

/-- If Bob accepted a round with Alice's key and his string was brought to Alice unchanged,
Alice receives the confirmation. -/
theorem ack_honest (o : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1))
    (t : BitVec w) (a : BitVec ((d + v) + c)) :
    ackOf (fun (_ : View (((d + v) + c) + (w + w)) m w) rp => rp) (o, t, true) a a = true := by
  unfold ackOf replyOf
  exact decide_eq_true rfl

/-- An attempt without interference under a shared mask in the game with a private history: Bob
accepts it, Alice receives the confirmation, the pieces of the two sides are equal. If the count
after it is zero for any round key, then the count together with it is zero. -/
theorem honest_attempt_zero (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (V : State d v w c m → List (BitVec d) → Bool)
    (taps : Tape Bool (m+1)) {r : Nat} (s : State d v w c m) (hist : List (BitVec d))
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool → Plan d v w c m r)
    (idle : Plan d v w c m r) (k : K) (pre post : List (MCell w)) (x : BitVec w)
    (zero : ∀ (o : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1)) (t : BitVec w)
      (key : BitVec (((d + v) + c) + (w + w))),
      realX hash (pcompile h V
        (s.grow toBob pre.length ⟨(o, t, true), some (confOf (outOf key)), true⟩
          (chunkOf (outOf key)) (chunkOf (outOf key))) hist
        (next (o, t, true) (some (confOf (outOf key))) true)) k
        (grown (pre ++ (none, none) :: post) true true key key) = 0) :
    realX hash (pcompile h V s hist
      (.attempt pre.length (Attack.passive taps) (fun _ rp => rp) next idle)) k
      (pre ++ (some x, some x) :: post) = 0 := by
  refine honest_zero hash taps _ _ _ k pre post x ?_
  intro key masks
  show realX hash (pcompile h V
      (s.grow toBob pre.length ⟨(observe taps (split key masks), tag (hash k) x key, true),
        some (confOf (outOf key)),
        ackOf (fun _ rp => rp) (observe taps (split key masks), tag (hash k) x key, true)
          (outOf key) (outOf key)⟩ (chunkOf (outOf key)) (chunkOf (outOf key))) hist
      (next (observe taps (split key masks), tag (hash k) x key, true)
        (some (confOf (outOf key)))
        (ackOf (fun _ rp => rp) (observe taps (split key masks), tag (hash k) x key, true)
          (outOf key) (outOf key)))) k
      (grown (pre ++ (none, none) :: post)
        (ackOf (fun _ rp => rp) (observe taps (split key masks), tag (hash k) x key, true)
          (outOf key) (outOf key)) true key key) = 0
  rw [ack_honest]
  exact zero _ _ key

end Demo

section Example

variable {K : Type} {size v w c m : Nat}

/-- Two attempts are sent in a row and delivered in the reverse order; then two blocks of the
stream are sealed under the pieces in the reverse order, and the data frames are brought in the
reverse order. -/
def demoSwap (size : Nat) (taps : Tape Bool (m+1)) : LPlan (8 * size) v w c m 2 2 :=
  .emit 0 (.emit 1
    (.land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ _ =>
      .land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ _ =>
        .send 1 0 (fun p0 => .send 0 1 (fun p1 =>
          .deliver 0 p1 (fun _ => .deliver 1 p0 (fun _ => .done)))))
        .done)
      .done))

/-- The same, but the frame with the first block did not reach the receiver. -/
def demoGap (size : Nat) (taps : Tape Bool (m+1)) : LPlan (8 * size) v w c m 2 2 :=
  .emit 0 (.emit 1
    (.land 1 (Attack.passive taps) (fun _ rp => rp) (fun _ _ _ =>
      .land 0 (Attack.passive taps) (fun _ rp => rp) (fun _ _ _ =>
        .send 1 0 (fun _ => .send 0 1 (fun p1 =>
          .deliver 0 p1 (fun _ => .done))))
        .done)
      .done))

/-- The verdict "the receiver released something other than what is named". -/
def otherV (size : Nat) (want : List (List (BitVec 8)))
    (_ : State (8 * size) v w c m) (hist : List (BitVec (8 * size))) : Bool :=
  decide (published size hist ≠ want)

/-- The data steps of the example `demoSwap` with two shared pieces: both packets are opened,
and the receiver's history is the second text, then the first. -/
theorem swap_data (h : BitVec (8 * size) → BitVec v) (W : List (BitVec (8 * size)) → Bool)
    (bad : Bool) (log : List (Event (8 * size) v w c m)) (u0 u1 : BitVec (8 * size + v))
    (x0 x1 : BitVec (8 * size)) :
    pcompile h (fun (_ : State (8 * size) v w c m) hist => W hist)
        ⟨[⟨some u1, some u1, none⟩, ⟨some u0, some u0, none⟩], bad, log⟩ []
        (.send 1 x0 (fun p0 => .send 0 x1 (fun p1 =>
          .deliver 0 p1 (fun _ => .deliver 1 p0 (fun _ => (Plan.done : Plan _ v w c m 0)))))) =
      Exp.leaf (W [x1, x0]) := by
  show Exp.leaf (W (note (note [] (openPacket h u1 (sealPacket h u1 x1)))
    (openPacket h u0 (sealPacket h u0 x0)))) = _
  rw [KeyUse.open_seal, KeyUse.open_seal]
  rfl

/-- The data steps of the example `demoGap`: only the packet with the second text is opened. -/
theorem gap_data (h : BitVec (8 * size) → BitVec v) (W : List (BitVec (8 * size)) → Bool)
    (bad : Bool) (log : List (Event (8 * size) v w c m)) (u0 u1 : BitVec (8 * size + v))
    (x0 x1 : BitVec (8 * size)) :
    pcompile h (fun (_ : State (8 * size) v w c m) hist => W hist)
        ⟨[⟨some u1, some u1, none⟩, ⟨some u0, some u0, none⟩], bad, log⟩ []
        (.send 1 x0 (fun _ => .send 0 x1 (fun p1 =>
          .deliver 0 p1 (fun _ => (Plan.done : Plan _ v w c m 0))))) =
      Exp.leaf (W [x1]) := by
  show Exp.leaf (W (note [] (openPacket h u1 (sealPacket h u1 x1)))) = _
  rw [KeyUse.open_seal]
  rfl

/-- From the texts of two blocks of a record, accepted in the reverse order, the receiver
releases this record. -/
theorem swap_published (size : Nat) (c0 c1 : List (BitVec 8)) (fits : Fits size [[c0, c1]]) :
    published size [code size ⟨1, true, c1⟩, code size ⟨0, false, c0⟩] = [c0 ++ c1] := by
  have m0 : (⟨0, false, c0⟩ : Records.Block (BitVec 8)) ∈ Records.sent [[c0, c1]] :=
    List.mem_cons_self
  have m1 : (⟨1, true, c1⟩ : Records.Block (BitVec 8)) ∈ Records.sent [[c0, c1]] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  show Records.released (Records.parsed size
    [bytesOf size (code size ⟨1, true, c1⟩), bytesOf size (code size ⟨0, false, c0⟩)]) = _
  rw [bytes_code size _ (fits _ m1).2.1, bytes_code size _ (fits _ m0).2.1]
  have all := Records.texts_complete size [[c0, c1]]
    [Records.encode size ⟨1, true, c1⟩, Records.encode size ⟨0, false, c0⟩] fits
    (by
      intro t ht
      rcases List.mem_cons.mp ht with e | ht
      · exact ⟨_, m1, e⟩
      · rcases List.mem_cons.mp ht with e | ht
        · exact ⟨_, m0, e⟩
        · exact nomatch ht)
    (by
      intro b hb
      have hb' : b ∈ [(⟨0, false, c0⟩ : Records.Block (BitVec 8)), ⟨1, true, c1⟩] := hb
      rcases List.mem_cons.mp hb' with e | hb'
      · rw [e]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hb' with e | hb'
        · rw [e]
          exact List.mem_cons_self
        · exact nomatch hb')
  rw [all]
  show [c0 ++ (c1 ++ [])] = [c0 ++ c1]
  rw [List.append_nil]

/-- From the text of the second block alone the receiver releases nothing. -/
theorem gap_published (size : Nat) (c0 c1 : List (BitVec 8)) (fits : Fits size [[c0, c1]]) :
    published size [code size ⟨1, true, c1⟩] = [] := by
  have m1 : (⟨1, true, c1⟩ : Records.Block (BitVec 8)) ∈ Records.sent [[c0, c1]] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have f := fits _ m1
  show Records.released (List.filterMap (Records.decode size)
    [bytesOf size (code size ⟨1, true, c1⟩)]) = _
  rw [bytes_code size _ f.2.1,
    List.filterMap_cons_some (Records.decode_encode size _ f.1 f.2.1 f.2.2)]
  rfl

/-- A substantive example. A record of two parts `c0` and `c1`. Alice sends attempts under masks
0 and 1; they are delivered to Bob in the reverse order, without edits. Then the first block is
sealed under the piece of the attempt with mask 0 (in the game this is piece number 1), the
second under the piece of the attempt with mask 1 (piece number 0), and the data frames are
brought in the reverse order. Bob's answer is brought to Alice unchanged, the attack is passive
for any set of channels read. For any round hash, hash key `k`, data-tag hash, supply of two
shared masks `a0`, `a1` and Alice's private randomness, under the condition `Fits` on the
stream, there is not a single variant in which the receiver released anything other than
exactly one record `c0 ++ c1`. -/
theorem swap_publishes (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 c1 : List (BitVec 8))
    (fits : Fits size [[c0, c1]]) (k : K) (a0 a1 : BitVec w) :
    flyX hash (fly h (codes size [[c0, c1]]) (otherV size [c0 ++ c1]) State.start []
        (demoSwap size taps)) k [(some a0, some a0), (some a1, some a1)] (noFlights _ _ _) =
      0 := by
  rw [defer_exact, settle_fly]
  suffices z : realX hash (pcompile h (otherV size [c0 ++ c1]) State.start []
      (lower (codes size [[c0, c1]]) (demoSwap size taps))) k
      [(some a0, some a0), (some a1, some a1)] = 0 by
    rw [z, Nat.mul_zero]
  refine honest_attempt_zero hash h _ taps State.start [] _ _ k [(some a0, some a0)] [] a1 ?_
  intro o1 t1 key1
  refine honest_attempt_zero hash h _ taps _ [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  show realX hash (pcompile h (fun _ hist => decide (published size hist ≠ [c0 ++ c1]))
      ⟨[⟨some (chunkOf (outOf key1)), some (chunkOf (outOf key1)), none⟩,
        ⟨some (chunkOf (outOf key0)), some (chunkOf (outOf key0)), none⟩], _, _⟩ []
      (.send 1 (code size ⟨0, false, c0⟩) (fun p0 => .send 0 (code size ⟨1, true, c1⟩)
        (fun p1 => .deliver 0 p1 (fun _ => .deliver 1 p0 (fun _ => Plan.done)))))) k _ = 0
  rw [swap_data, realX_leaf, swap_published size c0 c1 fits,
    decide_eq_false (fun ne => ne rfl)]
  exact Nat.zero_mul _

/-- An example on the boundary of completeness: the module does not promise delivery. The same
play, but the frame with block 0 did not reach the receiver, and only block 1 with the end flag
was accepted. Under the same conditions as in `swap_publishes`, there is not a single variant
in which the receiver released even one record. -/
theorem gap_holds (hash : K → BitVec (((8 * size + v) + c) + (w + w)) → BitVec w)
    (h : BitVec (8 * size) → BitVec v) (taps : Tape Bool (m+1)) (c0 c1 : List (BitVec 8))
    (fits : Fits size [[c0, c1]]) (k : K) (a0 a1 : BitVec w) :
    flyX hash (fly h (codes size [[c0, c1]]) (otherV size []) State.start []
        (demoGap size taps)) k [(some a0, some a0), (some a1, some a1)] (noFlights _ _ _) =
      0 := by
  rw [defer_exact, settle_fly]
  suffices z : realX hash (pcompile h (otherV size []) State.start []
      (lower (codes size [[c0, c1]]) (demoGap size taps))) k
      [(some a0, some a0), (some a1, some a1)] = 0 by
    rw [z, Nat.mul_zero]
  refine honest_attempt_zero hash h _ taps State.start [] _ _ k [(some a0, some a0)] [] a1 ?_
  intro o1 t1 key1
  refine honest_attempt_zero hash h _ taps _ [] _ _ k [] _ a0 ?_
  intro o0 t0 key0
  show realX hash (pcompile h (fun _ hist => decide (published size hist ≠ []))
      ⟨[⟨some (chunkOf (outOf key1)), some (chunkOf (outOf key1)), none⟩,
        ⟨some (chunkOf (outOf key0)), some (chunkOf (outOf key0)), none⟩], _, _⟩ []
      (.send 1 (code size ⟨0, false, c0⟩) (fun _ => .send 0 (code size ⟨1, true, c1⟩)
        (fun p1 => .deliver 0 p1 (fun _ => Plan.done))))) k _ = 0
  rw [gap_data, realX_leaf, gap_published size c0 c1 fits, decide_eq_false (fun ne => ne rfl)]
  exact Nat.zero_mul _

/-- An example on the boundary of the condition on the source. If the sender seals a text
outside the stream (here the code of a foreign block `⟨0, true, [9]⟩` with a stream of one
record `[1]`), the receiver releases the foreign record `[9]`, and the verdict `wrongV` is issued
without any forgery: the bad-outcome mark in the state does not change. A strategy `LPlan`
cannot express such a play; it is visible only at the level of `Retry.Data.Plan`, where the
condition `Fed` is violated. -/
theorem stray_example (h : BitVec (8 * 8) → BitVec v) (u : BitVec (8 * 8 + v)) (bad : Bool)
    (log : List (Event (8 * 8) v w c m)) :
    pcompile h (wrongV 8 [[[1]]]) ⟨[⟨some u, some u, none⟩], bad, log⟩ []
        (.send 0 (code 8 ⟨0, true, [9]⟩) (fun p => .deliver 0 p (fun _ =>
          (Plan.done : Plan _ v w c m 0)))) =
      Exp.leaf true := by
  show Exp.leaf (wrongV 8 [[[1]]] _
    (note [] (openPacket h u (sealPacket h u (code 8 ⟨0, true, [9]⟩))))) = _
  rw [KeyUse.open_seal]
  have pub : published 8 [code 8 ⟨0, true, [9]⟩] = [[9]] := by
    show Records.released (List.filterMap (Records.decode 8)
      [bytesOf 8 (code 8 ⟨0, true, [9]⟩)]) = _
    rw [bytes_code 8 _ (by decide), List.filterMap_cons_some
      (Records.decode_encode 8 _ (by decide) (by decide) (by decide))]
    rfl
  show Exp.leaf (!(published 8 [code 8 ⟨0, true, [9]⟩]).isPrefixOf
    ([[[1]]].map List.flatten)) = _
  rw [pub]
  rfl

end Example

end Publish
end Retry
