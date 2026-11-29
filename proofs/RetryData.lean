import Retry

set_option autoImplicit false

/-!
# Data over a session that survives the failure of a round

`Retry.lean` proves that the outputs of a session with a reserve of one-time masks are
indistinguishable from independent uniform ones. Here the same data game as in
`PacketLoss.lean` is placed on top of that session: key pieces carry numbers, a packet carries
the number of a piece, and the adversary controls delivery.

The output of an attempt is split into a key piece of `d + v` bits and a confirmation string of
`c` bits. Bob returns the string openly only if he accepted the round; Alice counts an attempt
as successful if her string came back. What to bring to Alice, and whether to bring anything,
is decided by the adversary (`echo`). After each attempt a piece with the next number appears:
Alice gets it if she got the confirmation, Bob gets it if he accepted the round. A piece may
end up with both parties, with one, or with neither. Who is the sender under a piece is set by
the mask number of the attempt (`dir`).

What is proved.

* `retry_forgery_bound` — a bad outcome (an accepted foreign or modified data packet, or an
  adversary's own sending accepted by Bob) occurs in at most a fraction
  `r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)` of the variants.
* `retry_secrecy` — a test on everything the adversary saw fires on two sets of messages with a
  difference of at most `8r · (1 / 2^(d+v+c+2w) + share / keys.length)` in fractions.
* `retry_false_ack_bound` — Alice counts, at least once, an attempt rejected by Bob as
  successful in at most a fraction
  `r / 2^c + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)` of the variants.
* `auth_inv`, `sec_inv`, `ideal_false_ack` — the same statements in the comparison world, for
  every round hash key and every mask reserve.
* `matrix_retry` — all three bounds for the matrix hash, in numbers.
* `honest_retry_run`, `honest_retry_zero` — a run without interference with lost attempts:
  every packet that arrives for the first time is accepted.
* `boot_retry_forgery_bound`, `boot_retry_secrecy`, `boot_honest_retry_zero` — the same for the
  whole run when the initial secret is obtained by an initial session with a broker.
* `matrix_retry_boot` — the result for the whole run with the matrix hash, in numbers.
* `demoPlan_counts`, `demoGuess_counts` — examples.

Difference from `PacketLoss.lean`. There a false confirmation was counted as a bad outcome in
full and entered the total authenticity and secrecy bounds as a term `1 / 2^c`. Here it is
described by the model: a piece obtained by only one party is accounted for like any other.
Against such a piece the adversary has at most one forgery attempt: one if the receiver has the
piece, and none if only the sender has it. The marks `rcvOnly` and `sndOnly` from
`PacketLoss.lean` here describe both a piece held only by Bob and a piece held only by Alice.
The authenticity and secrecy bounds hold for every `c`, including `c = 0`. The confirmation
string serves to make it rare that Alice takes a rejected attempt for a successful one
(`retry_false_ack_bound`).

What is assumed and where it is recorded.

* Everything that `Retry.retry_upper` assumes: an exact XOR-universal family for the round tag,
  a uniform and independent hash key, mask reserve, round keys and splitting masks; incomplete
  observation in each attempt (`Plan.Incomplete`); atomicity of an attempt, including the
  immutability of the mask number.
* The hash key of the data tag is uniform on `dkeys` and independent of the rest; for
  authenticity the family is AXU with parameter `bound`.
* The sender seals one message with one piece; the receiver checks one packet against a piece
  (`sendCell`, `checkCell` from `PacketLoss.lean`).

What is fixed by the types, and so what the adversary cannot do.

* Data steps stand between session steps, not in the middle of an attempt.
* The confirmation is part of the attempt. Alice decides immediately, before any other step,
  and compares one delivered value with her string: the adversary has one guess per attempt.
  A deferred confirmation and several candidate strings are not in the model. The term
  `r / 2^c` rests on this.
* The number of a piece is its place in the list. An attempt yields one piece and occupies one
  number, even if the piece went to nobody. A step without an attempt and an adversary's own sending
  yield no piece and occupy no number. A real protocol may name a piece by the mask number of its
  attempt; the correspondence of such names to places in the list is not stated as a theorem.
* The mask number of an attempt, and with it the direction of the piece, is chosen by the
  adversary. The direction is known to both parties in the same way.
* After an adversary's own sending accepted by Bob, the game ends and further steps are not
  modeled. In the authenticity bound this is a bad outcome; in the secrecy and false
  confirmation bounds the verdict is given on the log as of that moment. The own sending itself
  is not written to the log.
* The adversary addresses data packets by a piece number of its choice; if the sender has
  nothing to seal with, there is no packet.

What is not here. A false confirmation bound for the whole run with an initial session: it is
proved only when the shared secret is ready. An honest run in which the confirmation does not
reach Alice: in `honest_retry_run` a lost attempt is an attempt with a corrupted tag.
-/

namespace Retry
namespace Data

open WC (Tape tapes words mass tag)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu untouched Attack)
open KeyGrowth (View outOf padOf joinKey roundSize mass_split outOf_joinKey padOf_joinKey)
open KeyUse (toList Packet sealPacket verify)
open Confirm.Loss hiding State Event Plan compile compile_incomplete badV logV stepSend
  stepCheck AuthInv send_auth check_auth auth_inv SecInv send_sec check_sec sec_inv vol_succ
  ackInLog quietT compile_bad St relayThen honestL checkedBefore firstRejected wrongV Tie Hon
  hon_start hon_send hon_pass hon_again hon_push relay_keeps honest_loss_run honest_loss_zero

/-! ## The game -/

section Game

variable {d v w c m : Nat}

/-- Key piece from the output of an attempt: the high `d + v` bits. -/
def chunkOf (out : BitVec ((d + v) + c)) : BitVec (d + v) := outOf out

/-- Confirmation string from the output of an attempt: the low `c` bits. -/
def confOf (out : BitVec ((d + v) + c)) : BitVec c := padOf out

/-- What the adversary sees in an attempt: the observation of the round, the confirmation string
from Bob (present only if Bob accepted the round), and whether Alice got the confirmation. -/
structure Tried (d v w c m : Nat) where
  view : View (((d + v) + c) + (w + w)) m w
  reply : Option (BitVec c)
  ack : Bool

/-- An event seen by the adversary: an attempt or an observation in the data. -/
abbrev Event (d v w c m : Nat) : Type := Tried d v w c m ⊕ Obs d v

/-- State of the game. `cells` are the pieces of all attempts in order. `bad` records whether a
forgery has happened. `log` is everything the adversary saw, from newest to oldest. -/
structure State (d v w c m : Nat) where
  cells : List (Cell d v)
  bad : Bool
  log : List (Event d v w c m)

/-- Strategy of the adversary. The nodes `send` and `deliver` are as in `PacketLoss.lean`: send
under piece `n`, bring the receiver of piece `n` a packet. The node `attempt` is an attempt of
Alice under mask number `i`: an attack on the round, the rule `echo` (what the adversary brings
to Alice instead of Bob's answer; `none` means nothing), and a continuation that is given the
observation, Bob's string, and whether Alice got the confirmation; the branch `idle` covers the
case in which Alice has no mask under this number. The confirmation is part of the attempt:
Alice compares one delivered value with her string and decides at once, so the adversary has
one guess per attempt. The node `solo` is the adversary's own sending, which it brings to Bob
under mask number `i`. The node `done` may stand before the last step. -/
inductive Plan (d v w c m : Nat) : Nat → Type where
  | done {r : Nat} : Plan d v w c m r
  | send {r : Nat} (n : Nat) (message : BitVec d) (next : Packet d v → Plan d v w c m r) :
      Plan d v w c m r
  | deliver {r : Nat} (n : Nat) (packet : Packet d v) (next : Bool → Plan d v w c m r) :
      Plan d v w c m r
  | attempt {r : Nat} (i : Nat) (attack : Attack (((d + v) + c) + (w + w)) m w)
      (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) →
      Option (BitVec c))
      (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool →
        Plan d v w c m r)
      (idle : Plan d v w c m r) : Plan d v w c m (r+1)
  | solo {r : Nat} (i : Nat) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w)
      (next : Plan d v w c m r) : Plan d v w c m (r+1)

/-- In each attempt the adversary reads at most `m` channels out of `m + 1`. -/
def Plan.Incomplete : {r : Nat} → Plan d v w c m r → Prop
  | _, .done => True
  | _, .send _ _ next => ∀ p, (next p).Incomplete
  | _, .deliver _ _ next => ∀ ok, (next ok).Incomplete
  | _, .attempt _ attack _ next idle =>
    Multipath.tapped attack.taps ≤ m ∧ (∀ vw rp ak, (next vw rp ak).Incomplete) ∧
      idle.Incomplete
  | _, .solo _ _ _ next => next.Incomplete

/-- The same strategy with all messages replaced by zeros. -/
def Plan.blank : {r : Nat} → Plan d v w c m r → Plan d v w c m r
  | _, .done => .done
  | _, .send n _ next => .send n 0 (fun p => (next p).blank)
  | _, .deliver n p next => .deliver n p (fun ok => (next ok).blank)
  | _, .attempt i attack echo next idle =>
    .attempt i attack echo (fun vw rp ak => (next vw rp ak).blank) idle.blank
  | _, .solo i key tg next => .solo i key tg next.blank

/-- Start of the game: no pieces, no forgeries, the adversary has seen nothing. -/
def State.start : State d v w c m := ⟨[], false, []⟩

/-- The string that Bob returns openly: present only if he accepted the round. -/
def replyOf (vw : View (((d + v) + c) + (w + w)) m w) (b : BitVec ((d + v) + c)) :
    Option (BitVec c) :=
  if vw.2.2 then some (confOf b) else none

/-- Whether Alice got the confirmation: the adversary brought something, and it is her string. -/
def ackOf (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) →
      Option (BitVec c))
    (vw : View (((d + v) + c) + (w + w)) m w) (a b : BitVec ((d + v) + c)) : Bool :=
  decide (echo vw (replyOf vw b) = some (confOf a))

/-- The piece of an attempt. Alice gets her piece if she got the confirmation; Bob gets his if
he accepted the round. With `toBob` the sender under this piece is Alice, otherwise Bob. -/
def newChunk (toBob ack acc : Bool) (ca cb : BitVec (d + v)) : Cell d v :=
  if toBob then ⟨if ack then some ca else none, if acc then some cb else none, none⟩
  else ⟨if acc then some cb else none, if ack then some ca else none, none⟩

/-- After an attempt under mask number `i`: the adversary saw the attempt, and a piece with the
next number appeared. The direction of the piece is set by the mask number. -/
def State.grow (dir : Nat → Bool) (i : Nat) (s : State d v w c m) (t : Tried d v w c m)
    (ca cb : BitVec (d + v)) : State d v w c m :=
  ⟨s.cells ++ [newChunk (dir i) t.ack t.view.2.2 ca cb], s.bad, .inl t :: s.log⟩

/-- The sender of piece `n` seals a message. The adversary sees the packet. -/
def stepSend (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d) (s : State d v w c m) :
    Packet d v × State d v w c m :=
  ((modifyAt (sendCell h x) (0, 0) n s.cells).1,
    ⟨(modifyAt (sendCell h x) (0, 0) n s.cells).2, s.bad,
      .inr (.sent n (modifyAt (sendCell h x) (0, 0) n s.cells).1) :: s.log⟩)

/-- A packet under piece number `n` arrives at the receiver. The adversary sees the answer. -/
def stepCheck (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m) :
    Bool × State d v w c m :=
  ((modifyAt (checkCell h p) (false, false) n s.cells).1.1,
    ⟨(modifyAt (checkCell h p) (false, false) n s.cells).2,
      s.bad || (modifyAt (checkCell h p) (false, false) n s.cells).1.2,
      .inr (.checked n p (modifyAt (checkCell h p) (false, false) n s.cells).1.1) :: s.log⟩)

/-- The game as an experiment over the session from `Retry.lean`. The output of an attempt is a
key piece and a confirmation string. The nodes `send` and `deliver` are executed at once. The
verdict `V` is given on the state at the end of the game; if Bob accepted an adversary's own
sending, the game ends with a verdict on the state with the forgery mark. -/
def compile (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : State d v w c m → Bool) :
    {r : Nat} → State d v w c m → Plan d v w c m r → Retry.Exp ((d + v) + c) w m r
  | _, s, .done => .leaf (V s)
  | _, s, .send n x next => compile h dir V (stepSend h n x s).2 (next (stepSend h n x s).1)
  | _, s, .deliver n p next =>
    compile h dir V (stepCheck h n p s).2 (next (stepCheck h n p s).1)
  | _, s, .attempt i attack echo next idle =>
    .round i attack (fun vw a b => ackOf echo vw a b)
      (fun vw a b => compile h dir V
        (s.grow dir i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
        (next vw (replyOf vw b) (ackOf echo vw a b)))
      (compile h dir V s idle)
  | _, s, .solo i key tg next =>
    .solo i key tg (V ⟨s.cells, true, s.log⟩) (compile h dir V s next)

/-- In the game the adversary reads not all channels in each attempt, if this holds for the
strategy. -/
theorem compile_incomplete (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : State d v w c m → Bool) : ∀ {r : Nat} (plan : Plan d v w c m r)
      (s : State d v w c m), plan.Incomplete → (compile h dir V s plan).Incomplete
  | _, .done, _, _ => trivial
  | _, .send _ _ next, _, inc => compile_incomplete h dir V (next _) _ (inc _)
  | _, .deliver _ _ next, _, inc => compile_incomplete h dir V (next _) _ (inc _)
  | _, .attempt _ _ _ next idle, _, inc =>
    ⟨inc.1, fun _ _ _ => compile_incomplete h dir V (next _ _ _) _ (inc.2.1 _ _ _),
      compile_incomplete h dir V idle _ inc.2.2⟩
  | _, .solo _ _ _ next, _, inc => compile_incomplete h dir V next _ inc

/-- Verdict "there was a forgery". -/
def badV (s : State d v w c m) : Bool := s.bad

/-- Verdict on the observation log: a test that is given everything the adversary saw. -/
def logV (T : List (Event d v w c m) → Bool) (s : State d v w c m) : Bool := T s.log

/-- If the verdict is given only on the log, the game does not depend on the forgery flag. -/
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
  | attempt i attack echo next idle ihNext ihIdle =>
    intro cells b₁ b₂ log
    rw [compile, compile]
    congr 1
    · funext vw a b
      exact ihNext _ _ _ _ b₁ b₂ _
    · exact ihIdle cells b₁ b₂ log
  | solo i key tg next ih =>
    intro cells b₁ b₂ log
    rw [compile, compile]
    congr 1
    exact ih cells b₁ b₂ log

/-- Number of variants of the comparison world over `r` steps. -/
def vol (d v w c m r : Nat) : Nat :=
  (roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c))^r

end Game

section AuthSteps

variable {KD : Type} {d v w c m : Nat}

/-- Authenticity statement on the ideal key for one strategy and one way of counting `ev`.
The pieces are given by marks: fresh ones are uniform and independent, shared ones are equal
for both parties, the hash key of the data tag is uniform. Then a forgery occurs in at most a
fraction `(live S + r) · bound / dkeys.length` of the variants: the adversary has one attempt
for each piece against which a forgery is still possible and for each future step of the
session. -/
def AuthInv (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool)
    (bound : Nat) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat) (plan : Plan d v w c m r) :
    Prop :=
  ∀ (S : List (ASym d v)) (log : List (Event d v w c m)),
    mass dkeys (fun kd => cellsSum (aconc (dhash kd)) S (fun cells =>
      ev (compile (dhash kd) dir badV ⟨cells, false, log⟩ plan))) ≤
    (live S + r) * bound * (sizeA S * vol d v w c m r)

/-- The step "send" on the ideal key: no forgery is possible in it, and the sender's packet is
uniform. -/
theorem send_auth {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (dir : Nat → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat) (n : Nat) (x : BitVec d)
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
            (sizeA (pre ++ sendTo x c0 p :: post) * vol d v w c m r) =
          (liveOne c0 + (live pre + live post) + r) * bound *
            (sizeOne (sendTo x c0 p) * (sizeA pre * sizeA post * vol d v w c m r)) := by
      intro p
      rw [live_at, sizeA_at, sendTo_live, Nat.mul_assoc (sizeOne (sendTo x c0 p))]
    rw [mass_congr _ e, send_sizes, live_at, sizeA_at, Nat.mul_assoc (sizeOne c0)]
  · have ge : S.length ≤ n := Nat.le_of_not_lt hn
    rw [mass_congr _ (fun kd => cellsSum_len _ S (fun cells hl => by
      rw [modifyAt_ge _ _ n cells (by rw [hl]; exact ge)]))]
    exact ih (0, 0) S (.inr (.sent n (0, 0)) :: log)

/-- Count of the continuation after a check, as a function of the hash key, the outcome of the
check, and the pieces. -/
private def afterCheck (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (ev : Retry.Exp ((d + v) + c) w m r → Nat) (next : Bool → Plan d v w c m r) (n : Nat)
    (p : Packet d v) (log : List (Event d v w c m)) (kd : KD) (o : Bool × Bool)
    (cells : List (Cell d v)) : Nat :=
  ev (compile (dhash kd) dir badV ⟨cells, false || o.2, .inr (.checked n p o.1) :: log⟩
    (next o.1))

private theorem auth_sum (N bound Z X R : Nat) (hX : X ≤ bound * Z) (hR : R ≤ N * bound * Z) :
    X + R ≤ (1 + N) * bound * Z := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hX hR

/-- The step "deliver" on the ideal key. Against a fresh piece a packet passes in a fraction
`1 / 2^v` of the values of the piece; against a piece with a sent packet a foreign text passes
on at most `bound` hash keys. In the remaining variants the receiver's answer is known to the
adversary in advance, and the induction hypothesis applies. The count `ev` is arbitrary as long
as it does not exceed the number of variants. -/
theorem check_auth {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat) (bounded : ∀ t, ev t ≤ vol d v w c m r)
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
    have first : dkeys.length * (2^d * (sizeA pre * (sizeA post * vol d v w c m r))) ≤
        bound * (2^(d + v) * (sizeA pre * sizeA post) * vol d v w c m r) :=
      calc dkeys.length * (2^d * (sizeA pre * (sizeA post * vol d v w c m r)))
          ≤ bound * 2^v * (2^d * (sizeA pre * (sizeA post * vol d v w c m r))) :=
            Nat.mul_le_mul_right _ big
        _ = bound * (2^(d + v) * (sizeA pre * sizeA post) * vol d v w c m r) := by
            rw [Nat.pow_add]
            ac_rfl
    cases c0 with
    | fresh =>
      have per : ∀ kd : KD,
          cellsSum (aconc (dhash kd)) (pre ++ ASym.fresh :: post) (fun cells =>
            afterCheck dhash dir ev next pre.length p log kd
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).1
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).2) ≤
          2^d * (sizeA pre * (sizeA post * vol d v w c m r)) +
            1 * cellsSum (aconc (dhash kd)) (pre ++ ASym.sndOnly :: post)
              (afterCheck dhash dir ev next pre.length p log kd (false, false)) := by
        intro kd
        have h := cellsSum_step_le (aconc (dhash kd)) (checkCell (dhash kd) p) (false, false)
          pre ASym.fresh post ASym.sndOnly (false, false) (2^d) 1 (check_fresh (dhash kd) p)
          (afterCheck dhash dir ev next pre.length p log kd) (vol d v w c m r)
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
        (2^(d + v) * (sizeA pre * sizeA post) * vol d v w c m r)
      have n1 : 1 + (live pre + live post) + r = 1 + (live pre + live post + r) := by omega
      rw [n1]
      refine auth_sum _ _ _ _ _ first (Nat.le_trans hih (Nat.le_of_eq ?_))
      show (0 + (live pre + live post) + r) * bound *
        (2^(d + v) * (sizeA pre * sizeA post) * vol d v w c m r) = _
      rw [Nat.zero_add]
    | rcvOnly =>
      have per : ∀ kd : KD,
          cellsSum (aconc (dhash kd)) (pre ++ ASym.rcvOnly :: post) (fun cells =>
            afterCheck dhash dir ev next pre.length p log kd
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).1
              (modifyAt (checkCell (dhash kd) p) (false, false) pre.length cells).2) ≤
          2^d * (sizeA pre * (sizeA post * vol d v w c m r)) +
            2^(d + v) * cellsSum (aconc (dhash kd)) (pre ++ ASym.dead none :: post)
              (afterCheck dhash dir ev next pre.length p log kd (false, false)) := by
        intro kd
        have h := cellsSum_step_le (aconc (dhash kd)) (checkCell (dhash kd) p) (false, false)
          pre ASym.rcvOnly post (ASym.dead none) (false, false) (2^d) (2^(d + v))
          (check_rcvOnly (dhash kd) p)
          (afterCheck dhash dir ev next pre.length p log kd) (vol d v w c m r)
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
        (2^(d + v) * (sizeA pre * sizeA post) * vol d v w c m r)
      have n1 : 1 + (live pre + live post) + r = 1 + (live pre + live post + r) := by omega
      rw [n1]
      refine auth_sum _ _ _ _ _ first
        (Nat.le_trans (Nat.mul_le_mul_left _ hih) (Nat.le_of_eq ?_))
      show 2^(d + v) * ((0 + (live pre + live post) + r) * bound *
        (1 * (sizeA pre * sizeA post) * vol d v w c m r)) = _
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
            (sizeA (pre ++ ASym.dead (some x) :: post) * vol d v w c m r) +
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
        (1 * (sizeA pre * sizeA post) * vol d v w c m r)
      have n1 : 1 + (live pre + live post) + r = 1 + (live pre + live post + r) := by omega
      rw [n1]
      refine auth_sum _ _ _ _ _
        (Nat.mul_le_mul_right _ (sent_forgery_count axu x q p))
        (Nat.le_trans hih (Nat.le_of_eq ?_))
      show (0 + (live pre + live post) + r) * bound *
        (1 * (sizeA pre * sizeA post) * vol d v w c m r) = _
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

/-! ## An attempt and an own sending in the comparison world: authenticity -/

section AuthRounds

variable {KD K : Type} {d v w c m : Nat}

/-- The comparison world has one more step in its number of variants: the factor is the number
of variants of an attempt and of its output. -/
theorem vol_succ (d v w c m r : Nat) :
    roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) * vol d v w c m r =
      vol d v w c m (r+1) := by
  unfold vol
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem swap3 {A B C : Type} (as : List A) (bs : List B) (cs : List C)
    (f : A → B → C → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun x => f a b x))) =
      mass bs (fun b => mass cs (fun x => mass as (fun a => f a b x))) := by
  refine Eq.trans (mass_swap as bs _) ?_
  exact mass_congr _ (fun b => mass_swap as cs _)

/-- A step without an attempt and an own sending: the count is multiplied by the number of
variants of the step, and the bound is preserved. -/
private theorem pass_arith (N bound A V1 V2 M X r : Nat) (hv : M * V1 = V2)
    (h : X ≤ (N + r) * bound * (A * V1)) :
    M * X ≤ (N + (r + 1)) * bound * (A * V2) := by
  have h1 := Nat.mul_le_mul_left M h
  have e : M * ((N + r) * bound * (A * V1)) = (N + r) * bound * (A * (M * V1)) := by ac_rfl
  rw [e, hv] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- A new piece of an attempt under a sum over its values. The piece is described by the mark
`kind`; `mult` is the number of output values that give one value of the piece. -/
private theorem grow_bound {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (dir : Nat → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat)
    (plan : Plan d v w c m r) (ih : AuthInv dkeys dhash dir bound ev plan)
    (kind : ASym d v) (mult : Nat) (hsize : mult * sizeOne kind = 2^(d + v))
    (hlive : liveOne kind ≤ 1) (cellFn : BitVec (d + v) → Cell d v)
    (hsum : ∀ (kd : KD) (F : Cell d v → Nat),
      mass (words (d + v)) (fun ch => F (cellFn ch)) = mult * mass (aconc (dhash kd) kind) F)
    (S : List (ASym d v)) (lg : List (Event d v w c m)) :
    mass dkeys (fun kd => cellsSum (aconc (dhash kd)) S (fun cells =>
      mass (words (d + v)) (fun ch =>
        ev (compile (dhash kd) dir badV ⟨cells ++ [cellFn ch], false, lg⟩ plan)))) ≤
    (live S + 1 + r) * bound * (sizeA S * 2^(d + v) * vol d v w c m r) := by
  have e : ∀ kd : KD,
      cellsSum (aconc (dhash kd)) S (fun cells => mass (words (d + v)) (fun ch =>
        ev (compile (dhash kd) dir badV ⟨cells ++ [cellFn ch], false, lg⟩ plan))) =
      mult * cellsSum (aconc (dhash kd)) (S ++ [kind]) (fun cells =>
        ev (compile (dhash kd) dir badV ⟨cells, false, lg⟩ plan)) := by
    intro kd
    rw [cellsSum_snoc, ← cellsSum_scale_left]
    apply cellsSum_congr
    intro cells
    exact hsum kd (fun cell => ev (compile (dhash kd) dir badV ⟨cells ++ [cell], false, lg⟩ plan))
  rw [mass_congr _ e, mass_scale_left]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (ih (S ++ [kind]) lg)) ?_
  rw [live_snoc, sizeA_snoc]
  have e2 : mult * ((live S + liveOne kind + r) * bound *
        (sizeA S * sizeOne kind * vol d v w c m r)) =
      (live S + liveOne kind + r) * bound * (sizeA S * (mult * sizeOne kind) *
        vol d v w c m r) := by ac_rfl
  rw [e2, hsize]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- Bound for one value of the confirmation string: whatever piece appears, there are at most
as many forgeries as for one more live piece. -/
private theorem conf_bound {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (dir : Nat → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat)
    (plan : Plan d v w c m r) (ih : AuthInv dkeys dhash dir bound ev plan)
    (toBob ak acc : Bool) (S : List (ASym d v)) (lg : List (Event d v w c m)) :
    mass dkeys (fun kd => cellsSum (aconc (dhash kd)) S (fun cells =>
      mass (words (d + v)) (fun ch =>
        ev (compile (dhash kd) dir badV
          ⟨cells ++ [newChunk toBob ak acc ch ch], false, lg⟩ plan)))) ≤
    (live S + 1 + r) * bound * (sizeA S * 2^(d + v) * vol d v w c m r) := by
  cases ak <;> cases acc
  · refine grow_bound dir ev plan ih (.dead none) (2^(d + v)) (Nat.mul_one _) (Nat.zero_le _)
      _ (fun kd F => ?_) S lg
    have same : ∀ ch : BitVec (d + v),
        F (newChunk toBob false false ch ch) = F ⟨none, none, none⟩ := by
      intro ch
      cases toBob <;> rfl
    rw [mass_congr _ same, mass_const, WC.words_length]
    exact congrArg _ (mass_single _ F).symm
  · refine grow_bound dir ev plan ih (extraSym toBob) 1
      ((Nat.one_mul _).trans (extraSym_size toBob)) (extraSym_live toBob) _
      (fun kd F => ?_) S lg
    rw [Nat.one_mul]
    refine Eq.trans (mass_congr _ (fun ch => ?_)) ((afresh (dhash kd)).extra toBob F)
    cases toBob <;> rfl
  · refine grow_bound dir ev plan ih (extraSym (!toBob)) 1
      ((Nat.one_mul _).trans (extraSym_size (!toBob))) (extraSym_live (!toBob)) _
      (fun kd F => ?_) S lg
    rw [Nat.one_mul]
    refine Eq.trans (mass_congr _ (fun ch => ?_)) ((afresh (dhash kd)).extra (!toBob) F)
    cases toBob <;> rfl
  · refine grow_bound dir ev plan ih .fresh 1 (Nat.one_mul _) (Nat.le_refl 1) _
      (fun kd F => ?_) S lg
    rw [Nat.one_mul]
    refine Eq.trans (mass_congr _ (fun ch => ?_)) ((afresh (dhash kd)).shared F)
    cases toBob <;> rfl

private theorem attempt_arith (N bound A G C V1 V2 Rn r : Nat)
    (hv : Rn * (G * C) * V1 = V2) :
    Rn * (C * ((N + 1 + r) * bound * (A * G * V1))) = (N + (r + 1)) * bound * (A * V2) := by
  have n1 : N + 1 + r = N + (r + 1) := by omega
  rw [← hv, n1]
  ac_rfl

/-- An attempt in the comparison world: authenticity is preserved, and the number of pieces
against which a forgery is possible grows by at most one. -/
private theorem attempt_auth (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v} (dir : Nat → Bool)
    {r : Nat} (i : Nat) (attack : Attack (((d + v) + c) + (w + w)) m w)
    (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) →
      Option (BitVec c))
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool →
      Plan d v w c m r) (idle : Plan d v w c m r)
    (ihNext : ∀ vw rp ak (k : K) (pool : List (MCell w)),
      AuthInv dkeys dhash dir bound (fun t => idealX hash t k pool) (next vw rp ak))
    (ihIdle : ∀ (k : K) (pool : List (MCell w)),
      AuthInv dkeys dhash dir bound (fun t => idealX hash t k pool) idle)
    (k : K) (pool : List (MCell w)) :
    AuthInv dkeys dhash dir bound (fun t => idealX hash t k pool)
      (.attempt i attack echo next idle) := by
  intro S log
  have unfoldL : ∀ (kd : KD) (cells : List (Cell d v)),
      idealX hash (compile (dhash kd) dir badV ⟨cells, false, log⟩
        (.attempt i attack echo next idle)) k pool =
      tryRound
        (afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
          idealX hash (compile (dhash kd) dir badV
            ((⟨cells, false, log⟩ : State d v w c m).grow dir i
              ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
            (next vw (replyOf vw b) (ackOf echo vw a b))) k ps))
        (fun rest => roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
          idealX hash (compile (dhash kd) dir badV ⟨cells, false, log⟩ idle) k rest)
        hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 := fun _ _ => rfl
  rw [mass_congr _ (fun kd => cellsSum_congr _ S (fun cells => unfoldL kd cells))]
  generalize modifyAt takeRound (none, none) i pool = cp
  obtain ⟨⟨oa, ob⟩, rest⟩ := cp
  cases oa with
  | none =>
    show mass dkeys (fun kd => cellsSum (aconc (dhash kd)) S (fun cells =>
      roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
        idealX hash (compile (dhash kd) dir badV ⟨cells, false, log⟩ idle) k rest)) ≤ _
    rw [mass_congr _ (fun kd => cellsSum_scale_left _ S _ _), mass_scale_left]
    exact pass_arith _ _ _ _ _ _ _ _ (vol_succ d v w c m r) (ihIdle k rest S log)
  | some a =>
    have step : ∀ (key : BitVec (((d + v) + c) + (w + w)))
        (masks : Tape (BitVec (((d + v) + c) + (w + w))) m),
        mass dkeys (fun kd => cellsSum (aconc (dhash kd)) S (fun cells =>
          afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
            idealX hash (compile (dhash kd) dir badV
              ((⟨cells, false, log⟩ : State d v w c m).grow dir i
                ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
              (next vw (replyOf vw b) (ackOf echo vw a b))) k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks))) ≤
        2^c * ((live S + 1 + r) * bound * (sizeA S * 2^(d + v) * vol d v w c m r)) := by
      intro key masks
      generalize tryView hash attack k a ob key masks = vw
      generalize theirKey hash attack k a ob key masks = z
      have split : ∀ (kd : KD) (cells : List (Cell d v)),
          afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
            idealX hash (compile (dhash kd) dir badV
              ((⟨cells, false, log⟩ : State d v w c m).grow dir i
                ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
              (next vw (replyOf vw b) (ackOf echo vw a b))) k ps) rest vw key z =
          mass (words c) (fun cf => mass (words (d + v)) (fun ch =>
            idealX hash (compile (dhash kd) dir badV
              ⟨cells ++ [newChunk (dir i)
                  (decide (echo vw (if vw.2.2 then some cf else none) = some cf)) vw.2.2 ch ch],
                false,
                .inl ⟨vw, if vw.2.2 then some cf else none,
                  decide (echo vw (if vw.2.2 then some cf else none) = some cf)⟩ :: log⟩
              (next vw (if vw.2.2 then some cf else none)
                (decide (echo vw (if vw.2.2 then some cf else none) = some cf)))) k
              (grown rest (decide (echo vw (if vw.2.2 then some cf else none) = some cf))
                vw.2.2 key z))) := by
        intro kd cells
        unfold afterI
        rw [mass_split, mass_swap]
        apply mass_congr
        intro cf
        apply mass_congr
        intro ch
        unfold ackOf replyOf confOf chunkOf State.grow
        simp only [outOf_joinKey, padOf_joinKey]
      rw [mass_congr _ (fun kd => cellsSum_congr _ S (fun cells => split kd cells))]
      rw [mass_congr _ (fun kd => cellsSum_mass _ (words c) S _), mass_swap]
      refine Nat.le_trans (mass_mono _ (fun cf =>
        conf_bound dir (fun t => idealX hash t k
            (grown rest (decide (echo vw (if vw.2.2 then some cf else none) = some cf))
              vw.2.2 key z))
          (next vw (if vw.2.2 then some cf else none)
            (decide (echo vw (if vw.2.2 then some cf else none) = some cf)))
          (ihNext _ _ _ k _) (dir i)
          (decide (echo vw (if vw.2.2 then some cf else none) = some cf)) vw.2.2 S
          (.inl ⟨vw, if vw.2.2 then some cf else none,
            decide (echo vw (if vw.2.2 then some cf else none) = some cf)⟩ :: log))) ?_
      rw [mass_const, WC.words_length]
      exact Nat.le_refl _
    show mass dkeys (fun kd => cellsSum (aconc (dhash kd)) S (fun cells =>
      mass (words (((d + v) + c) + (w + w))) (fun key =>
        mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
          afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
            idealX hash (compile (dhash kd) dir badV
              ((⟨cells, false, log⟩ : State d v w c m).grow dir i
                ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
              (next vw (replyOf vw b) (ackOf echo vw a b))) k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks))))) ≤ _
    simp only [cellsSum_mass]
    rw [swap3]
    refine Nat.le_trans (mass_mono _ (fun key => mass_mono _ (fun masks => step key masks))) ?_
    rw [mass_congr _ (fun _ => mass_const _ _), mass_const, WC.words_length, WC.tapes_length,
      WC.words_length]
    refine Nat.le_of_eq ?_
    rw [← Nat.mul_assoc]
    exact attempt_arith _ _ _ _ _ _ _ _ _ (by
      rw [← vol_succ, Nat.pow_add (2 : Nat) (d + v) c]
      rfl)

/-- Authenticity of data on the ideal key for a session with retries. The hash key of the data
tag is uniform on `dkeys`, the family is AXU with parameter `bound` not smaller than the
fraction `1 / 2^v`; fresh pieces are uniform and independent, shared ones are equal for both
parties. Then for any strategy, for any round hash key and mask reserve, a forgery in the data
occurs in at most a fraction `(live S + r) · bound / dkeys.length` of the variants of the
comparison world: `live S` counts the pieces against which a forgery is still possible, `r` the
remaining steps. Bob does not accept an adversary's own sending in the comparison world: it
adds nothing to the forgeries in the data, although it is counted as a step in `r`. -/
theorem auth_inv (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) {bound : Nat}
    {dkeys : List KD} {dhash : KD → BitVec d → BitVec v} (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) :
    ∀ {r : Nat} (plan : Plan d v w c m r) (k : K) (pool : List (MCell w)),
      AuthInv dkeys dhash dir bound (fun t => idealX hash t k pool) plan := by
  intro r plan
  induction plan with
  | @done r =>
    intro k pool S log
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
    have z : ∀ kd : KD, cellsSum (aconc (dhash kd)) S (fun cells =>
        idealX hash (compile (dhash kd) dir badV ⟨cells, false, log⟩ (Plan.done (r := r)))
          k pool) = 0 := by
      intro kd
      refine Eq.trans (cellsSum_congr (G := fun _ => 0) _ S (fun cells => ?_)) ?_
      · show (if false = true then 1 else 0) * _ = 0
        exact Nat.zero_mul _
      · rw [cellsSum_const, Nat.mul_zero]
    exact (mass_congr _ z).trans (by rw [mass_const, Nat.mul_zero])
  | send n x next ih =>
    intro k pool
    exact send_auth dir _ n x next (fun p => ih p k pool)
  | deliver n p next ih =>
    intro k pool
    exact check_auth axu big dir _ (fun t => idealX_le hash t k pool) n p next
      (fun ok => ih ok k pool)
  | attempt i attack echo next idle ihNext ihIdle =>
    intro k pool
    exact attempt_auth hash dir i attack echo next idle ihNext ihIdle k pool
  | @solo r i key tg next ih =>
    intro k pool S log
    have unfoldL : ∀ (kd : KD) (cells : List (Cell d v)),
        idealX hash (compile (dhash kd) dir badV ⟨cells, false, log⟩ (.solo i key tg next))
          k pool =
        roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
          idealX hash (compile (dhash kd) dir badV ⟨cells, false, log⟩ next) k
            (modifyAt takeSolo none i pool).2 := fun _ _ => rfl
    rw [mass_congr _ (fun kd => cellsSum_congr _ S (fun cells => unfoldL kd cells)),
      mass_congr _ (fun kd => cellsSum_scale_left _ S _ _), mass_scale_left]
    exact pass_arith _ _ _ _ _ _ _ _ (vol_succ d v w c m r) (ih k _ S log)

end AuthRounds

/-! ## Secrecy of data on the ideal key -/

section SecSteps

variable {d v w c m : Nat}

/-- Secrecy statement on the ideal key for one strategy and one way of counting: the number of
variants in which the test on the log fires does not change if all messages are replaced by
zeros. The tag hash function is arbitrary and may be known to the adversary. -/
def SecInv (h : BitVec d → BitVec v) (dir : Nat → Bool) (T : List (Event d v w c m) → Bool)
    {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat) (plan : Plan d v w c m r) : Prop :=
  ∀ (S : List (ZSym d v)) (log : List (Event d v w c m)),
    cellsSum (zconc h) S (fun cells =>
      ev (compile h dir (logV T) ⟨cells, false, log⟩ plan)) =
    cellsSum (zconc h) (S.map blankSym) (fun cells =>
      ev (compile h dir (logV T) ⟨cells, false, log⟩ plan.blank))

private def zAfterSend (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat)
    (nx : Packet d v → Plan d v w c m r) (n : Nat) (log : List (Event d v w c m))
    (p : Packet d v) (cells : List (Cell d v)) : Nat :=
  ev (compile h dir (logV T) ⟨cells, false, .inr (.sent n p) :: log⟩ (nx p))

private def zAfterCheck (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat)
    (nx : Bool → Plan d v w c m r) (n : Nat) (p : Packet d v) (log : List (Event d v w c m))
    (ok : Bool) (cells : List (Cell d v)) : Nat :=
  ev (compile h dir (logV T) ⟨cells, false, .inr (.checked n p ok) :: log⟩ (nx ok))

/-- The step "send" on the ideal key: the adversary's observations do not depend on the
message. -/
theorem send_sec (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat)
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

/-- The step "deliver" on the ideal key: the receiver's answer does not depend on the
messages. -/
theorem check_sec (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat)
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


end SecSteps

/-! ## An attempt and an own sending in the comparison world: secrecy -/

section SecRounds

variable {K : Type} {d v w c m : Nat}

/-- A new piece of an attempt under a sum over its values, for secrecy. -/
private theorem grow_sec (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat)
    (plan : Plan d v w c m r) (ih : SecInv h dir T ev plan)
    (kind : ZSym d v) (mult : Nat) (hb : blankSym kind = kind)
    (cellFn : BitVec (d + v) → Cell d v)
    (hsum : ∀ F : Cell d v → Nat,
      mass (words (d + v)) (fun ch => F (cellFn ch)) = mult * mass (zconc h kind) F)
    (S : List (ZSym d v)) (lg : List (Event d v w c m)) :
    cellsSum (zconc h) S (fun cells => mass (words (d + v)) (fun ch =>
        ev (compile h dir (logV T) ⟨cells ++ [cellFn ch], false, lg⟩ plan))) =
      cellsSum (zconc h) (S.map blankSym) (fun cells => mass (words (d + v)) (fun ch =>
        ev (compile h dir (logV T) ⟨cells ++ [cellFn ch], false, lg⟩ plan.blank))) := by
  have fold : ∀ (S' : List (ZSym d v)) (p : Plan d v w c m r),
      cellsSum (zconc h) S' (fun cells => mass (words (d + v)) (fun ch =>
        ev (compile h dir (logV T) ⟨cells ++ [cellFn ch], false, lg⟩ p))) =
      mult * cellsSum (zconc h) (S' ++ [kind]) (fun cells =>
        ev (compile h dir (logV T) ⟨cells, false, lg⟩ p)) := by
    intro S' p
    rw [cellsSum_snoc, ← cellsSum_scale_left]
    apply cellsSum_congr
    intro cells
    exact hsum (fun cell => ev (compile h dir (logV T) ⟨cells ++ [cell], false, lg⟩ p))
  rw [fold S plan, fold (S.map blankSym) plan.blank, ih (S ++ [kind]) lg, List.map_append]
  show mult * cellsSum (zconc h) (S.map blankSym ++ [blankSym kind]) _ = _
  rw [hb]

/-- For one value of the confirmation string: whatever piece appears, replacing the messages by
zeros does not change the count. -/
private theorem conf_sec (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : Retry.Exp ((d + v) + c) w m r → Nat)
    (plan : Plan d v w c m r) (ih : SecInv h dir T ev plan)
    (toBob ak acc : Bool) (S : List (ZSym d v)) (lg : List (Event d v w c m)) :
    cellsSum (zconc h) S (fun cells => mass (words (d + v)) (fun ch =>
        ev (compile h dir (logV T)
          ⟨cells ++ [newChunk toBob ak acc ch ch], false, lg⟩ plan))) =
      cellsSum (zconc h) (S.map blankSym) (fun cells => mass (words (d + v)) (fun ch =>
        ev (compile h dir (logV T)
          ⟨cells ++ [newChunk toBob ak acc ch ch], false, lg⟩ plan.blank))) := by
  cases ak <;> cases acc
  · refine grow_sec h dir T ev plan ih (.dead none) (2^(d + v)) rfl _ (fun F => ?_) S lg
    have same : ∀ ch : BitVec (d + v),
        F (newChunk toBob false false ch ch) = F ⟨none, none, none⟩ := by
      intro ch
      cases toBob <;> rfl
    rw [mass_congr _ same, mass_const, WC.words_length]
    exact congrArg _ (mass_single _ F).symm
  · refine grow_sec h dir T ev plan ih (zextra toBob) 1 (blank_zextra toBob) _
      (fun F => ?_) S lg
    rw [Nat.one_mul]
    refine Eq.trans (mass_congr _ (fun ch => ?_)) ((zfresh h).extra toBob F)
    cases toBob <;> rfl
  · refine grow_sec h dir T ev plan ih (zextra (!toBob)) 1 (blank_zextra (!toBob)) _
      (fun F => ?_) S lg
    rw [Nat.one_mul]
    refine Eq.trans (mass_congr _ (fun ch => ?_)) ((zfresh h).extra (!toBob) F)
    cases toBob <;> rfl
  · refine grow_sec h dir T ev plan ih .fresh 1 rfl _ (fun F => ?_) S lg
    rw [Nat.one_mul]
    refine Eq.trans (mass_congr _ (fun ch => ?_)) ((zfresh h).shared F)
    cases toBob <;> rfl

/-- Count of the continuation after an attempt, split by the confirmation string and the
piece. -/
private theorem after_split (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : State d v w c m → Bool) {r : Nat}
    (i : Nat) (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) →
      Option (BitVec c))
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool →
      Plan d v w c m r) (k : K) (rest : List (MCell w))
    (vw : View (((d + v) + c) + (w + w)) m w) (key z : BitVec (((d + v) + c) + (w + w)))
    (cells : List (Cell d v)) (b0 : Bool) (log : List (Event d v w c m)) :
    afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
        idealX hash (compile h dir V
          ((⟨cells, b0, log⟩ : State d v w c m).grow dir i
            ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
          (next vw (replyOf vw b) (ackOf echo vw a b))) k ps) rest vw key z =
      mass (words c) (fun cf => mass (words (d + v)) (fun ch =>
        idealX hash (compile h dir V
          ⟨cells ++ [newChunk (dir i)
              (decide (echo vw (if vw.2.2 then some cf else none) = some cf)) vw.2.2 ch ch],
            b0,
            .inl ⟨vw, if vw.2.2 then some cf else none,
              decide (echo vw (if vw.2.2 then some cf else none) = some cf)⟩ :: log⟩
          (next vw (if vw.2.2 then some cf else none)
            (decide (echo vw (if vw.2.2 then some cf else none) = some cf)))) k
          (grown rest (decide (echo vw (if vw.2.2 then some cf else none) = some cf))
            vw.2.2 key z))) := by
  unfold afterI
  rw [mass_split, mass_swap]
  apply mass_congr
  intro cf
  apply mass_congr
  intro ch
  unfold ackOf replyOf confOf chunkOf State.grow
  simp only [outOf_joinKey, padOf_joinKey]

/-- Secrecy of data on the ideal key for a session with retries. Fresh pieces are uniform and
independent, shared ones are equal for both parties; the tag hash function is arbitrary and may
be known to the adversary. Then for any strategy and any test on everything the adversary saw
(the observations of attempts, the confirmation strings, the marks of whether Alice got the
confirmation, the senders' packets and the receivers' answers), the number of variants of the
comparison world in which the test fires does not change if all messages are replaced by
zeros. This holds for every round hash key and every mask reserve. -/
theorem sec_inv (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (T : List (Event d v w c m) → Bool) :
    ∀ {r : Nat} (plan : Plan d v w c m r) (k : K) (pool : List (MCell w)),
      SecInv h dir T (fun t => idealX hash t k pool) plan := by
  intro r plan
  induction plan with
  | @done r =>
    intro k pool S log
    show cellsSum (zconc h) S (fun _ => idealX hash (Retry.Exp.leaf (r := r) (T log)) k pool) =
      cellsSum (zconc h) (S.map blankSym) (fun _ =>
        idealX hash (Retry.Exp.leaf (r := r) (T log)) k pool)
    rw [cellsSum_const, cellsSum_const, cellsSize_blank]
  | send n x next ih =>
    intro k pool
    exact send_sec h dir T _ n x next (fun p => ih p k pool)
  | deliver n p next ih =>
    intro k pool
    exact check_sec h dir T _ n p next (fun ok => ih ok k pool)
  | @attempt r i attack echo next idle ihNext ihIdle =>
    intro k pool S log
    show cellsSum (zconc h) S (fun cells =>
        tryRound
          (afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
            idealX hash (compile h dir (logV T)
              ((⟨cells, false, log⟩ : State d v w c m).grow dir i
                ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
              (next vw (replyOf vw b) (ackOf echo vw a b))) k ps))
          (fun rest => roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
            idealX hash (compile h dir (logV T) ⟨cells, false, log⟩ idle) k rest)
          hash attack k (modifyAt takeRound (none, none) i pool).1
          (modifyAt takeRound (none, none) i pool).2) =
      cellsSum (zconc h) (S.map blankSym) (fun cells =>
        tryRound
          (afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
            idealX hash (compile h dir (logV T)
              ((⟨cells, false, log⟩ : State d v w c m).grow dir i
                ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
              (next vw (replyOf vw b) (ackOf echo vw a b)).blank) k ps))
          (fun rest => roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
            idealX hash (compile h dir (logV T) ⟨cells, false, log⟩ idle.blank) k rest)
          hash attack k (modifyAt takeRound (none, none) i pool).1
          (modifyAt takeRound (none, none) i pool).2)
    generalize modifyAt takeRound (none, none) i pool = cp
    obtain ⟨⟨oa, ob⟩, rest⟩ := cp
    cases oa with
    | none =>
      show cellsSum (zconc h) S (fun cells =>
          roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
            idealX hash (compile h dir (logV T) ⟨cells, false, log⟩ idle) k rest) =
        cellsSum (zconc h) (S.map blankSym) (fun cells =>
          roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
            idealX hash (compile h dir (logV T) ⟨cells, false, log⟩ idle.blank) k rest)
      rw [cellsSum_scale_left, cellsSum_scale_left, ihIdle k rest S log]
    | some a =>
      show cellsSum (zconc h) S (fun cells =>
          mass (words (((d + v) + c) + (w + w))) (fun key =>
            mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
              afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
                idealX hash (compile h dir (logV T)
                  ((⟨cells, false, log⟩ : State d v w c m).grow dir i
                    ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
                  (next vw (replyOf vw b) (ackOf echo vw a b))) k ps) rest
                (tryView hash attack k a ob key masks) key
                (theirKey hash attack k a ob key masks)))) =
        cellsSum (zconc h) (S.map blankSym) (fun cells =>
          mass (words (((d + v) + c) + (w + w))) (fun key =>
            mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
              afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
                idealX hash (compile h dir (logV T)
                  ((⟨cells, false, log⟩ : State d v w c m).grow dir i
                    ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
                  (next vw (replyOf vw b) (ackOf echo vw a b)).blank) k ps) rest
                (tryView hash attack k a ob key masks) key
                (theirKey hash attack k a ob key masks))))
      simp only [cellsSum_mass]
      apply mass_congr
      intro key
      apply mass_congr
      intro masks
      generalize tryView hash attack k a ob key masks = vw
      generalize theirKey hash attack k a ob key masks = z
      rw [cellsSum_congr _ S (fun cells =>
          after_split hash h dir (logV T) i echo next k rest vw key z cells false log),
        cellsSum_congr _ (S.map blankSym) (fun cells =>
          after_split hash h dir (logV T) i echo (fun vw rp ak => (next vw rp ak).blank) k rest
            vw key z cells false log)]
      rw [cellsSum_mass, cellsSum_mass]
      apply mass_congr
      intro cf
      exact conf_sec h dir T (fun t => idealX hash t k
          (grown rest (decide (echo vw (if vw.2.2 then some cf else none) = some cf))
            vw.2.2 key z))
        (next vw (if vw.2.2 then some cf else none)
          (decide (echo vw (if vw.2.2 then some cf else none) = some cf)))
        (ihNext _ _ _ k _) (dir i)
        (decide (echo vw (if vw.2.2 then some cf else none) = some cf)) vw.2.2 S
        (.inl ⟨vw, if vw.2.2 then some cf else none,
          decide (echo vw (if vw.2.2 then some cf else none) = some cf)⟩ :: log)
  | @solo r i key tg next ih =>
    intro k pool S log
    show cellsSum (zconc h) S (fun cells =>
        roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
          idealX hash (compile h dir (logV T) ⟨cells, false, log⟩ next) k
            (modifyAt takeSolo none i pool).2) =
      cellsSum (zconc h) (S.map blankSym) (fun cells =>
        roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
          idealX hash (compile h dir (logV T) ⟨cells, false, log⟩ next.blank) k
            (modifyAt takeSolo none i pool).2)
    rw [cellsSum_scale_left, cellsSum_scale_left, ih k _ S log]

end SecRounds

/-! ## False confirmation -/

section FalseAck

variable {K : Type} {d v w c m : Nat}

/-- The log contains a false confirmation: an attempt that Bob rejected and that Alice counted
as successful. -/
def falseAckIn (log : List (Event d v w c m)) : Bool :=
  log.any (fun e =>
    match e with
    | .inl t => !t.view.2.2 && t.ack
    | .inr _ => false)

/-- Verdict "there was a false confirmation". -/
def falseAckV (s : State d v w c m) : Bool := falseAckIn s.log

private theorem pass_ack (C Rn G X V1 V2 r : Nat) (hv : Rn * G * V1 = V2)
    (h : C * X ≤ r * V1) : C * (Rn * G * X) ≤ (r + 1) * V2 := by
  have h1 := Nat.mul_le_mul_left (Rn * G) h
  have e1 : C * (Rn * G * X) = Rn * G * (C * X) := by ac_rfl
  have e2 : Rn * G * (r * V1) = r * (Rn * G * V1) := by ac_rfl
  rw [e1]
  rw [e2, hv] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_succ r))

/-- Among all values of the confirmation string, what the adversary brought coincides with the
true one for at most one value. -/
private theorem one_guess {c : Nat} (g : Option (BitVec c)) :
    mass (words c) (fun cf => if g = some cf then 1 else 0) ≤ 1 := by
  cases g with
  | none =>
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le 1)
    have pt : ∀ cf : BitVec c,
        (if (none : Option (BitVec c)) = some cf then (1 : Nat) else 0) = 0 :=
      fun cf => ite_eq_right (show ¬ (none : Option (BitVec c)) = some cf from
        fun h => nomatch h)
    rw [mass_congr _ pt, mass_const, Nat.mul_zero]
  | some e =>
    refine Nat.le_of_eq ?_
    have pt : ∀ cf : BitVec c,
        (if some e = some cf then (1 : Nat) else 0) = if cf = e then 1 else 0 := by
      intro cf
      by_cases hc : cf = e
      · rw [ite_eq_left hc, ite_eq_left (congrArg some hc.symm)]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (Option.some.inj h).symm)]
    rw [mass_congr _ pt]
    exact one_word e

/-- A sum over the values of the confirmation string in which at most one value is "bad". -/
private theorem conf_sum {c : Nat} (g : Option (BitVec c)) (rej : Bool) (X : BitVec c → Nat)
    (V r : Nat) (hall : ∀ cf, X cf ≤ V)
    (hclean : ∀ cf, (rej && decide (g = some cf)) = false → 2^c * X cf ≤ r * V) :
    mass (words c) X ≤ (r + 1) * V := by
  have pt : ∀ cf : BitVec c, 2^c * X cf ≤
      (if g = some cf then 1 else 0) * (2^c * V) + r * V := by
    intro cf
    cases hb : (rej && decide (g = some cf)) with
    | false => exact Nat.le_trans (hclean cf hb) (Nat.le_add_left _ _)
    | true =>
      have hg : g = some cf := by
        cases rej
        · exact absurd hb (by simp)
        · simpa using hb
      rw [ite_eq_left hg, Nat.one_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (hall cf)) (Nat.le_add_right _ _)
  have sm := mass_mono (words c) pt
  rw [mass_scale_left, mass_add, mass_scale, mass_const, WC.words_length] at sm
  have g1 := Nat.mul_le_mul_right (2^c * V) (one_guess g)
  rw [Nat.one_mul] at g1
  have tot : 2^c * mass (words c) X ≤ 2^c * ((r + 1) * V) := by
    have e : 2^c * ((r + 1) * V) = 2^c * V + 2^c * (r * V) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_comm]
    rw [e]
    omega
  exact Nat.le_of_mul_le_mul_left tot (Nat.two_pow_pos c)

private theorem attempt_ack_arith (C G A B V1 V2 r : Nat) (hv : A * B * (G * C) * V1 = V2) :
    C * (A * (B * (G * ((r + 1) * V1)))) = (r + 1) * V2 := by
  rw [← hv]
  ac_rfl

/-- One attempt for a given piece: over the values of the confirmation string, a false
confirmation at this step is given by at most one value. -/
private theorem attempt_ack (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat} (i : Nat)
    (echo : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Option (BitVec c))
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool →
      Plan d v w c m r)
    (ihNext : ∀ vw rp ak (k : K) (pool : List (MCell w)) (s : State d v w c m),
      falseAckIn s.log = false →
      2^c * idealX hash (compile h dir falseAckV s (next vw rp ak)) k pool ≤
        r * vol d v w c m r)
    (k : K) (rest : List (MCell w)) (vw : View (((d + v) + c) + (w + w)) m w)
    (key z : BitVec (((d + v) + c) + (w + w))) (cells : List (Cell d v)) (b0 : Bool)
    (log : List (Event d v w c m)) (clean : falseAckIn log = false) (ch : BitVec (d + v)) :
    mass (words c) (fun cf =>
      idealX hash (compile h dir falseAckV
        ⟨cells ++ [newChunk (dir i)
            (decide (echo vw (if vw.2.2 then some cf else none) = some cf)) vw.2.2 ch ch],
          b0,
          .inl ⟨vw, if vw.2.2 then some cf else none,
            decide (echo vw (if vw.2.2 then some cf else none) = some cf)⟩ :: log⟩
        (next vw (if vw.2.2 then some cf else none)
          (decide (echo vw (if vw.2.2 then some cf else none) = some cf)))) k
        (grown rest (decide (echo vw (if vw.2.2 then some cf else none) = some cf))
          vw.2.2 key z)) ≤
    (r + 1) * vol d v w c m r := by
  refine conf_sum (echo vw none) (!vw.2.2) _ _ r (fun cf => idealX_le hash _ k _)
    (fun cf cl => ?_)
  apply ihNext
  show ((!vw.2.2 && decide (echo vw (if vw.2.2 then some cf else none) = some cf)) ||
    falseAckIn log) = false
  rw [clean, Bool.or_false]
  cases hacc : vw.2.2 with
  | true => rfl
  | false =>
    rw [hacc] at cl
    exact cl

/-- False confirmation in the comparison world. For any round hash key, mask reserve, data tag
hash function and pieces: if there has been no false confirmation so far, then over the `r`
remaining steps it occurs in at most a fraction `r / 2^c` of the variants. On a rejected
attempt the adversary has to name Alice's string, which it has not seen: that is one value out
of `2^c`. -/
theorem ideal_false_ack (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) :
    ∀ {r : Nat} (plan : Plan d v w c m r) (k : K) (pool : List (MCell w))
      (s : State d v w c m), falseAckIn s.log = false →
      2^c * idealX hash (compile h dir falseAckV s plan) k pool ≤ r * vol d v w c m r := by
  intro r plan
  induction plan with
  | @done r =>
    intro k pool s clean
    show 2^c * ((if falseAckV s = true then 1 else 0) * _) ≤ _
    have e : falseAckV s = false := clean
    rw [e]
    simp
  | send n x next ih =>
    intro k pool s clean
    rw [compile]
    exact ih _ k pool _ clean
  | deliver n p next ih =>
    intro k pool s clean
    rw [compile]
    exact ih _ k pool _ clean
  | @attempt r i attack echo next idle ihNext ihIdle =>
    intro k pool s clean
    obtain ⟨cells, b0, log⟩ := s
    show 2^c * tryRound
        (afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
          idealX hash (compile h dir falseAckV
            ((⟨cells, b0, log⟩ : State d v w c m).grow dir i
              ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
            (next vw (replyOf vw b) (ackOf echo vw a b))) k ps))
        (fun rest => roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
          idealX hash (compile h dir falseAckV ⟨cells, b0, log⟩ idle) k rest)
        hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 ≤ _
    generalize modifyAt takeRound (none, none) i pool = cp
    obtain ⟨⟨oa, ob⟩, rest⟩ := cp
    cases oa with
    | none =>
      exact pass_ack _ _ _ _ _ _ _ (vol_succ d v w c m r) (ihIdle k rest _ clean)
    | some a =>
      have step : ∀ (key : BitVec (((d + v) + c) + (w + w)))
          (masks : Tape (BitVec (((d + v) + c) + (w + w))) m),
          afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
            idealX hash (compile h dir falseAckV
              ((⟨cells, b0, log⟩ : State d v w c m).grow dir i
                ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
              (next vw (replyOf vw b) (ackOf echo vw a b))) k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks) ≤
          2^(d + v) * ((r + 1) * vol d v w c m r) := by
        intro key masks
        generalize tryView hash attack k a ob key masks = vw
        generalize theirKey hash attack k a ob key masks = z
        rw [after_split hash h dir falseAckV i echo next k rest vw key z cells b0 log, mass_swap]
        refine Nat.le_trans (mass_mono _ (fun ch =>
          attempt_ack hash h dir i echo next ihNext k rest vw key z cells b0 log clean ch))
          (Nat.le_of_eq ?_)
        rw [mass_const, WC.words_length]
      show 2^c * mass (words (((d + v) + c) + (w + w))) (fun key =>
        mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
          afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
            idealX hash (compile h dir falseAckV
              ((⟨cells, b0, log⟩ : State d v w c m).grow dir i
                ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
              (next vw (replyOf vw b) (ackOf echo vw a b))) k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks))) ≤ _
      refine Nat.le_trans (Nat.mul_le_mul_left _
        (mass_mono _ (fun key => mass_mono _ (fun masks => step key masks)))) (Nat.le_of_eq ?_)
      rw [mass_congr _ (fun _ => mass_const _ _), mass_const, WC.words_length, WC.tapes_length,
        WC.words_length]
      exact attempt_ack_arith _ _ _ _ _ _ _ (by
        rw [← vol_succ, Nat.pow_add (2 : Nat) (d + v) c]
        rfl)
  | @solo r i key tg next ih =>
    intro k pool s clean
    exact pass_ack _ _ _ _ _ _ _ (vol_succ d v w c m r) (ih k _ s clean)

end FalseAck

/-! ## Transfer to the real world -/

section Main

variable {K KD : Type} {d v w c m : Nat}

private theorem sum_affine {X : Type} (xs : List X) (a b e : Nat) (F G : X → Nat)
    (h : ∀ x, a * F x ≤ b * G x + e) : a * mass xs F ≤ b * mass xs G + xs.length * e := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs e, ← mass_add]
  exact mass_mono xs h

/-- In the comparison world, forgeries in the data are at most `r · bound / dkeys.length` of all
variants. -/
private theorem ideal_forged_sum {bound : Nat} {keys : List K} {dkeys : List KD}
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    {dhash : KD → BitVec d → BitVec v} (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) (S : List MSym) {r : Nat}
    (plan : Plan d v w c m r) :
    mass dkeys (fun kd =>
        idealSum keys hash S (compile (dhash kd) dir badV State.start plan)) ≤
      keys.length * (cellsSize (mconc w) S * (r * bound * vol d v w c m r)) := by
  have each : ∀ (k : K) (pool : List (MCell w)),
      mass dkeys (fun kd =>
        idealX hash (compile (dhash kd) dir badV State.start plan) k pool) ≤
      r * bound * vol d v w c m r := by
    intro k pool
    have h := auth_inv hash axu big dir plan k pool [] []
    have e : (live ([] : List (ASym d v)) + r) * bound *
        (sizeA ([] : List (ASym d v)) * vol d v w c m r) = r * bound * vol d v w c m r := by
      show (0 + r) * bound * (1 * vol d v w c m r) = _
      rw [Nat.zero_add, Nat.one_mul]
    rw [e] at h
    exact h
  unfold idealSum
  rw [mass_swap]
  calc mass keys (fun k => mass dkeys (fun kd => cellsSum (mconc w) S (fun pool =>
          idealX hash (compile (dhash kd) dir badV State.start plan) k pool)))
      = mass keys (fun k => cellsSum (mconc w) S (fun pool => mass dkeys (fun kd =>
          idealX hash (compile (dhash kd) dir badV State.start plan) k pool))) :=
        mass_congr _ (fun k => (cellsSum_mass (mconc w) dkeys S _).symm)
    _ ≤ mass keys (fun _ => cellsSum (mconc w) S (fun _ => r * bound * vol d v w c m r)) :=
        mass_mono _ (fun k => cellsSum_mono _ S (fun pool => each k pool))
    _ = _ := by rw [mass_congr _ (fun _ => cellsSum_const _ _ _), mass_const]

/-- Authenticity of data over a session that survives the failure of a round. The model of the
session is as in `Retry.retry_upper`: a reserve of one-time masks of form `S`, Alice's attempts
under named numbers, the adversary's own sendings to Bob; in each attempt the adversary
reads at most `m` channels out of `m + 1`; an attempt is atomic. The output of an attempt is a
key piece and a confirmation string. Bob returns the string only if he accepted the round; the
adversary brings Alice anything. The piece is obtained by the party that counts the attempt as
successful; the direction of the piece is set by the mask number (`dir`). With the data the
adversary does the same as in `PacketLoss.lean`: it orders the sender to seal any message with
any of its unused pieces, brings the receiver any packet under any number, at any moment between
session steps, and sees the answers. The receiver checks one packet against each of its pieces.
The hash key of the data tag is uniform on `dkeys`, the family is AXU with parameter `bound`
not smaller than the fraction `1 / 2^v`.

Bad outcome: the receiver accepted a packet under a piece with which the sender sealed nothing
or sealed a different text, or Bob accepted an own sending that the adversary brought to him
itself. The fraction of variants with a bad outcome is at most
`r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)`,
where `r` is the number of session steps: Alice's attempts and the adversary's own sendings
together. The total number of variants is
`dkeys.length · keys.length · cellsSize · roundSize^r`.

A false confirmation is not counted as a bad outcome and gives no separate term: a piece
obtained by only one party is accounted for like any other. Against it the adversary has at
most one forgery attempt: one if the receiver has the piece. -/
theorem retry_forgery_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    (S : List MSym) {r : Nat} (plan : Plan d v w c m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd =>
          realSum keys hash S (compile (dhash kd) dir badV State.start plan)) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r *
          (keys.length * (cellsSize (mconc w) S * (r * bound * vol d v w c m r))) +
        dkeys.length * (cellsSize (mconc w) S * slack keys share ((d + v) + c) w m r) := by
  have summed := sum_affine dkeys _ _ _ _ _ (fun kd =>
    retry_upper xu S (compile (dhash kd) dir badV State.start plan)
      (compile_incomplete (dhash kd) dir badV plan State.start incomplete))
  exact Nat.le_trans summed (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (ideal_forged_sum hash axu big dir S plan)) _)

/-- On the ideal key the test on the log does not distinguish two strategies that differ only in
the messages. -/
private theorem ideal_same (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (T : List (Event d v w c m) → Bool) (S : List MSym) {r : Nat}
    (plan0 plan1 : Plan d v w c m r) (same : plan0.blank = plan1.blank) :
    idealSum keys hash S (compile h dir (logV T) State.start plan0) =
      idealSum keys hash S (compile h dir (logV T) State.start plan1) := by
  unfold idealSum
  apply mass_congr
  intro k
  apply cellsSum_congr
  intro pool
  have h0 : idealX hash (compile h dir (logV T) State.start plan0) k pool =
      idealX hash (compile h dir (logV T) State.start plan0.blank) k pool :=
    sec_inv hash h dir T plan0 k pool [] []
  have h1 : idealX hash (compile h dir (logV T) State.start plan1) k pool =
      idealX hash (compile h dir (logV T) State.start plan1.blank) k pool :=
    sec_inv hash h dir T plan1 k pool [] []
  rw [same] at h0
  exact h0.trans h1.symm

/-- Secrecy of data over a session that survives the failure of a round. The model is the same
as in `retry_forgery_bound`; nothing is required of the data tag hash. The two strategies differ
only in the messages. The test is given everything the adversary saw: the observations of
attempts, the confirmation strings from Bob, whether Alice got the confirmation, the senders'
packets and the receivers' answers in order of appearance. It fires on the first strategy no
more often than on the second, up to a tolerance of
`8r · (1 / 2^(d+v+c+2w) + share / keys.length)` in fractions. After an adversary's own sending
accepted by Bob the game ends, and the verdict is given on the log as of that moment. -/
theorem retry_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    (dhash : KD → BitVec d → BitVec v) (xu : ExactXU keys hash share) (dir : Nat → Bool)
    (S : List MSym) {r : Nat} (plan0 plan1 : Plan d v w c m r) (inc0 : plan0.Incomplete)
    (inc1 : plan1.Incomplete) (same : plan0.blank = plan1.blank)
    (T : List (Event d v w c m) → Bool) :
    (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        mass dkeys (fun kd =>
          realSum keys hash S (compile (dhash kd) dir (logV T) State.start plan0)) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          mass dkeys (fun kd =>
            realSum keys hash S (compile (dhash kd) dir (logV T) State.start plan1)) +
        dkeys.length *
          (2 * (cellsSize (mconc w) S * slack keys share ((d + v) + c) w m r)) := by
  apply sum_affine
  intro kd
  have up := retry_upper xu S (compile (dhash kd) dir (logV T) State.start plan0)
    (compile_incomplete (dhash kd) dir (logV T) plan0 State.start inc0)
  have low := retry_lower xu S (compile (dhash kd) dir (logV T) State.start plan1)
    (compile_incomplete (dhash kd) dir (logV T) plan1 State.start inc1)
  rw [ideal_same keys hash (dhash kd) dir T S plan0 plan1 same] at up
  omega

/-- False confirmation over a session that survives the failure of a round. The model is the
same as in `retry_forgery_bound`; the data tag hash function is arbitrary. The adversary decides
which string to bring to Alice and whether to bring one at all. The fraction of variants in
which Alice counted at least once an attempt rejected by Bob as successful is at most
`r / 2^c + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)`, where `r` is the number of session
steps. The inequality is written multiplied by `2^c`. For `c = 0` it asserts nothing: without a
confirmation string the adversary always passes a rejection off as an acceptance. The adversary
has one guess per attempt, and the confirmation is not deferred: this is fixed by the form of
the step `attempt`. False confirmations after an adversary's own sending accepted by Bob are
not counted: the game ends on it. -/
theorem retry_false_ack_bound {share : Nat} {keys : List K}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w} (xu : ExactXU keys hash share)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (S : List MSym) {r : Nat}
    (plan : Plan d v w c m r) (incomplete : plan.Incomplete) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        realSum keys hash S (compile h dir falseAckV State.start plan)) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r *
          (keys.length * (cellsSize (mconc w) S * (r * vol d v w c m r))) +
        2^c * (cellsSize (mconc w) S * slack keys share ((d + v) + c) w m r) := by
  have up := retry_upper xu S (compile h dir falseAckV State.start plan)
    (compile_incomplete h dir falseAckV plan State.start incomplete)
  have idl : 2^c * idealSum keys hash S (compile h dir falseAckV State.start plan) ≤
      keys.length * (cellsSize (mconc w) S * (r * vol d v w c m r)) := by
    unfold idealSum
    rw [← mass_scale_left]
    calc mass keys (fun k => 2^c * cellsSum (mconc w) S (fun pool =>
            idealX hash (compile h dir falseAckV State.start plan) k pool))
        = mass keys (fun k => cellsSum (mconc w) S (fun pool =>
            2^c * idealX hash (compile h dir falseAckV State.start plan) k pool)) :=
          mass_congr _ (fun k => (cellsSum_scale_left _ S _ _).symm)
      _ ≤ mass keys (fun _ => cellsSum (mconc w) S (fun _ => r * vol d v w c m r)) :=
          mass_mono _ (fun k => cellsSum_mono _ S (fun pool =>
            ideal_false_ack hash h dir plan k pool State.start rfl))
      _ = _ := by rw [mass_congr _ (fun _ => cellsSum_const _ _ _), mass_const]
  have h1 := Nat.mul_le_mul_left (2^c) up
  rw [Nat.mul_add] at h1
  have h2 := Nat.mul_le_mul_left ((keys.length * 2^(((d + v) + c) + (w + w)))^r) idl
  have e : 2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
        idealSum keys hash S (compile h dir falseAckV State.start plan)) =
      (keys.length * 2^(((d + v) + c) + (w + w)))^r *
        (2^c * idealSum keys hash S (compile h dir falseAckV State.start plan)) := by ac_rfl
  rw [e] at h1
  omega

end Main

/-! ## Example -/

/-- Verdict "the last packet is not accepted": the last thing the adversary saw is not the
receiver's answer "accepted". -/
def lostLast {d v w c m : Nat} (s : State d v w c m) : Bool :=
  match s.log with
  | .inr (.checked _ _ true) :: _ => false
  | _ => true

/-- Example of an honest run: one attempt without interference, Bob's answer reaches Alice; then
Alice seals message `1` with the piece of this attempt, and the packet reaches Bob. Here
`c = 0`: the confirmation string is empty, and the example does not test it. -/
def demoPlan : Plan 1 1 1 0 0 1 :=
  .attempt 0 (Attack.passive (.cons false .nil)) (fun _ rp => rp)
    (fun _ _ _ => .send 0 1 (fun p => .deliver 0 p (fun _ => .done))) .done

/-- In `demoPlan` the adversary does not read the only channel. -/
theorem demoPlan_incomplete : demoPlan.Incomplete :=
  ⟨Nat.le_refl 0, fun _ _ _ _ _ => trivial, trivial⟩

/-- The definitions are not empty. In the honest run `demoPlan` the packet is accepted in all
1024 variants: the verdict "the last packet is not accepted" is given in none, and there is no
forgery in any. -/
theorem demoPlan_counts :
    mass (WC.matrixKeys 1 1) (fun kd =>
      realSum (WC.matrixKeys 1 (((1 + 1) + 0) + (1 + 1))) bitHash [.both]
        (compile (bitHash kd) (fun _ => true) lostLast State.start demoPlan)) = 0 ∧
    mass (WC.matrixKeys 1 1) (fun kd =>
      realSum (WC.matrixKeys 1 (((1 + 1) + 0) + (1 + 1))) bitHash [.both]
        (compile (bitHash kd) (fun _ => true) badV State.start demoPlan)) = 0 ∧
    (WC.matrixKeys 1 1).length * ((WC.matrixKeys 1 (((1 + 1) + 0) + (1 + 1))).length *
      (cellsSize (mconc 1) [.both] * (roundSize (((1 + 1) + 0) + (1 + 1)) 0)^1)) = 1024 := by
  decide

/-- Attack for the example: the packet is not touched, the tag is altered. Bob always rejects
such an attempt. -/
def demoSpoil : Attack (((1 + 1) + 1) + (1 + 1)) 0 1 :=
  ⟨.cons false .nil, fun _ t => (untouched _ 1, t ^^^ 1)⟩

/-- Example of a false confirmation: the attempt is corrupted, Bob stays silent, the adversary
brings Alice the string `0` at random. -/
def demoGuess : Plan 1 1 1 1 0 1 :=
  .attempt 0 demoSpoil (fun _ _ => some 0) (fun _ _ _ => .done) .done

/-- In `demoGuess` the adversary does not read the only channel. -/
theorem demoGuess_incomplete : demoGuess.Incomplete :=
  ⟨Nat.le_refl 0, fun _ _ _ => trivial, trivial⟩

/-- Verdict "Bob accepted the last attempt". -/
def tookLast {d v w c m : Nat} (s : State d v w c m) : Bool :=
  match s.log with
  | .inl t :: _ => t.view.2.2
  | _ => false

/-- The term `r / 2^c` in `retry_false_ack_bound` is attained. In the experiment `demoGuess`
(`r = 1`, `c = 1`) Bob accepts the attempt in no variant, and a false confirmation occurs in
1024 variants out of 2048, that is, with probability `1 / 2^c`: the adversary's guess of
Alice's string is right in half of the cases. With such a small `w` the tolerance of the session
exceeds one, so the example does not prove that without this term the bound would be false. -/
theorem demoGuess_counts :
    realSum (WC.matrixKeys 1 (((1 + 1) + 1) + (1 + 1))) bitHash [.both]
      (compile (fun x => x) (fun _ => true) falseAckV State.start demoGuess) = 1024 ∧
    realSum (WC.matrixKeys 1 (((1 + 1) + 1) + (1 + 1))) bitHash [.both]
      (compile (fun x => x) (fun _ => true) tookLast State.start demoGuess) = 0 ∧
    (WC.matrixKeys 1 (((1 + 1) + 1) + (1 + 1))).length *
      (cellsSize (mconc 1) [.both] * (roundSize (((1 + 1) + 1) + (1 + 1)) 0)^1) = 2048 := by
  decide

/-! ## Matrix hash: the result in numbers -/

/-- Result for the matrix hash from `WegmanCarter.lean`. The round tag has `w + 1` bits, the data
tag `v` bits, the message `d + 1` bits, the confirmation string `c` bits, and the mask reserve
has form `S`. The model is the same as in `retry_forgery_bound`: a session with a reserve of
one-time masks, after a rejection the attempts continue; in each attempt the adversary reads not
all channels, chooses the mask number, decides what to bring to Alice instead of Bob's answer,
itself makes own sendings to Bob, and controls the delivery of data packets; an attempt is atomic.
Here `ε = 1 / 2^((d+1)+v+c+2(w+1)) + 1 / 2^(w+1)`, and `r` is the number of session steps.
Three statements.

First, authenticity. A bad outcome is: the receiver accepted a packet under a piece with which
the sender sealed nothing or sealed a different text, or Bob accepted an adversary's own sending.
The fraction of variants with a bad outcome is at most `r / 2^v + 4r · ε`.

Second, secrecy. For two strategies that differ only in the messages, a test on everything the
adversary saw distinguishes them by no more than `8r · ε`.

Third, false confirmation. The fraction of variants in which Alice counted an attempt rejected
by Bob as successful is at most `r / 2^c + 4r · ε`; the data tag hash function is arbitrary
here.

No one produces an initial secret in this theorem: the hash keys and the mask reserve are taken
uniform. -/
theorem matrix_retry {d v w c m r : Nat} (dir : Nat → Bool) (S : List MSym)
    (plan plan' : Plan (d+1) v (w+1) c m r) (incomplete : plan.Incomplete)
    (incomplete' : plan'.Incomplete) (same : plan.blank = plan'.blank)
    (T : List (Event (d+1) v (w+1) c m) → Bool) (h : BitVec (d+1) → BitVec v) :
    (((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
          2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
        mass (WC.matrixKeys v (d+1)) (fun kd =>
          realSum (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))) bitHash S
            (compile (bitHash kd) dir badV State.start plan)) ≤
      ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
          2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
          ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
            (cellsSize (mconc (w+1)) S * (r * (2^v)^d * vol (d+1) v (w+1) c m r))) +
        (WC.matrixKeys v (d+1)).length * (cellsSize (mconc (w+1)) S *
          slack (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1))))
            ((2^(w+1))^((((d+1) + v) + c) + ((w+1) + w))) (((d+1) + v) + c) (w+1) m r)) ∧
    (((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
          2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
        mass (WC.matrixKeys v (d+1)) (fun kd =>
          realSum (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))) bitHash S
            (compile (bitHash kd) dir (logV T) State.start plan)) ≤
      ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
          2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
          mass (WC.matrixKeys v (d+1)) (fun kd =>
            realSum (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))) bitHash S
              (compile (bitHash kd) dir (logV T) State.start plan')) +
        (WC.matrixKeys v (d+1)).length * (2 * (cellsSize (mconc (w+1)) S *
          slack (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1))))
            ((2^(w+1))^((((d+1) + v) + c) + ((w+1) + w))) (((d+1) + v) + c) (w+1) m r))) ∧
    (2^c * (((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
          2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
        realSum (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))) bitHash S
          (compile h dir falseAckV State.start plan)) ≤
      ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
          2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
          ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
            (cellsSize (mconc (w+1)) S * (r * vol (d+1) v (w+1) c m r))) +
        2^c * (cellsSize (mconc (w+1)) S *
          slack (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1))))
            ((2^(w+1))^((((d+1) + v) + c) + ((w+1) + w))) (((d+1) + v) + c) (w+1) m r)) :=
  have axu : WC.AXU (WC.matrixKeys v (d+1)) (bitHash (w := v) (n := d+1)) ((2^v)^d) :=
    fun msg x ne delta => Nat.le_of_eq ((matrix_exact_xu v d).2 msg x ne delta)
  ⟨retry_forgery_bound (matrix_exact_xu (w+1) ((((d+1) + v) + c) + ((w+1) + w))) axu
      (Nat.le_of_eq (matrix_exact_xu v d).1) dir S plan incomplete,
    retry_secrecy (WC.matrixKeys v (d+1)) bitHash
      (matrix_exact_xu (w+1) ((((d+1) + v) + c) + ((w+1) + w))) dir S plan plan' incomplete
      incomplete' same T,
    retry_false_ack_bound (matrix_exact_xu (w+1) ((((d+1) + v) + c) + ((w+1) + w))) h dir S
      plan incomplete⟩

/-! ## A run without interference with lost rounds -/

section Relay

variable {d v w c m : Nat}

/-- What is known about a piece to someone who only carries packets: the piece is held by both
parties and unused; the sender has issued packet `p` and the receiver has not seen it yet;
packet `p` has already been brought to the receiver; nobody has the piece (the attempt did not
succeed). -/
inductive Mark (d v : Nat) where
  | fresh : Mark d v
  | sent (p : Packet d v) : Mark d v
  | got (p : Packet d v) : Mark d v
  | off : Mark d v

/-- Data without interference under any losses, repeats and reorderings, as in
`PacketLoss.lean`: the list of steps is executed in order, packets arrive unchanged and only
under their own number; a step that cannot be executed is skipped. Under a piece that nobody has,
nothing is sent and nothing is brought. -/
def relayThen {r : Nat} : List (Step d) → List (Mark d v) →
    (List (Mark d v) → Plan d v w c m r) → Plan d v w c m r
  | [], ms, k => k ms
  | .send n x :: rest, ms, k =>
    match getAt n ms with
    | some .fresh => .send n x (fun p => relayThen rest (setAt (.sent p) n ms) k)
    | _ => relayThen rest ms k
  | .pass n :: rest, ms, k =>
    match getAt n ms with
    | some (.sent p) => .deliver n p (fun _ => relayThen rest (setAt (.got p) n ms) k)
    | some (.got p) => .deliver n p (fun _ => relayThen rest ms k)
    | _ => relayThen rest ms k

/-- An attempt in which the packets are not touched and the tag is shifted by `delta`. For
`delta = 0` this is an attempt without interference; for `delta ≠ 0` it is a lost attempt: Bob
rejects it. -/
def tagShift (taps : Tape Bool (m+1)) (delta : BitVec w) :
    Attack (((d + v) + c) + (w + w)) m w :=
  ⟨taps, fun _ t => (untouched (((d + v) + c) + (w + w)) (m+1), t ^^^ delta)⟩

/-- A run without interference with lost attempts. `tries` are the attempts in order: a mask
number and a tag shift (zero: the attempt goes through, nonzero: it is lost). Before each
attempt and after the last one a list of data steps is executed: `script j` are the steps after
`j` attempts. Bob's answer reaches Alice as it is; if Bob stayed silent, nothing reaches
Alice. -/
def honestR (taps : Tape Bool (m+1)) (script : Nat → List (Step d)) :
    (tries : List (Nat × BitVec w)) → Nat → List (Mark d v) → Plan d v w c m tries.length
  | [], j, ms => relayThen (script j) ms (fun _ => .done)
  | (i, delta) :: rest, j, ms => relayThen (script j) ms (fun ms' =>
      .attempt i (tagShift taps delta) (fun _ rp => rp)
        (fun vw _ ak =>
          honestR taps script rest (j + 1) (ms' ++ [if vw.2.2 && ak then .fresh else .off]))
        (honestR taps script rest (j + 1) ms'))

/-- The receiver has already checked something under number `n`. -/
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

/-- Verdict "there was a forgery, or a first check under some number ended in a rejection". -/
def wrongV (s : State d v w c m) : Bool := s.bad || firstRejected s.log

/-- Relation of a piece to a mark in a run without interference. -/
def Tie (h : BitVec d → BitVec v) (cell : Cell d v) : Mark d v → Prop
  | .fresh => ∃ u, cell = ⟨some u, some u, none⟩
  | .sent p => ∃ u x, cell = ⟨none, some u, some x⟩ ∧ p = sealPacket h u x
  | .got _ => cell.snd = none ∧ cell.rcv = none
  | .off => cell.snd = none ∧ cell.rcv = none

/-- A state without consequences of interference: there are no forgeries, the pieces are related
to the marks, under each number with mark `got` there is a check in the log, and no first check
ended in a rejection. -/
def Hon (h : BitVec d → BitVec v) (s : State d v w c m) (ms : List (Mark d v)) : Prop :=
  s.bad = false ∧ AllRel (Tie h) s.cells ms ∧
    (∀ n p, getAt n ms = some (.got p) → checkedBefore n s.log = true) ∧
    firstRejected s.log = false

theorem hon_start (h : BitVec d → BitVec v) : Hon h (State.start : State d v w c m) [] :=
  ⟨rfl, trivial, (fun n p hg => by cases n <;> cases hg), rfl⟩

theorem hon_send (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d) (s : State d v w c m)
    (ms : List (Mark d v)) (hon : Hon h s ms) (hg : getAt n ms = some .fresh) :
    Hon h (stepSend h n x s).2 (setAt (.sent (stepSend h n x s).1) n ms) := by
  obtain ⟨hb, hr, hgot, hfr⟩ := hon
  refine ⟨hb, ?_, ?_, hfr⟩
  · exact allRel_step (Tie h) (sendCell h x) (0, 0) (fun p => Mark.sent p) n s.cells ms .fresh
      hr hg (fun cell hc => by
        obtain ⟨u, e⟩ := hc
        subst e
        exact ⟨u, x, rfl, rfl⟩)
  · intro k q hk
    cases getAt_setAt _ n k ms _ hk with
    | inl e => cases e.2
    | inr old => exact hgot k q old

theorem hon_pass (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m)
    (ms : List (Mark d v)) (hon : Hon h s ms) (hg : getAt n ms = some (.sent p)) :
    Hon h (stepCheck h n p s).2 (setAt (.got p) n ms) := by
  obtain ⟨hb, hr, hgot, hfr⟩ := hon
  have obs : (modifyAt (checkCell h p) (false, false) n s.cells).1 = (true, false) :=
    allRel_obs (Tie h) (checkCell h p) (false, false) (true, false) n s.cells ms (.sent p)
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
  · exact allRel_step (Tie h) (checkCell h p) (false, false) (fun _ => Mark.got p) n s.cells ms
      (.sent p) hr hg (fun cell hc => by
        obtain ⟨u, x, e, _⟩ := hc
        subst e
        exact ⟨rfl, rfl⟩)
  · intro k q hk
    show (n == k || checkedBefore k s.log) = true
    cases getAt_setAt _ n k ms _ hk with
    | inl e =>
      rw [e.1, beq_self_eq_true]
      rfl
    | inr old => rw [hgot k q old, Bool.or_true]
  · show (firstRejected s.log ||
      (!(modifyAt (checkCell h p) (false, false) n s.cells).1.1 && !checkedBefore n s.log)) =
        false
    rw [obs, hfr]
    rfl

theorem hon_again (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m)
    (ms : List (Mark d v)) (hon : Hon h s ms) (hg : getAt n ms = some (.got p)) :
    Hon h (stepCheck h n p s).2 ms := by
  obtain ⟨hb, hr, hgot, hfr⟩ := hon
  have obs : (modifyAt (checkCell h p) (false, false) n s.cells).1 = (false, false) :=
    allRel_obs (Tie h) (checkCell h p) (false, false) (false, false) n s.cells ms (.got p)
      hr hg (fun cell hc => by
        obtain ⟨_, er⟩ := hc
        unfold checkCell
        rw [er])
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (s.bad || (modifyAt (checkCell h p) (false, false) n s.cells).1.2) = false
    rw [obs, hb]
    rfl
  · exact allRel_keep (Tie h) (checkCell h p) (false, false) n s.cells ms (.got p) hr hg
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

/-- After an attempt: if it succeeded for both parties, a shared piece appeared; if it
succeeded for neither, an empty one appeared. The state remains without consequences of
interference. -/
theorem hon_grow (h : BitVec d → BitVec v) (dir : Nat → Bool) (i : Nat)
    (s : State d v w c m) (ms : List (Mark d v))
    (vw : View (((d + v) + c) + (w + w)) m w) (rp : Option (BitVec c)) (ak : Bool)
    (ch : BitVec (d + v)) (same : ak = vw.2.2) (hon : Hon h s ms) :
    Hon h (s.grow dir i ⟨vw, rp, ak⟩ ch ch)
      (ms ++ [if vw.2.2 && ak then .fresh else .off]) := by
  obtain ⟨cells, bad, log⟩ := s
  obtain ⟨hb, hr, hgot, hfr⟩ := hon
  subst same
  have tie : Tie h (newChunk (dir i) vw.2.2 vw.2.2 ch ch)
      (if vw.2.2 && vw.2.2 then Mark.fresh else Mark.off) := by
    cases vw.2.2 <;> cases dir i
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨ch, rfl⟩
    · exact ⟨ch, rfl⟩
  refine ⟨hb, allRel_snoc (Tie h) _ _ tie cells ms hr, ?_, hfr⟩
  intro k q hk
  cases getAt_snoc _ k ms _ hk with
  | inl e =>
    cases hv : vw.2.2 <;> rw [hv] at e <;> cases e
  | inr old => exact hgot k q old

/-- A list of steps without interference preserves a state without consequences of
interference. -/
theorem relay_keeps (h : BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (X : Retry.Exp ((d + v) + c) w m r → Prop) :
    ∀ (script : List (Step d)) (ms : List (Mark d v)) (s : State d v w c m)
      (k : List (Mark d v) → Plan d v w c m r),
      Hon h s ms → (∀ ms' s', Hon h s' ms' → X (compile h dir wrongV s' (k ms'))) →
        X (compile h dir wrongV s (relayThen script ms k))
  | [], ms, s, _, hon, hk => hk ms s hon
  | .send n x :: rest, ms, s, k, hon, hk => by
    rw [relayThen]
    split
    · rename_i hg
      rw [compile]
      exact relay_keeps h dir X rest _ _ k (hon_send h n x s ms hon hg) hk
    · exact relay_keeps h dir X rest ms s k hon hk
  | .pass n :: rest, ms, s, k, hon, hk => by
    rw [relayThen]
    split
    · rename_i p hg
      rw [compile]
      exact relay_keeps h dir X rest _ _ k (hon_pass h n p s ms hon hg) hk
    · rename_i p hg
      rw [compile]
      exact relay_keeps h dir X rest _ _ k (hon_again h n p s ms hon hg) hk
    · exact relay_keeps h dir X rest ms s k hon hk

end Relay

section HonestRun

variable {K : Type} {d v w c m : Nat}

/-- A reserve without consequences of interference: under each number the mask is either the
same for both parties or held by neither. -/
def PoolOk : List (MCell w) → Prop
  | [] => True
  | cell :: l => (cell = (none, none) ∨ ∃ x, cell = (some x, some x)) ∧ PoolOk l

theorem poolOk_append : ∀ (a b : List (MCell w)), PoolOk a → PoolOk b → PoolOk (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, poolOk_append a b ha.2 hb⟩

/-- An attempt under number `i` in a reserve without consequences of interference: either Alice
has no mask, or the mask is shared; the rest of the reserve remains without consequences of
interference. -/
theorem takeRound_ok : ∀ (i : Nat) (pool : List (MCell w)), PoolOk pool →
    PoolOk (modifyAt takeRound (none, none) i pool).2 ∧
      ((modifyAt takeRound (none, none) i pool).1.1 = none ∨
        ∃ x, (modifyAt takeRound (none, none) i pool).1 = (some x, some x))
  | i, [], _ => by
    cases i <;> exact ⟨trivial, Or.inl rfl⟩
  | 0, cell :: l, ok => by
    cases ok.1 with
    | inl e =>
      subst e
      exact ⟨⟨Or.inl rfl, ok.2⟩, Or.inl rfl⟩
    | inr e =>
      obtain ⟨x, e⟩ := e
      subst e
      exact ⟨⟨Or.inl rfl, ok.2⟩, Or.inr ⟨x, rfl⟩⟩
  | i+1, cell :: l, ok => by
    have ih := takeRound_ok i l ok.2
    exact ⟨⟨ok.1, ih.1⟩, ih.2⟩

private theorem deliver_same {L : Nat} : ∀ {n : Nat} (packets : Tape (BitVec L) n),
    AuthRound.deliver (untouched L n) packets = packets
  | _, .nil => rfl
  | _, .cons p ps => by
    show Tape.cons (p ^^^ 0) (AuthRound.deliver (untouched L _) ps) = _
    rw [deliver_same ps]
    simp

private theorem xor_fix {w : Nat} (t delta : BitVec w) : t = t ^^^ delta ↔ delta = 0 := by
  constructor
  · intro e
    have e2 := congrArg (fun z => t ^^^ z) e
    simp only [BitVec.xor_self, xor_cancel_left] at e2
    exact e2.symm
  · intro e
    rw [e]
    simp

/-- An attempt with a tag shift under a shared mask: Bob assembles Alice's key and accepts the
round exactly when the shift is zero. -/
theorem shift_try (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (taps : Tape Bool (m+1)) (delta : BitVec w) (k : K) (x : BitVec w)
    (key : BitVec (((d + v) + c) + (w + w)))
    (masks : Tape (BitVec (((d + v) + c) + (w + w))) m) :
    bobAccepts hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key masks =
        decide (delta = 0) ∧
      theirKey hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key masks =
        key := by
  have bk : AuthRound.bobKey hash (tagShift (d := d) (v := v) (c := c) taps delta) k x key
      masks = key := by
    simp [AuthRound.bobKey, AuthRound.received, tagShift, deliver_same,
      Multipath.combine_split]
  have acc : bobAccepts hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x)
      key masks = decide (delta = 0) := by
    show decide (tag (hash k) x
      (AuthRound.bobKey hash (tagShift (d := d) (v := v) (c := c) taps delta) k x key masks) =
      (AuthRound.received hash (tagShift (d := d) (v := v) (c := c) taps delta) k x key
        masks).2) = _
    rw [bk]
    show decide (tag (hash k) x key = tag (hash k) x key ^^^ delta) = _
    exact decide_eq_decide.mpr (xor_fix _ delta)
  refine ⟨acc, ?_⟩
  unfold theirKey
  split
  · exact bk
  · rfl

/-- A run without interference with lost rounds. The attempts go under named numbers; some of
them are lost (the tag is corrupted, Bob rejects), the others go through, and Bob's answer
reaches Alice. Data packets arrive unchanged and under their own number, but in any order, any
number of times, or not at all. Then for any hash keys, any mask reserve without consequences of
interference, and any private randomness of Alice, there is no variant in which a forgery
occurred or a first check under some number ended in a rejection. In other words, after any lost
attempts every packet that reaches the receiver for the first time is accepted, and the
accepted text is the sender's text. The direction of the pieces is arbitrary. -/
theorem honest_retry_run (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1))
    (script : Nat → List (Step d)) :
    ∀ (tries : List (Nat × BitVec w)) (j : Nat) (ms : List (Mark d v))
      (s : State d v w c m), Hon h s ms → ∀ (k : K) (pool : List (MCell w)), PoolOk pool →
        realX hash (compile h dir wrongV s (honestR taps script tries j ms)) k pool = 0
  | [], j, ms, s, hon, k, pool, _ => by
    show realX hash (compile h dir wrongV s
      (relayThen (script j) ms (fun _ => Plan.done (r := 0)))) k pool = 0
    refine relay_keeps h dir (fun t => realX hash t k pool = 0) (script j) ms s _ hon ?_
    intro ms' s' hon'
    show (if wrongV s' = true then 1 else 0) * _ = 0
    have e : wrongV s' = false := by
      unfold wrongV
      rw [hon'.1, hon'.2.2.2]
      rfl
    rw [e]
    exact Nat.zero_mul _
  | (i, delta) :: rest, j, ms, s, hon, k, pool, ok => by
    show realX hash (compile h dir wrongV s (relayThen (script j) ms (fun ms' =>
      .attempt i (tagShift taps delta) (fun _ rp => rp)
        (fun vw _ ak => honestR taps script rest (j + 1)
          (ms' ++ [if vw.2.2 && ak then .fresh else .off]))
        (honestR taps script rest (j + 1) ms')))) k pool = 0
    refine relay_keeps h dir (fun t => realX hash t k pool = 0) (script j) ms s _ hon ?_
    intro ms' s' hon'
    show tryRound
        (afterR (fun vw a b => ackOf (fun _ rp => rp) vw a b) (fun vw a b ps =>
          realX hash (compile h dir wrongV
            (s'.grow dir i ⟨vw, replyOf vw b, ackOf (fun _ rp => rp) vw a b⟩
              (chunkOf a) (chunkOf b))
            (honestR taps script rest (j + 1)
              (ms' ++ [if vw.2.2 && ackOf (fun _ rp => rp) vw a b then .fresh else .off])))
            k ps))
        (fun rest' => roundSize (((d + v) + c) + (w + w)) m *
          realX hash (compile h dir wrongV s' (honestR taps script rest (j + 1) ms')) k rest')
        hash (tagShift taps delta) k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 = 0
    have tk := takeRound_ok i pool ok
    generalize modifyAt takeRound (none, none) i pool = cp at tk
    obtain ⟨⟨oa, ob⟩, rest'⟩ := cp
    cases tk.2 with
    | inl e =>
      have e' : oa = none := e
      subst e'
      show roundSize (((d + v) + c) + (w + w)) m *
        realX hash (compile h dir wrongV s' (honestR taps script rest (j + 1) ms')) k rest' = 0
      rw [honest_retry_run hash h dir taps script rest (j + 1) ms' s' hon' k rest' tk.1,
        Nat.mul_zero]
    | inr e =>
      obtain ⟨x, e⟩ := e
      have ea : oa = some x := congrArg Prod.fst e
      have eb : ob = some x := congrArg Prod.snd e
      subst ea
      subst eb
      show mass (words (((d + v) + c) + (w + w))) (fun key =>
        mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
          afterR (fun vw a b => ackOf (fun _ rp => rp) vw a b) (fun vw a b ps =>
            realX hash (compile h dir wrongV
              (s'.grow dir i ⟨vw, replyOf vw b, ackOf (fun _ rp => rp) vw a b⟩
                (chunkOf a) (chunkOf b))
              (honestR taps script rest (j + 1)
                (ms' ++ [if vw.2.2 && ackOf (fun _ rp => rp) vw a b then .fresh else .off])))
              k ps) rest'
            (tryView hash (tagShift taps delta) k x (some x) key masks) key
            (theirKey hash (tagShift taps delta) k x (some x) key masks))) = 0
      refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (((d + v) + c) + (w + w))) m)
        (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
      · obtain ⟨acc, tk2⟩ := shift_try (d := d) (v := v) (c := c) hash taps delta k x key masks
        rw [tk2]
        unfold afterR
        have hv : (tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x)
            key masks).2.2 = decide (delta = 0) := acc
        have hak : ackOf (fun _ rp => rp)
            (tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key
              masks) (outOf key) (outOf key) =
            (tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key
              masks).2.2 := by
          unfold ackOf replyOf
          cases hb : (tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x
            (some x) key masks).2.2 <;> simp
        refine honest_retry_run hash h dir taps script rest (j + 1) _ _
          (hon_grow h dir i s' ms' _ _ _ (chunkOf (outOf key)) hak hon') k _ ?_
        show PoolOk (grown rest' (ackOf (fun _ rp => rp)
          (tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key
            masks) (outOf key) (outOf key)) _ key key)
        rw [hak]
        refine poolOk_append _ _ tk.1 ?_
        cases (tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key
          masks).2.2
        · exact ⟨Or.inl rfl, Or.inl rfl, trivial⟩
        · exact ⟨Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, trivial⟩
      · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]
termination_by tries => tries.length

/-- A sum over the initial reserve of shared masks is zero if the count is zero on every
reserve without consequences of interference. -/
private theorem start_zero (F : List (MCell w) → Nat) :
    ∀ (p : Nat) (pre : List (MCell w)), PoolOk pre →
      (∀ pool, PoolOk pool → F pool = 0) →
      cellsSum (mconc w) (start p) (fun cells => F (pre ++ cells)) = 0
  | 0, pre, okp, hz => by
    show F (pre ++ []) = 0
    rw [List.append_nil]
    exact hz pre okp
  | p+1, pre, okp, hz => by
    show mass (mconc w .both) (fun cell =>
      cellsSum (mconc w) (start p) (fun cells => F (pre ++ cell :: cells))) = 0
    show mass ((words w).map fun x => (some x, some x)) _ = 0
    rw [mass_map]
    have each : ∀ x : BitVec w,
        cellsSum (mconc w) (start p) (fun cells => F (pre ++ (some x, some x) :: cells)) = 0 := by
      intro x
      have e : ∀ cells : List (MCell w),
          F (pre ++ (some x, some x) :: cells) = F ((pre ++ [(some x, some x)]) ++ cells) := by
        intro cells
        rw [List.append_assoc]
        rfl
      rw [cellsSum_congr _ _ e]
      exact start_zero F p (pre ++ [(some x, some x)])
        (poolOk_append _ _ okp ⟨Or.inr ⟨x, rfl⟩, trivial⟩) hz
    rw [mass_congr _ each, mass_const, Nat.mul_zero]

/-- The same from the start of the game, with a uniform round hash key and an initial reserve of
`p` shared masks: there are no variants with a forgery or with a rejection on the first
check. -/
theorem honest_retry_zero (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (taps : Tape Bool (m+1)) (script : Nat → List (Step d))
    (tries : List (Nat × BitVec w)) (p : Nat) :
    realSum keys hash (start p)
      (compile h dir wrongV State.start (honestR taps script tries 0 [])) = 0 := by
  unfold realSum
  have each : ∀ k : K, cellsSum (mconc w) (start p) (fun pool =>
      realX hash (compile h dir wrongV State.start (honestR taps script tries 0 [])) k pool) =
      0 := fun k =>
    start_zero (fun pool => realX hash
      (compile h dir wrongV State.start (honestR taps script tries 0 [])) k pool) p [] trivial
      (fun pool ok => honest_retry_run hash h dir taps script tries 0 [] State.start
        (hon_start h) k pool ok)
  rw [mass_congr _ each, mass_const, Nat.mul_zero]

end HonestRun

/-! ## A broker only at the start -/

section BootChain

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {d v w c m : Nat}

/-- Initial reserve from a tape of masks: every mask is shared. -/
def poolOf {p : Nat} (t : Tape (BitVec w) p) : List (MCell w) :=
  (toList t).map fun a => (some a, some a)

/-- The initial reserve is a reserve without consequences of interference. -/
theorem poolOf_ok : ∀ {p : Nat} (t : Tape (BitVec w) p), PoolOk (poolOf t)
  | _, .nil => trivial
  | _, .cons a t => ⟨Or.inr ⟨a, rfl⟩, poolOf_ok t⟩

/-- A sum over tapes of `p` initial masks is a sum over a reserve of `p` shared masks. -/
theorem mass_pool : ∀ (p : Nat) (G : List (MCell w) → Nat),
    mass (tapes (words w) p) (fun t => G (poolOf t)) = cellsSum (mconc w) (start p) G
  | 0, G => by
    rw [mass_tapes_zero]
    rfl
  | p+1, G => by
    rw [mass_tapes]
    show _ = mass ((words w).map fun x => (some x, some x)) (fun cell =>
      cellsSum (mconc w) (start p) (fun cells => G (cell :: cells)))
    rw [mass_map]
    apply mass_congr
    intro a
    exact mass_pool p (fun cells => G ((some a, some a) :: cells))

/-- A sum over the initial secrets (hash key of the data tag, round hash key, `p` masks) is the
sum of the counters of the real world over the hash keys of the data tag. -/
private theorem seedSum_retry (dkeys : List KD) (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) {r : Nat} (p : Nat)
    (tree : KD → Retry.Exp ((d + v) + c) w m r) :
    Boot.seedSum dkeys keys (w * p) (fun kd k pad =>
        realX hash (tree kd) k (poolOf (Boot.unpack p pad))) =
      mass dkeys (fun kd => realSum keys hash (start p) (tree kd)) := by
  unfold Boot.seedSum realSum
  apply mass_congr
  intro kd
  apply mass_congr
  intro k
  rw [Boot.mass_unpack p (fun t => realX hash (tree kd) k (poolOf t))]
  exact mass_pool p _

/-- Authenticity for the whole run: a broker only at the start, then a session that
survives the failure of a round, and data over it. The initial session: the model of
`PD.session_secrecy` and `PD.session_forgery_bound`; its outputs are parsed into the initial
secret: the hash key of the data tag, the round hash key, and `p` masks of the reserve. After
that comes the game from `retry_forgery_bound`; the adversary's strategy in it depends on the
whole history of the initial session. A bad outcome is: in the initial session Bob accepted a
foreign output, whatever happens afterwards; or the parties' secrets coincided and the receiver
accepted a packet under a piece with which the sender sealed nothing or sealed a different
text, or Bob accepted an adversary's own sending. The fraction of variants with a bad outcome is
at most
`r · bound / dkeys.length + 4r · (1 / 2^(d+v+c+2w) + share / keys.length) +
r₀ · share₀ / keys₀.length`. The total number of variants is `roundCount^r₀ · roundSize^r`. -/
theorem boot_retry_forgery_bound (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {p : Nat}
    {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec (w * p)}
    (fair : Boot.Fair dkeys keys dec) {share bound : Nat}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    {dhash : KD → BitVec d → BitVec v} (xu : ExactXU keys hash share)
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    {r : Nat} (plan : List (PD.View KH g₀ w₀ m₀) → Plan d v w c m r)
    (incomplete : ∀ hist, (plan hist).Incomplete) :
    keys₀.length * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad =>
            realX hash (compile (dhash kd) dir badV State.start (plan hist)) k
              (poolOf (Boot.unpack p pad))) plan₀ +
          (roundSize (((d + v) + c) + (w + w)) m)^r * PD.forgeW keys₀ hash₀ plan₀))) ≤
      (keys₀.length * ((keys.length * 2^(((d + v) + c) + (w + w)))^r *
            (keys.length * (cellsSize (mconc w) (start p) * (r * bound * vol d v w c m r))) +
          dkeys.length * (cellsSize (mconc w) (start p) *
            slack keys share ((d + v) + c) w m r)) +
        (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          ((2^g₀)^r₀ * ((roundSize (((d + v) + c) + (w + w)) m)^r * (r₀ * share₀)))) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_total keys₀ hash₀ lin plan₀ incomplete₀ xu₀ fair
    (fun hist kd k pad =>
      realX hash (compile (dhash kd) dir badV State.start (plan hist)) k
        (poolOf (Boot.unpack p pad)))
    ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r) _
    ((roundSize (((d + v) + c) + (w + w)) m)^r)
    (fun hist => by
      rw [seedSum_retry dkeys keys hash p
        (fun kd => compile (dhash kd) dir badV State.start (plan hist))]
      exact retry_forgery_bound xu axu big dir (start p) (plan hist) (incomplete hist))

/-- Secrecy for the whole run with a broker only at the start. The model is the same as
in `boot_retry_forgery_bound`; nothing is required of the data tag hash. The two strategies
differ only in the messages. The test is given the history of the initial session and
everything the adversary saw afterwards. The number of variants "the secrets coincided and the
test fired" on the first strategy is at most that on the second, plus the variants with a
forgery in the initial session and a tolerance of
`8r · (1 / 2^(d+v+c+2w) + share / keys.length)` in fractions. -/
theorem boot_retry_secrecy (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {p : Nat}
    {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec (w * p)}
    (fair : Boot.Fair dkeys keys dec) {share : Nat}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w}
    (dhash : KD → BitVec d → BitVec v) (xu : ExactXU keys hash share) (dir : Nat → Bool)
    {r : Nat} (plan plan' : List (PD.View KH g₀ w₀ m₀) → Plan d v w c m r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (incomplete' : ∀ hist, (plan' hist).Incomplete)
    (same : ∀ hist, (plan hist).blank = (plan' hist).blank)
    (T : List (PD.View KH g₀ w₀ m₀) → List (Event d v w c m) → Bool) :
    (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^g₀)^r₀ * Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad =>
            realX hash (compile (dhash kd) dir (logV (T hist)) State.start (plan hist)) k
              (poolOf (Boot.unpack p pad))) plan₀) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
            (fun hist kd k pad =>
              realX hash (compile (dhash kd) dir (logV (T hist)) State.start (plan' hist)) k
                (poolOf (Boot.unpack p pad))) plan₀ +
            (roundSize (((d + v) + c) + (w + w)) m)^r * PD.forgeW keys₀ hash₀ plan₀)) +
        dkeys.length * (2 * (cellsSize (mconc w) (start p) *
          slack keys share ((d + v) + c) w m r)) * (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_indist keys₀ hash₀ lin plan₀ incomplete₀ fair
    (fun hist kd k pad =>
      realX hash (compile (dhash kd) dir (logV (T hist)) State.start (plan hist)) k
        (poolOf (Boot.unpack p pad)))
    (fun hist kd k pad =>
      realX hash (compile (dhash kd) dir (logV (T hist)) State.start (plan' hist)) k
        (poolOf (Boot.unpack p pad)))
    _ _ _ ((roundSize (((d + v) + c) + (w + w)) m)^r)
    (fun hist kd k pad => realX_le hash _ k _)
    (fun hist => by
      rw [seedSum_retry dkeys keys hash p
          (fun kd => compile (dhash kd) dir (logV (T hist)) State.start (plan hist)),
        seedSum_retry dkeys keys hash p
          (fun kd => compile (dhash kd) dir (logV (T hist)) State.start (plan' hist))]
      exact retry_secrecy dkeys dhash xu dir (start p) (plan hist) (plan' hist)
        (incomplete hist) (incomplete' hist) (same hist) (T hist))

/-- A run without interference with lost rounds, when the initial secret is obtained through a
broker. For any strategy of the adversary in the initial session, there is no variant in
which the parties' secrets coincided and afterwards a forgery occurred or a first check under
some number ended in a rejection. -/
theorem boot_honest_retry_zero (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀) {p : Nat}
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec (w * p)) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1))
    (script : Nat → List (Step d)) (tries : List (Nat × BitVec w)) :
    Boot.bootW keys₀ hash₀ dec
      (fun _ kd k pad =>
        realX hash (compile (dhash kd) dir wrongV State.start (honestR taps script tries 0 []))
          k (poolOf (Boot.unpack p pad)))
      plan₀ = 0 :=
  Boot.bootW_zero keys₀ hash₀ dec _ plan₀ (fun _ kd k _ =>
    honest_retry_run hash (dhash kd) dir taps script tries 0 [] State.start
      (hon_start (dhash kd)) k _ (poolOf_ok _))

end BootChain

/-! ## The whole run for the matrix hash -/

/-- Result for the whole run with the matrix hash: a broker only at the start, then a
session that survives the failure of a round, and data over it. The initial session of `r₀`
rounds yields exactly as many bits as the initial secret occupies: the hash key of the data
tag, the round hash key, and `p` masks of the reserve (condition `size`). The model of the
initial session is `PD.session_secrecy`; the model of the further run is
`retry_forgery_bound`: in each attempt the adversary reads not all channels, chooses the mask
number, decides what to bring to Alice instead of Bob's answer, itself makes own sendings to Bob,
and controls the delivery of data packets; an attempt is atomic. Here
`ε = 1 / 2^((d+1)+v+c+2(w+1)) + 1 / 2^(w+1)`, and `r` is the number of session steps. Two
statements.

First, authenticity. A bad outcome is: in the initial session Bob accepted a foreign output; or
the secrets coincided and the receiver accepted a packet under a piece with which the sender
sealed nothing or sealed a different text, or Bob accepted an adversary's own sending. The
fraction of variants with a bad outcome is at most `r / 2^v + 4r · ε + r₀ / 2^w₀`.

Second, secrecy. The two strategies differ only in the messages. The variants "the secrets
coincided and the test fired" occur on the first strategy no more often than on the second,
plus the variants with a forgery in the initial session (their fraction is at most
`r₀ / 2^w₀`) and a tolerance of `8r · ε`. -/
theorem matrix_retry_boot {g₀ w₀ m₀ r₀ d v w c m r p : Nat}
    (size : (g₀+1) * r₀ =
      (v * (d+1) + (w+1) * ((((d+1) + v) + c) + ((w+1) + (w+1)))) + (w+1) * p)
    (plan₀ : PD.Plan (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀ r₀)
    (incomplete₀ : plan₀.Incomplete) (dir : Nat → Bool)
    (plan plan' : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      Plan (d+1) v (w+1) c m r)
    (incomplete : ∀ hist, (plan hist).Incomplete) (incomplete' : ∀ hist, (plan' hist).Incomplete)
    (same : ∀ hist, (plan hist).blank = (plan' hist).blank)
    (T : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (Event (d+1) v (w+1) c m) → Bool) :
    (WC.matrixKeys w₀ (g₀+1)).length *
        (((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
            2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad =>
              realX bitHash (compile (bitHash kd) dir badV State.start (plan hist)) k
                (poolOf (Boot.unpack p pad))) plan₀ +
            (roundSize ((((d+1) + v) + c) + ((w+1) + (w+1))) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀))) ≤
      ((WC.matrixKeys w₀ (g₀+1)).length *
          (((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
              2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r *
              ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
                (cellsSize (mconc (w+1)) (start p) *
                  (r * (2^v)^d * vol (d+1) v (w+1) c m r))) +
            (WC.matrixKeys v (d+1)).length * (cellsSize (mconc (w+1)) (start p) *
              slack (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1))))
                ((2^(w+1))^((((d+1) + v) + c) + ((w+1) + w))) (((d+1) + v) + c) (w+1) m r)) +
          ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
              2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
            ((2^(g₀+1))^r₀ * ((roundSize ((((d+1) + v) + c) + ((w+1) + (w+1))) m)^r *
              (r₀ * (2^w₀)^g₀)))) *
        (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ ∧
    ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
          2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
        ((2^(g₀+1))^r₀ * Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
          (fun hist kd k pad =>
            realX bitHash (compile (bitHash kd) dir (logV (T hist)) State.start (plan hist)) k
              (poolOf (Boot.unpack p pad))) plan₀) ≤
      ((WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1)))).length *
            2^((((d+1) + v) + c) + ((w+1) + (w+1))))^r * (2^(((d+1) + v) + c))^r *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad =>
              realX bitHash (compile (bitHash kd) dir (logV (T hist)) State.start (plan' hist))
                k (poolOf (Boot.unpack p pad))) plan₀ +
            (roundSize ((((d+1) + v) + c) + ((w+1) + (w+1))) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀)) +
        (WC.matrixKeys v (d+1)).length * (2 * (cellsSize (mconc (w+1)) (start p) *
          slack (WC.matrixKeys (w+1) ((((d+1) + v) + c) + ((w+1) + (w+1))))
            ((2^(w+1))^((((d+1) + v) + c) + ((w+1) + w))) (((d+1) + v) + c) (w+1) m r)) *
          (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ :=
  have axu : WC.AXU (WC.matrixKeys v (d+1)) (bitHash (w := v) (n := d+1)) ((2^v)^d) :=
    fun msg x ne delta => Nat.le_of_eq ((matrix_exact_xu v d).2 msg x ne delta)
  have lin : PD.Linear (bitHash (w := w₀) (n := g₀+1)) := fun k x y => PD.bitHash_linear k x y
  ⟨boot_retry_forgery_bound (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (Boot.matrixSeed_fair size)
      (matrix_exact_xu (w+1) ((((d+1) + v) + c) + ((w+1) + w))) axu
      (Nat.le_of_eq (matrix_exact_xu v d).1) dir plan incomplete,
    boot_retry_secrecy (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (Boot.matrixSeed_fair size) bitHash
      (matrix_exact_xu (w+1) ((((d+1) + v) + c) + ((w+1) + w))) dir plan plan' incomplete
      incomplete' same T⟩

end Data
end Retry
