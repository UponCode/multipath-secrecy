import RevealConfirm

set_option autoImplicit false

/-!
# Interleaving of rounds and data; data in both directions

In `ConfirmUse.lean` the whole session runs first and the data follow, and the data go only
from Alice to Bob. Both restrictions are lifted here. Data slots stand anywhere between the
rounds of the session and after it, and the adversary chooses the attack on each round from
everything it has seen in the slots. The sender in a slot is either Alice or Bob.

Rules of the game:
* A slot consumes the oldest unused piece of key. Pieces are used in the order of the rounds,
  each at most once.
* Who the sender in a slot is, is determined by the round number of the piece: the function
  `dir`, common and known in advance. The adversary does not choose the direction.
* Shared piece: the sender seals the message, the receiver verifies the packet with the piece
  of the same round. Forgery: the receiver accepted the packet and obtained a text different
  from the message.
* Bob's extra piece: a round that he accepted without Alice. In Alice's slot the adversary
  slips Bob a packet, and an accepted packet is a forgery. In Bob's slot he sends a packet,
  and Alice has no piece.
* If Bob rejected a round, the session is over; the remaining pieces are still consumed.

The game is written as an experiment over the session (`compile`), so `exp_upper` and
`exp_lower` from `RevealConfirm.lean` apply to it: the outputs of the rounds can be used until
the end of the session.

* `IPlan`, `DState`, `takeSlot`, `compile` — the adversary's strategy, the state, and the
  game itself.
* `auth_inv`, `sec_inv` — authenticity and secrecy on the ideal key under any interleaving.
* `inter_forgery_bound`, `inter_secrecy` — the same on the grown key given a ready shared
  secret: `r · bound / dkeys.length + 4r · ε` and `8r · ε`, where
  `ε = 1 / 2^(d+v+w) + 1 / 2^w`.
* `inter_total_bound`, `inter_total_secrecy` — total bounds together with false
  confirmation.
* `boot_inter_total_bound`, `boot_inter_total_secrecy`, `matrix_interleave` — the whole
  construction when the broker takes part only at the start.
* `honest_run`, `honest_inter_zero`, `boot_honest_inter_zero` — without interference there
  are no bad outcomes.
* `honest_delivery`, `honest_inter_delivery`, `boot_honest_inter_delivery` — without
  interference the receivers accept all packets for which the key suffices, in both
  directions.
* `one_chunk_both_ways_leaks`, `demoInject_counts`, `demoDelivery_counts` — the boundary and
  examples.

What is assumed and where it is recorded:
* Session: everything that `RevealConfirm.lean` assumes, that is, the model of
  `Confirmation.lean`.
* Data: the hash key of the data tag is a separate part of the shared secret, one for both
  directions; the adversary assigns the messages to both parties; in a slot the receiver
  gets exactly one packet; the adversary sees the sender's packet and the receiver's answer.
* The order in which pieces are used and the direction of a slot are fixed by the definition
  of the model: the adversary cannot direct a packet to a piece of another round and cannot
  change the direction.
* The slot for Bob's extra piece occurs only when the shared pieces have run out.
* If Alice continued after a round rejected by Bob, the session is over in the model: her
  output of that round takes no part in the slots, and her later rounds are not in the game.
  The game does not describe the protocol in such variants. The total bounds count such
  variants as bad as a whole.
* A slot stands between rounds: by its start the previous round is finished for both
  parties.

The constants here are smaller than in `ConfirmUse.lean` (`4r` and `8r` against `6r` and
`12r`): there the bound is assembled from the secrecy of Alice's outputs and the authenticity
of the key, while in `Reveal.lean` the induction goes at once over the keys of both parties.

What is not here. Losses, repeats and reordering of data packets. Use of pieces out of the
order of the rounds. Several packets per piece. Rounds after Bob's rejection.
-/

namespace Confirm

open WC (Tape tapes words mass tag)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu untouched)
open KeyGrowth (outOf padOf joinKey roundSize slack)
open KeyUse (toList Packet Seen sealPacket verify)

/-! ## The game -/

section Game

variable {d v w c m : Nat}

/-- The adversary's strategy in a game where the rounds of the session and the data slots go
interleaved. In a node `round` it attacks the next round; if Bob accepted the round, the game
continues by `next`, if he rejected it, the session is over and only data slots remain, by
`post`. In a node `slot` it assigns the message to the sender, decides what reaches the
receiver, and continues according to the packet seen and the receiver's answer. A slot
consumes the oldest unused piece of key; who the sender in the slot is, is determined by the
round number of that piece, not by the adversary. -/
inductive IPlan (d v w c m : Nat) : Nat → Type where
  | done : IPlan d v w c m 0
  | slot {r : Nat} (message : BitVec d) (deliver : Packet d v → Packet d v)
      (next : Packet d v → Bool → IPlan d v w c m r) : IPlan d v w c m r
  | round {r : Nat} (attack : CAttack ((d + v) + w) c m w)
      (post : CView ((d + v) + w) c m w → IPlan d v w c m 0)
      (next : CView ((d + v) + w) c m w → IPlan d v w c m r) : IPlan d v w c m (r+1)

/-- In every round the adversary reads at most `m` channels out of `m + 1`. -/
def IPlan.Incomplete : {r : Nat} → IPlan d v w c m r → Prop
  | _, .done => True
  | _, .slot _ _ next => ∀ p ok, (next p ok).Incomplete
  | _, .round attack post next =>
    Multipath.tapped attack.taps ≤ m ∧ (∀ cv, (post cv).Incomplete) ∧ ∀ cv, (next cv).Incomplete

/-- The same strategy with all messages replaced by zeros. Two strategies with equal `blank`
differ only in the messages. -/
def IPlan.blank : {r : Nat} → IPlan d v w c m r → IPlan d v w c m r
  | _, .done => .done
  | _, .slot _ deliver next => .slot 0 deliver (fun p ok => (next p ok).blank)
  | _, .round attack post next =>
    .round attack (fun cv => (post cv).blank) (fun cv => (next cv).blank)

/-- An event seen by the adversary: an observation of a round or an observation of a data
slot. -/
abbrev Event (d v w c m : Nat) : Type := CView ((d + v) + w) c m w ⊕ Seen d v

/-- The state of the game on the data side. `qs` — the pieces that both parties have and that
are not yet used: pairs (Alice's piece, Bob's piece), from older rounds to newer. `qe` — Bob's
extra pieces: rounds that he accepted without Alice. `used` — how many pieces are used: the
next slot consumes the piece of round `used + 1`. `bad` — whether a forgery has happened.
`log` — everything the adversary has seen, from newest to oldest. -/
structure DState (d v w c m : Nat) where
  qs : List (BitVec (d + v) × BitVec (d + v))
  qe : List (BitVec (d + v))
  used : Nat
  bad : Bool
  log : List (Event d v w c m)

/-- Start of the game: no pieces, no forgeries, the adversary has seen nothing. -/
def DState.start : DState d v w c m := ⟨[], [], 0, false, []⟩

/-- The adversary saw an observation of a round. -/
def DState.see (s : DState d v w c m) (cv : CView ((d + v) + w) c m w) : DState d v w c m :=
  { s with log := .inl cv :: s.log }

/-- A round is accepted: Bob received the piece `ob`; Alice received the piece `a` if she
continued. -/
def DState.push (s : DState d v w c m) (oa : Option (BitVec (d + v))) (ob : BitVec (d + v)) :
    DState d v w c m :=
  match oa with
  | some a => { s with qs := s.qs ++ [(a, ob)] }
  | none => { s with qe := s.qe ++ [ob] }

/-- One data slot. The oldest unused piece is consumed; its round is `used + 1`. If
`dir (used + 1)`, the sender is Alice, otherwise Bob. Shared piece: the sender seals the
message with its piece, the receiver verifies the arriving packet with its own; forgery: the
receiver accepted the packet and obtained a text different from the message. Bob's extra
piece: in Alice's slot the adversary slips Bob a packet, and an accepted packet is a forgery;
in Bob's slot he sends a packet, and Alice has no piece. If no pieces are left, the slot is
empty. Returns the adversary's observation and the new state. -/
def slotStep (h : BitVec d → BitVec v) (dir : Nat → Bool) (x : BitVec d)
    (deliver : Packet d v → Packet d v) :
    List (BitVec (d + v) × BitVec (d + v)) → List (BitVec (d + v)) → Nat → Bool →
      List (Event d v w c m) → Seen d v × DState d v w c m
  | (a, b) :: qs, qe, used, bad, log =>
    if dir (used + 1) then
      ((sealPacket h a x, verify h b (deliver (sealPacket h a x))),
        ⟨qs, qe, used + 1,
          bad || (verify h b (deliver (sealPacket h a x)) &&
            decide ((deliver (sealPacket h a x)).1 ^^^ outOf b ≠ x)),
          .inr (sealPacket h a x, verify h b (deliver (sealPacket h a x))) :: log⟩)
    else
      ((sealPacket h b x, verify h a (deliver (sealPacket h b x))),
        ⟨qs, qe, used + 1,
          bad || (verify h a (deliver (sealPacket h b x)) &&
            decide ((deliver (sealPacket h b x)).1 ^^^ outOf a ≠ x)),
          .inr (sealPacket h b x, verify h a (deliver (sealPacket h b x))) :: log⟩)
  | [], e :: qe, used, bad, log =>
    if dir (used + 1) then
      (((0, 0), verify h e (deliver (0, 0))),
        ⟨[], qe, used + 1, bad || verify h e (deliver (0, 0)),
          .inr ((0, 0), verify h e (deliver (0, 0))) :: log⟩)
    else
      ((sealPacket h e x, false),
        ⟨[], qe, used + 1, bad, .inr (sealPacket h e x, false) :: log⟩)
  | [], [], used, bad, log => (((0, 0), false), ⟨[], [], used, bad, log⟩)

/-- A data slot from the state `s`. -/
def takeSlot (h : BitVec d → BitVec v) (dir : Nat → Bool) (x : BitVec d)
    (deliver : Packet d v → Packet d v) (s : DState d v w c m) : Seen d v × DState d v w c m :=
  slotStep h dir x deliver s.qs s.qe s.used s.bad s.log

/-- The verdict of an experiment in which no rounds are left. -/
def verdictOf {g : Nat} : CExp g w c m 0 → Bool
  | .leaf b => b

/-- The game as an experiment over a session with confirmation. The rounds go as in
`Confirmation.lean`; the outputs of an accepted round enter the state as unused pieces. The
data slots are executed at once, on the pieces from the state: the adversary sees the packet
and the receiver's answer and chooses the continuation from them, including the attack on the
next round. The verdict `V` is passed on the state at the end of the game. If Bob rejected a
round, the game is played out by the strategy `post`: there are no more rounds, only slots
remain. The game goes this way also when Alice continued after that rejection: her output of
the rejected round takes no part in the slots, and her later rounds are not in the game. The
game does not describe the protocol in such variants; the total bounds count them as bad as a
whole. -/
def compile (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : DState d v w c m → Bool) :
    {r : Nat} → DState d v w c m → IPlan d v w c m r → CExp (d + v) w c m r
  | _, s, .done => .leaf (V s)
  | _, s, .slot x deliver next =>
    compile h dir V (takeSlot h dir x deliver s).2
      (next (takeSlot h dir x deliver s).1.1 (takeSlot h dir x deliver s).1.2)
  | _, s, .round A post next =>
    .round A (fun cv => verdictOf (compile h dir V (s.see cv) (post cv)))
      (fun cv oa ob => compile h dir V ((s.see cv).push oa ob) (next cv))

/-- In the game the adversary reads not all channels in every round, if this holds for the
strategy. -/
theorem compile_incomplete (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : DState d v w c m → Bool) : ∀ {r : Nat} (plan : IPlan d v w c m r)
      (s : DState d v w c m), plan.Incomplete → (compile h dir V s plan).Incomplete
  | _, .done, _, _ => trivial
  | _, .slot _ _ next, _, inc => compile_incomplete h dir V (next _ _) _ (inc _ _)
  | _, .round _ _ next, _, inc =>
    ⟨inc.1, fun cv _ _ => compile_incomplete h dir V (next cv) _ (inc.2.2 cv)⟩

/-- The log contains a round with a false confirmation: Bob rejected and Alice continued. -/
def ackInLog (log : List (Event d v w c m)) : Bool :=
  log.any (fun e =>
    match e with
    | .inl cv => falseAckView cv
    | .inr _ => false)

end Game

/-! ## The state of the comparison world and sums over unused pieces -/

section IdealState

variable {d v w c m : Nat}

/-- A state in the comparison world: the shared pieces of the parties are equal. `us` — the
shared unused pieces, `vs` — Bob's extra pieces; both from older rounds to newer. -/
def idealState (us vs : List (BitVec (d + v))) (used : Nat) (bad : Bool)
    (log : List (Event d v w c m)) : DState d v w c m :=
  ⟨us.map (fun u => (u, u)), vs, used, bad, log⟩

theorem idealState_push_shared (us vs : List (BitVec (d + v))) (used : Nat) (bad : Bool)
    (log : List (Event d v w c m)) (cv : CView ((d + v) + w) c m w) (u : BitVec (d + v)) :
    ((idealState us vs used bad log).see cv).push (some u) u =
      idealState (us ++ [u]) vs used bad (.inl cv :: log) := by
  unfold idealState
  rw [List.map_append]
  rfl

theorem idealState_push_extra (us vs : List (BitVec (d + v))) (used : Nat) (bad : Bool)
    (log : List (Event d v w c m)) (cv : CView ((d + v) + w) c m w) (u : BitVec (d + v)) :
    ((idealState us vs used bad log).see cv).push none u =
      idealState us (vs ++ [u]) used bad (.inl cv :: log) := rfl

theorem idealState_see (us vs : List (BitVec (d + v))) (used : Nat) (bad : Bool)
    (log : List (Event d v w c m)) (cv : CView ((d + v) + w) c m w) :
    (idealState us vs used bad log).see cv = idealState us vs used bad (.inl cv :: log) := rfl

/-- A slot of a shared piece in the comparison world. Who the sender is does not matter: the
pieces of the parties are equal. -/
theorem compile_slot_shared (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : DState d v w c m → Bool) {r : Nat} (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r) (u : BitVec (d + v))
    (us vs : List (BitVec (d + v))) (used : Nat) (bad : Bool) (log : List (Event d v w c m)) :
    compile h dir V (idealState (u :: us) vs used bad log) (.slot x deliver next) =
      compile h dir V
        (idealState us vs (used + 1)
          (bad || (verify h u (deliver (sealPacket h u x)) &&
            decide ((deliver (sealPacket h u x)).1 ^^^ outOf u ≠ x)))
          (.inr (sealPacket h u x, verify h u (deliver (sealPacket h u x))) :: log))
        (next (sealPacket h u x) (verify h u (deliver (sealPacket h u x)))) := by
  have e : takeSlot h dir x deliver (idealState (u :: us) vs used bad log) =
      ((sealPacket h u x, verify h u (deliver (sealPacket h u x))),
        idealState us vs (used + 1)
          (bad || (verify h u (deliver (sealPacket h u x)) &&
            decide ((deliver (sealPacket h u x)).1 ^^^ outOf u ≠ x)))
          (.inr (sealPacket h u x, verify h u (deliver (sealPacket h u x))) :: log)) := by
    show slotStep h dir x deliver ((u, u) :: us.map (fun u => (u, u))) vs used bad log = _
    rw [slotStep]
    split <;> rfl
  rw [compile, e]

/-- Alice's slot for Bob's extra piece: the adversary slips in a packet. -/
theorem compile_slot_inject (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : DState d v w c m → Bool) {r : Nat} (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r) (y : BitVec (d + v))
    (vs : List (BitVec (d + v))) (used : Nat) (bad : Bool) (log : List (Event d v w c m))
    (toBob : dir (used + 1) = true) :
    compile h dir V (idealState [] (y :: vs) used bad log) (.slot x deliver next) =
      compile h dir V
        (idealState [] vs (used + 1) (bad || verify h y (deliver (0, 0)))
          (.inr ((0, 0), verify h y (deliver (0, 0))) :: log))
        (next (0, 0) (verify h y (deliver (0, 0)))) := by
  have e : takeSlot h dir x deliver (idealState [] (y :: vs) used bad log) =
      (((0, 0), verify h y (deliver (0, 0))),
        idealState [] vs (used + 1) (bad || verify h y (deliver (0, 0)))
          (.inr ((0, 0), verify h y (deliver (0, 0))) :: log)) := by
    show slotStep h dir x deliver [] (y :: vs) used bad log = _
    rw [slotStep, ite_eq_left toBob]
    rfl
  rw [compile, e]

/-- Bob's slot for his extra piece: he sends a packet, and Alice has no piece. -/
theorem compile_slot_bob (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : DState d v w c m → Bool) {r : Nat} (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r) (y : BitVec (d + v))
    (vs : List (BitVec (d + v))) (used : Nat) (bad : Bool) (log : List (Event d v w c m))
    (toAlice : ¬ (dir (used + 1) = true)) :
    compile h dir V (idealState [] (y :: vs) used bad log) (.slot x deliver next) =
      compile h dir V
        (idealState [] vs (used + 1) bad (.inr (sealPacket h y x, false) :: log))
        (next (sealPacket h y x) false) := by
  have e : takeSlot h dir x deliver (idealState [] (y :: vs) used bad log) =
      ((sealPacket h y x, false),
        idealState [] vs (used + 1) bad (.inr (sealPacket h y x, false) :: log)) := by
    show slotStep h dir x deliver [] (y :: vs) used bad log = _
    rw [slotStep, ite_eq_right toAlice]
    rfl
  rw [compile, e]

/-- A slot without pieces changes nothing. -/
theorem compile_slot_void (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : DState d v w c m → Bool) {r : Nat} (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r) (used : Nat) (bad : Bool)
    (log : List (Event d v w c m)) :
    compile h dir V (idealState [] [] used bad log) (.slot x deliver next) =
      compile h dir V (idealState [] [] used bad log) (next (0, 0) false) := by
  rw [compile]
  rfl

end IdealState

section Pending

variable {d v : Nat}

/-- A sum over the values of the unused pieces: `a` shared and `e` extra, all uniform and
independent. -/
def pend (a e : Nat) (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) : Nat :=
  mass (tapes (words (d + v)) a) fun us => mass (tapes (words (d + v)) e) fun vs =>
    F (toList us) (toList vs)

theorem pend_mono {a e : Nat} {F G : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat}
    (h : ∀ us vs, F us vs ≤ G us vs) : pend a e F ≤ pend a e G :=
  mass_mono _ (fun _ => mass_mono _ (fun _ => h _ _))

theorem pend_congr {a e : Nat} {F G : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat}
    (h : ∀ us vs, F us vs = G us vs) : pend a e F = pend a e G :=
  mass_congr _ (fun _ => mass_congr _ (fun _ => h _ _))

theorem pend_const (a e C : Nat) :
    pend (d := d) (v := v) a e (fun _ _ => C) = (2^(d + v))^(a + e) * C := by
  unfold pend
  rw [mass_congr _ (fun _ => mass_const _ _), mass_const, WC.tapes_length, WC.tapes_length,
    WC.words_length, Nat.pow_add (2^(d + v)) a e, Nat.mul_assoc]

theorem pend_add (a e : Nat) (F G : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    pend a e (fun us vs => F us vs + G us vs) = pend a e F + pend a e G := by
  unfold pend
  rw [mass_congr _ (fun _ => mass_add _ _ _), mass_add]

theorem pend_scale (a e : Nat) (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat)
    (C : Nat) : pend a e (fun us vs => F us vs * C) = pend a e F * C := by
  unfold pend
  rw [mass_congr _ (fun _ => mass_scale _ _ _), mass_scale]

theorem pend_scale_left (a e : Nat) (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat)
    (C : Nat) : pend a e (fun us vs => C * F us vs) = C * pend a e F := by
  unfold pend
  rw [mass_congr _ (fun _ => mass_scale_left _ _ _), mass_scale_left]

theorem pend_mass (a e : Nat) {X : Type} (xs : List X)
    (F : X → List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    pend a e (fun us vs => mass xs (fun y => F y us vs)) = mass xs (fun y => pend a e (F y)) := by
  unfold pend
  rw [mass_congr _ (fun _ => mass_swap _ xs _)]
  exact mass_swap _ xs _

theorem pend_shared_cons (a e : Nat)
    (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    pend (a+1) e F = mass (words (d + v)) (fun u => pend a e (fun us vs => F (u :: us) vs)) := by
  unfold pend
  rw [mass_tapes]
  rfl

theorem pend_extra_cons (a e : Nat)
    (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    pend a (e+1) F = mass (words (d + v)) (fun y => pend a e (fun us vs => F us (y :: vs))) := by
  unfold pend
  rw [mass_congr _ (fun _ => mass_tapes _ _ _)]
  exact mass_swap _ _ _

theorem pend_shared_snoc (a e : Nat)
    (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    mass (words (d + v)) (fun u => pend a e (fun us vs => F (us ++ [u]) vs)) =
      pend (a+1) e F := by
  unfold pend
  exact (Pairing.mass_tapes_snoc (words (d + v)) a
    (fun l => mass (tapes (words (d + v)) e) (fun vs => F l (toList vs)))).symm

theorem pend_extra_snoc (a e : Nat)
    (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    mass (words (d + v)) (fun u => pend a e (fun us vs => F us (vs ++ [u]))) =
      pend a (e+1) F := by
  unfold pend
  rw [mass_swap]
  exact mass_congr _ (fun us =>
    (Pairing.mass_tapes_snoc (words (d + v)) e (fun l => F (toList us) l)).symm)

theorem pend_zero (e : Nat) (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    pend 0 e F = mass (tapes (words (d + v)) e) (fun vs => F [] (toList vs)) := by
  unfold pend
  rw [mass_tapes_zero]
  rfl

end Pending

/-! ## One slot on an ideal piece -/

section OneSlot

variable {d v : Nat}

/-- A packet under a uniform piece is uniform: the sum over pieces of any function of the
packet equals its sum over all packets. The message and the hash function are arbitrary. -/
theorem seal_all (h : BitVec d → BitVec v) (x : BitVec d) (F : Packet d v → Nat) :
    mass (words (d + v)) (fun u => F (sealPacket h u x)) =
      mass (words d) (fun ct => mass (words v) (fun t => F (ct, t))) := by
  rw [KeyGrowth.mass_split]
  simp only [sealPacket, KeyGrowth.outOf_joinKey, KeyGrowth.padOf_joinKey]
  refine Eq.trans (xor_mass x (fun ct => mass (words v) (fun b => F (ct, tag h b ct)))) ?_
  apply mass_congr
  intro ct
  exact xor_mass (h ct) (fun t => F (ct, t))

/-- If there was no forgery in the slot, the receiver's answer is known to the adversary in
advance: the receiver accepted the packet exactly when the packet was not altered. -/
theorem honest_answer (h : BitVec d → BitVec v) (u : BitVec (d + v)) (x : BitVec d)
    (deliver : Packet d v → Packet d v)
    (clean : (verify h u (deliver (sealPacket h u x)) &&
      decide ((deliver (sealPacket h u x)).1 ^^^ outOf u ≠ x)) = false) :
    verify h u (deliver (sealPacket h u x)) =
      decide (deliver (sealPacket h u x) = sealPacket h u x) := by
  by_cases same : deliver (sealPacket h u x) = sealPacket h u x
  · rw [same, KeyUse.verify_seal]
    exact (decide_eq_true rfl).symm
  · have hv : verify h u (deliver (sealPacket h u x)) = false := by
      cases hver : verify h u (deliver (sealPacket h u x)) with
      | false => rfl
      | true =>
        exfalso
        rw [hver, Bool.true_and] at clean
        have txt : (deliver (sealPacket h u x)).1 ^^^ outOf u = x :=
          Decidable.of_not_not (of_decide_eq_false clean)
        have c1 : (deliver (sealPacket h u x)).1 = x ^^^ outOf u := (xor_eq_iff _ _ _).mp txt
        have t1 : tag h (padOf u) (deliver (sealPacket h u x)).1 =
            (deliver (sealPacket h u x)).2 := of_decide_eq_true hver
        apply same
        apply Prod.ext
        · exact c1
        · show (deliver (sealPacket h u x)).2 = tag h (padOf u) (x ^^^ outOf u)
          rw [← t1, c1]
    rw [hv]
    exact (decide_eq_false same).symm

/-- Forgery in one slot on an ideal piece: the receiver accepts an altered packet and obtains
a foreign text on at most `bound · 2^(d+v)` pairs (hash key, piece). Follows from
`KeyUse.ideal_data_forgery` for a series of one packet. -/
theorem slot_forgery_count {KD : Type} {bound : Nat} {dkeys : List KD}
    {dhash : KD → BitVec d → BitVec v} (axu : WC.AXU dkeys dhash bound) (x : BitVec d)
    (deliver : Packet d v → Packet d v) :
    mass dkeys (fun kd => mass (words (d + v)) (fun u =>
      if (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
        decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)) = true
      then 1 else 0)) ≤ bound * 2^(d + v) := by
  have h := KeyUse.ideal_data_forgery axu (.send x deliver (fun _ _ => .done)) 1
  rw [Nat.one_mul, Nat.pow_one] at h
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  apply mass_congr
  intro kd
  symm
  rw [mass_tapes]
  apply mass_congr
  intro u
  rw [mass_tapes_zero]
  show (if ((verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
      decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)) || false) = true
    then 1 else 0) = _
  rw [Bool.or_false]

end OneSlot

/-! ## Authenticity of data on an ideal key -/

section IdealAuth

variable {KD : Type} {d v w c m : Nat}

/-- The number of variants of the comparison world for `r` rounds, given the randomness of the
confirmations, the hash key and the masks of the parties. -/
def vol (d v w m r : Nat) : Nat := (roundSize ((d + v) + w) m * 2^(d + v))^r

/-- The verdict "there was a forgery". -/
def badV (s : DState d v w c m) : Bool := s.bad

/-- A statement on authenticity on an ideal key for one strategy and one way of counting `ev`.
In the state there are `a` shared and `e` extra unused pieces, all uniform and independent,
and the hash key of the data tag is uniform. Then a forgery happens in at most the fraction
`(a + e + r) · bound / dkeys.length` of variants: the adversary has one attempt for each
piece, already issued or future. -/
def AuthInv (dkeys : List KD) (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool)
    (bound : Nat) {r : Nat} (ev : CExp (d + v) w c m r → Nat) (plan : IPlan d v w c m r) :
    Prop :=
  ∀ (a e used : Nat) (log : List (Event d v w c m)),
    mass dkeys (fun kd => pend a e (fun us vs =>
      ev (compile (dhash kd) dir badV (idealState us vs used false log) plan))) ≤
    (a + e + r) * bound * ((2^(d + v))^(a + e) * vol d v w m r)

theorem pend_nil (e : Nat) (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    pend 0 e F = pend 0 e (fun _ vs => F [] vs) := by
  rw [pend_zero, pend_zero]

theorem pend_zero_zero (F : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    pend 0 0 F = F [] [] := by
  rw [pend_zero, mass_tapes_zero]
  rfl

/-- The count of the continuation after a slot as a function of the hash key, the packet seen,
the receiver's answer and the forgery flag. -/
private def after (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (ev : CExp (d + v) w c m r → Nat) (next : Packet d v → Bool → IPlan d v w c m r)
    (a e used : Nat) (log : List (Event d v w c m)) (kd : KD) (p : Packet d v) (ok f : Bool) :
    Nat :=
  pend a e (fun us vs => ev (compile (dhash kd) dir badV
    (idealState us vs (used + 1) f (.inr (p, ok) :: log)) (next p ok)))

private theorem after_le (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (ev : CExp (d + v) w c m r → Nat) (bounded : ∀ t, ev t ≤ vol d v w m r)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (a e used : Nat) (log : List (Event d v w c m)) (kd : KD) (p : Packet d v) (ok f : Bool) :
    after dhash dir ev next a e used log kd p ok f ≤ (2^(d + v))^(a + e) * vol d v w m r := by
  unfold after
  rw [← pend_const (d := d) (v := v) a e (vol d v w m r)]
  exact pend_mono (fun _ _ => bounded _)

private theorem auth_arith (N bound Q W P : Nat) :
    Q * W * (bound * P) + P * (N * bound * (Q * W)) = (N + 1) * bound * (Q * P * W) := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  congr 1 <;> ac_rfl

private theorem swap3 {A B C : Type} (as : List A) (bs : List B) (cs : List C)
    (f : A → B → C → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun x => f a b x))) =
      mass bs (fun b => mass cs (fun x => mass as (fun a => f a b x))) := by
  refine Eq.trans (mass_swap as bs _) ?_
  exact mass_congr _ (fun b => mass_swap as cs _)

/-- A slot of a shared piece: the forgery in it either happened (in at most `bound`), or the
receiver's answer is known in advance, and then the induction hypothesis applies. -/
private theorem slot_shared {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (axu : WC.AXU dkeys dhash bound) (dir : Nat → Bool) {r : Nat}
    (ev : CExp (d + v) w c m r → Nat) (bounded : ∀ t, ev t ≤ vol d v w m r)
    (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (ih : ∀ p ok, AuthInv dkeys dhash dir bound ev (next p ok))
    (a e used : Nat) (log : List (Event d v w c m)) :
    mass dkeys (fun kd => pend (a+1) e (fun us vs =>
      ev (compile (dhash kd) dir badV (idealState us vs used false log)
        (.slot x deliver next)))) ≤
    (a + 1 + e + r) * bound * ((2^(d + v))^(a + 1 + e) * vol d v w m r) := by
  have unfoldL : ∀ kd : KD,
      pend (a+1) e (fun us vs => ev (compile (dhash kd) dir badV
        (idealState us vs used false log) (.slot x deliver next))) =
      mass (words (d + v)) (fun u =>
        after dhash dir ev next a e used log kd (sealPacket (dhash kd) u x)
          (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)))
          (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
            decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x))) := by
    intro kd
    rw [pend_shared_cons]
    apply mass_congr
    intro u
    unfold after
    apply pend_congr
    intro us vs
    rw [compile_slot_shared, Bool.false_or]
  have split : ∀ (kd : KD) (u : BitVec (d + v)),
      after dhash dir ev next a e used log kd (sealPacket (dhash kd) u x)
          (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)))
          (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
            decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)) ≤
        (if (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
            decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)) = true
          then 1 else 0) * ((2^(d + v))^(a + e) * vol d v w m r) +
        after dhash dir ev next a e used log kd (sealPacket (dhash kd) u x)
          (decide (deliver (sealPacket (dhash kd) u x) = sealPacket (dhash kd) u x)) false := by
    intro kd u
    cases hfg : (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
        decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)) with
    | false =>
      rw [honest_answer (dhash kd) u x deliver hfg]
      exact Nat.le_add_left _ _
    | true =>
      rw [ite_eq_left rfl, Nat.one_mul]
      exact Nat.le_trans (after_le dhash dir ev bounded next a e used log kd _ _ _)
        (Nat.le_add_right _ _)
  have first : mass dkeys (fun kd => mass (words (d + v)) (fun u =>
        (if (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
            decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)) = true
          then 1 else 0) * ((2^(d + v))^(a + e) * vol d v w m r))) ≤
      (2^(d + v))^(a + e) * vol d v w m r * (bound * 2^(d + v)) := by
    rw [mass_congr _ (fun kd => mass_scale _ _ _), mass_scale, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (slot_forgery_count axu x deliver)
  have second : mass dkeys (fun kd => mass (words (d + v)) (fun u =>
        after dhash dir ev next a e used log kd (sealPacket (dhash kd) u x)
          (decide (deliver (sealPacket (dhash kd) u x) = sealPacket (dhash kd) u x)) false)) ≤
      2^(d + v) * ((a + e + r) * bound * ((2^(d + v))^(a + e) * vol d v w m r)) := by
    rw [mass_congr _ (fun kd => seal_all (dhash kd) x (fun p =>
      after dhash dir ev next a e used log kd p (decide (deliver p = p)) false)), swap3]
    calc mass (words d) (fun ct => mass (words v) (fun t => mass dkeys (fun kd =>
            after dhash dir ev next a e used log kd (ct, t)
              (decide (deliver (ct, t) = (ct, t))) false)))
        ≤ mass (words d) (fun _ => mass (words v) (fun _ =>
            (a + e + r) * bound * ((2^(d + v))^(a + e) * vol d v w m r))) :=
          mass_mono _ (fun ct => mass_mono _ (fun t =>
            ih (ct, t) (decide (deliver (ct, t) = (ct, t))) a e (used + 1)
              (.inr ((ct, t), decide (deliver (ct, t) = (ct, t))) :: log)))
      _ = 2^(d + v) * ((a + e + r) * bound * ((2^(d + v))^(a + e) * vol d v w m r)) := by
          rw [mass_congr _ (fun _ => mass_const _ _), mass_const, WC.words_length,
            WC.words_length, ← Nat.mul_assoc, ← Nat.pow_add]
  calc mass dkeys (fun kd => pend (a+1) e (fun us vs =>
          ev (compile (dhash kd) dir badV (idealState us vs used false log)
            (.slot x deliver next))))
      = mass dkeys (fun kd => mass (words (d + v)) (fun u =>
          after dhash dir ev next a e used log kd (sealPacket (dhash kd) u x)
            (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)))
            (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
              decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)))) :=
        mass_congr _ unfoldL
    _ ≤ mass dkeys (fun kd => mass (words (d + v)) (fun u =>
          (if (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
              decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)) = true
            then 1 else 0) * ((2^(d + v))^(a + e) * vol d v w m r) +
          after dhash dir ev next a e used log kd (sealPacket (dhash kd) u x)
            (decide (deliver (sealPacket (dhash kd) u x) = sealPacket (dhash kd) u x))
            false)) :=
        mass_mono _ (fun kd => mass_mono _ (fun u => split kd u))
    _ = mass dkeys (fun kd => mass (words (d + v)) (fun u =>
          (if (verify (dhash kd) u (deliver (sealPacket (dhash kd) u x)) &&
              decide ((deliver (sealPacket (dhash kd) u x)).1 ^^^ outOf u ≠ x)) = true
            then 1 else 0) * ((2^(d + v))^(a + e) * vol d v w m r))) +
        mass dkeys (fun kd => mass (words (d + v)) (fun u =>
          after dhash dir ev next a e used log kd (sealPacket (dhash kd) u x)
            (decide (deliver (sealPacket (dhash kd) u x) = sealPacket (dhash kd) u x))
            false)) := by
        rw [mass_congr _ (fun kd => mass_add _ _ _), mass_add]
    _ ≤ (2^(d + v))^(a + e) * vol d v w m r * (bound * 2^(d + v)) +
        2^(d + v) * ((a + e + r) * bound * ((2^(d + v))^(a + e) * vol d v w m r)) :=
        Nat.add_le_add first second
    _ = (a + 1 + e + r) * bound * ((2^(d + v))^(a + 1 + e) * vol d v w m r) := by
        have n1 : a + 1 + e + r = (a + e + r) + 1 := by omega
        have n2 : a + 1 + e = (a + e) + 1 := by omega
        rw [n1, n2, Nat.pow_succ]
        exact auth_arith _ _ _ _ _

end IdealAuth

section IdealAuthSlots

variable {KD : Type} {d v w c m : Nat}

/-- Alice's slot for Bob's extra piece: the slipped-in packet passes in at most the fraction
`1 / 2^v` of pieces, and after a rejection Bob's answer is known to the adversary. -/
private theorem slot_inject {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) {r : Nat}
    (ev : CExp (d + v) w c m r → Nat) (bounded : ∀ t, ev t ≤ vol d v w m r)
    (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (ih : ∀ p ok, AuthInv dkeys dhash dir bound ev (next p ok))
    (e used : Nat) (log : List (Event d v w c m)) (toBob : dir (used + 1) = true) :
    mass dkeys (fun kd => pend 0 (e+1) (fun us vs =>
      ev (compile (dhash kd) dir badV (idealState us vs used false log)
        (.slot x deliver next)))) ≤
    (0 + (e + 1) + r) * bound * ((2^(d + v))^(0 + (e + 1)) * vol d v w m r) := by
  have unfoldL : ∀ kd : KD,
      pend 0 (e+1) (fun us vs => ev (compile (dhash kd) dir badV
        (idealState us vs used false log) (.slot x deliver next))) =
      mass (words (d + v)) (fun y =>
        after dhash dir ev next 0 e used log kd (0, 0)
          (verify (dhash kd) y (deliver (0, 0))) (verify (dhash kd) y (deliver (0, 0)))) := by
    intro kd
    rw [pend_extra_cons]
    apply mass_congr
    intro y
    unfold after
    refine Eq.trans (pend_nil e _) (Eq.trans (pend_congr (fun us vs => ?_)) (pend_nil e _).symm)
    rw [compile_slot_inject _ _ _ _ _ _ _ _ _ _ _ toBob, Bool.false_or]
  have split : ∀ (kd : KD) (y : BitVec (d + v)),
      after dhash dir ev next 0 e used log kd (0, 0)
          (verify (dhash kd) y (deliver (0, 0))) (verify (dhash kd) y (deliver (0, 0))) ≤
        (if verify (dhash kd) y (deliver (0, 0)) = true then 1 else 0) *
            ((2^(d + v))^(0 + e) * vol d v w m r) +
          after dhash dir ev next 0 e used log kd (0, 0) false false := by
    intro kd y
    cases hv : verify (dhash kd) y (deliver (0, 0)) with
    | false => exact Nat.le_add_left _ _
    | true =>
      rw [ite_eq_left rfl, Nat.one_mul]
      exact Nat.le_trans (after_le dhash dir ev bounded next 0 e used log kd _ _ _)
        (Nat.le_add_right _ _)
  have first : mass dkeys (fun kd => mass (words (d + v)) (fun y =>
        (if verify (dhash kd) y (deliver (0, 0)) = true then 1 else 0) *
          ((2^(d + v))^(0 + e) * vol d v w m r))) ≤
      (2^(d + v))^(0 + e) * vol d v w m r * (bound * 2^(d + v)) := by
    rw [mass_congr _ (fun kd => mass_scale _ _ _), mass_scale,
      mass_congr _ (fun kd => verify_count (dhash kd) (deliver (0, 0))), mass_const, Nat.mul_comm]
    apply Nat.mul_le_mul_left
    calc dkeys.length * 2^d ≤ bound * 2^v * 2^d := Nat.mul_le_mul_right _ big
      _ = bound * 2^(d + v) := by rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2^v)]
  have second : mass dkeys (fun kd => mass (words (d + v)) (fun _ =>
        after dhash dir ev next 0 e used log kd (0, 0) false false)) ≤
      2^(d + v) * ((0 + e + r) * bound * ((2^(d + v))^(0 + e) * vol d v w m r)) := by
    rw [mass_congr _ (fun kd => mass_const _ _), mass_scale_left, WC.words_length]
    exact Nat.mul_le_mul_left _ (ih (0, 0) false 0 e (used + 1) (.inr ((0, 0), false) :: log))
  calc mass dkeys (fun kd => pend 0 (e+1) (fun us vs =>
          ev (compile (dhash kd) dir badV (idealState us vs used false log)
            (.slot x deliver next))))
      = mass dkeys (fun kd => mass (words (d + v)) (fun y =>
          after dhash dir ev next 0 e used log kd (0, 0)
            (verify (dhash kd) y (deliver (0, 0))) (verify (dhash kd) y (deliver (0, 0))))) :=
        mass_congr _ unfoldL
    _ ≤ mass dkeys (fun kd => mass (words (d + v)) (fun y =>
          (if verify (dhash kd) y (deliver (0, 0)) = true then 1 else 0) *
              ((2^(d + v))^(0 + e) * vol d v w m r) +
            after dhash dir ev next 0 e used log kd (0, 0) false false)) :=
        mass_mono _ (fun kd => mass_mono _ (fun y => split kd y))
    _ = mass dkeys (fun kd => mass (words (d + v)) (fun y =>
          (if verify (dhash kd) y (deliver (0, 0)) = true then 1 else 0) *
            ((2^(d + v))^(0 + e) * vol d v w m r))) +
        mass dkeys (fun kd => mass (words (d + v)) (fun _ =>
          after dhash dir ev next 0 e used log kd (0, 0) false false)) := by
        rw [mass_congr _ (fun kd => mass_add _ _ _), mass_add]
    _ ≤ (2^(d + v))^(0 + e) * vol d v w m r * (bound * 2^(d + v)) +
        2^(d + v) * ((0 + e + r) * bound * ((2^(d + v))^(0 + e) * vol d v w m r)) :=
        Nat.add_le_add first second
    _ = (0 + (e + 1) + r) * bound * ((2^(d + v))^(0 + (e + 1)) * vol d v w m r) := by
        have n1 : 0 + (e + 1) + r = (0 + e + r) + 1 := by omega
        have n2 : 0 + (e + 1) = (0 + e) + 1 := by omega
        rw [n1, n2, Nat.pow_succ]
        exact auth_arith _ _ _ _ _

/-- Bob's slot for his extra piece: there is nothing to forge, and Bob's packet is uniform. -/
private theorem slot_bob {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (dir : Nat → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (ih : ∀ p ok, AuthInv dkeys dhash dir bound ev (next p ok))
    (e used : Nat) (log : List (Event d v w c m)) (toAlice : ¬ (dir (used + 1) = true)) :
    mass dkeys (fun kd => pend 0 (e+1) (fun us vs =>
      ev (compile (dhash kd) dir badV (idealState us vs used false log)
        (.slot x deliver next)))) ≤
    (0 + (e + 1) + r) * bound * ((2^(d + v))^(0 + (e + 1)) * vol d v w m r) := by
  have unfoldL : ∀ kd : KD,
      pend 0 (e+1) (fun us vs => ev (compile (dhash kd) dir badV
        (idealState us vs used false log) (.slot x deliver next))) =
      mass (words (d + v)) (fun y =>
        after dhash dir ev next 0 e used log kd (sealPacket (dhash kd) y x) false false) := by
    intro kd
    rw [pend_extra_cons]
    apply mass_congr
    intro y
    unfold after
    refine Eq.trans (pend_nil e _) (Eq.trans (pend_congr (fun us vs => ?_)) (pend_nil e _).symm)
    rw [compile_slot_bob _ _ _ _ _ _ _ _ _ _ _ toAlice]
  have main : mass dkeys (fun kd => mass (words (d + v)) (fun y =>
        after dhash dir ev next 0 e used log kd (sealPacket (dhash kd) y x) false false)) ≤
      2^(d + v) * ((0 + e + r) * bound * ((2^(d + v))^(0 + e) * vol d v w m r)) := by
    rw [mass_congr _ (fun kd => seal_all (dhash kd) x (fun p =>
      after dhash dir ev next 0 e used log kd p false false)), swap3]
    calc mass (words d) (fun ct => mass (words v) (fun t => mass dkeys (fun kd =>
            after dhash dir ev next 0 e used log kd (ct, t) false false)))
        ≤ mass (words d) (fun _ => mass (words v) (fun _ =>
            (0 + e + r) * bound * ((2^(d + v))^(0 + e) * vol d v w m r))) :=
          mass_mono _ (fun ct => mass_mono _ (fun t =>
            ih (ct, t) false 0 e (used + 1) (.inr ((ct, t), false) :: log)))
      _ = 2^(d + v) * ((0 + e + r) * bound * ((2^(d + v))^(0 + e) * vol d v w m r)) := by
          rw [mass_congr _ (fun _ => mass_const _ _), mass_const, WC.words_length,
            WC.words_length, ← Nat.mul_assoc, ← Nat.pow_add]
  rw [mass_congr _ unfoldL]
  refine Nat.le_trans main ?_
  have n1 : 0 + (e + 1) + r = (0 + e + r) + 1 := by omega
  have n2 : 0 + (e + 1) = (0 + e) + 1 := by omega
  rw [n1, n2, Nat.pow_succ, ← auth_arith]
  exact Nat.le_add_left _ _

/-- A data slot on an ideal key, all cases. The count `ev` is arbitrary as long as it does not
exceed the number of variants: this is the induction step both for the main rounds and for
the single ones. -/
theorem slot_auth {bound : Nat} {dkeys : List KD} {dhash : KD → BitVec d → BitVec v}
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    {r : Nat} (ev : CExp (d + v) w c m r → Nat) (bounded : ∀ t, ev t ≤ vol d v w m r)
    (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (ih : ∀ p ok, AuthInv dkeys dhash dir bound ev (next p ok)) :
    AuthInv dkeys dhash dir bound ev (.slot x deliver next) := by
  intro a e used log
  cases a with
  | succ a => exact slot_shared axu dir ev bounded x deliver next ih a e used log
  | zero =>
    cases e with
    | succ e =>
      by_cases toBob : dir (used + 1) = true
      · exact slot_inject big dir ev bounded x deliver next ih e used log toBob
      · exact slot_bob dir ev x deliver next ih e used log toBob
    | zero =>
      have h := ih (0, 0) false 0 0 used log
      rw [mass_congr _ (fun kd => pend_zero_zero _)] at h
      rw [mass_congr _ (fun kd => pend_zero_zero _),
        mass_congr _ (fun kd => congrArg ev (compile_slot_void (dhash kd) dir badV x deliver next
          used false log))]
      exact h

end IdealAuthSlots

section IdealAuthRounds

variable {KD K : Type} {d v w c m : Nat}

private theorem leaf_ideal (hash : K → BitVec ((d + v) + w) → BitVec w)
    (t : CExp (d + v) w c m 0) (k : K) (padA padB : BitVec w) :
    (if verdictOf t = true then 1 else 0) = expIdealW hash .nil t k padA padB := by
  cases t with
  | leaf b => rfl

private theorem vol_succ (d v w m r : Nat) :
    roundSize ((d + v) + w) m * (2^(d + v) * vol d v w m r) = vol d v w m (r+1) := by
  unfold vol
  rw [Nat.pow_succ]
  ac_rfl

private theorem pull_round {X Y : Type} (xs : List X) (ys : List Y) (dkeys : List KD)
    (a e : Nat) (B : X → Y → KD → List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) :
    mass dkeys (fun kd => pend a e (fun us vs =>
        mass xs (fun x => mass ys (fun y => B x y kd us vs)))) =
      mass xs (fun x => mass ys (fun y => mass dkeys (fun kd => pend a e (B x y kd)))) := by
  have inner : ∀ kd : KD,
      pend a e (fun us vs => mass xs (fun x => mass ys (fun y => B x y kd us vs))) =
        mass xs (fun x => mass ys (fun y => pend a e (B x y kd))) := by
    intro kd
    rw [pend_mass a e xs (fun x us vs => mass ys (fun y => B x y kd us vs))]
    exact mass_congr _ (fun x => pend_mass a e ys (fun y us vs => B x y kd us vs))
  rw [mass_congr _ inner]
  exact swap3 dkeys xs ys (fun kd x y => pend a e (B x y kd))

/-- The count of the continuation after an accepted round, while Alice continues. -/
private def contMain (hash : K → BitVec ((d + v) + w) → BitVec w)
    (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (next : CView ((d + v) + w) c m w → IPlan d v w c m r) (ρs : Tape (Coin c m) r) (k : K)
    (padA padB : BitVec w) (used : Nat) (log : List (Event d v w c m))
    (cv : CView ((d + v) + w) c m w) (kd : KD) (us vs : List (BitVec (d + v))) : Nat :=
  expIdealW hash ρs (compile (dhash kd) dir badV
    (idealState us vs used false (.inl cv :: log)) (next cv)) k padA padB

/-- The count of the continuation in single rounds. -/
private def contSolo (hash : K → BitVec ((d + v) + w) → BitVec w)
    (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (next : CView ((d + v) + w) c m w → IPlan d v w c m r) (ρs : Tape (Coin c m) r) (k : K)
    (padB : BitVec w) (used : Nat) (log : List (Event d v w c m))
    (cv : CView ((d + v) + w) c m w) (kd : KD) (us vs : List (BitVec (d + v))) : Nat :=
  expSoloIdealW hash ρs (compile (dhash kd) dir badV
    (idealState us vs used false (.inl cv :: log)) (next cv)) k padB

private theorem step_shared (bound N Q P V : Nat) :
    (N + 1) * bound * (Q * P * V) = (N + 1) * bound * (Q * (P * V)) := by
  rw [Nat.mul_assoc Q P V]

private theorem round_main (hash : K → BitVec ((d + v) + w) → BitVec w) {bound : Nat}
    {dkeys : List KD} {dhash : KD → BitVec d → BitVec v} (dir : Nat → Bool) {r : Nat}
    (A : CAttack ((d + v) + w) c m w)
    (post : CView ((d + v) + w) c m w → IPlan d v w c m 0)
    (next : CView ((d + v) + w) c m w → IPlan d v w c m r)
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
  intro a e used log
  have unfoldL : ∀ (kd : KD) (us vs : List (BitVec (d + v))),
      expIdealW hash (.cons ρ ρs)
          (compile (dhash kd) dir badV (idealState us vs used false log) (.round A post next))
          k padA padB =
        mass (words ((d + v) + w)) (fun key => mass (tapes (words ((d + v) + w)) m)
          (fun masks =>
            if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
              if aliceOk A ρ
                  (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
                mass (words (d + v)) (fun u =>
                  contMain hash dhash dir next ρs k (padOf key)
                    (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
                    (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                    kd (us ++ [u]) vs)
              else
                mass (words (d + v)) (fun u =>
                  contSolo hash dhash dir next ρs k
                    (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
                    (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                    kd us (vs ++ [u]))
            else
              expIdealW hash .nil (compile (dhash kd) dir badV
                  (idealState us vs used false
                    (.inl (lift A ρ
                      (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) :: log))
                  (post (lift A ρ
                    (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))))
                  k padA padB *
                (2^(d + v) * vol d v w m r))) := by
    intro kd us vs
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
        unfold contMain
        rw [idealState_push_shared]
      · rw [ite_eq_right ok, ite_eq_right ok]
        rfl
    · rw [ite_eq_right ans, ite_eq_right ans, leaf_ideal hash _ k padA padB]
      rfl
  have step : ∀ (key : BitVec ((d + v) + w)) (masks : Tape (BitVec ((d + v) + w)) m),
      mass dkeys (fun kd => pend a e (fun us vs =>
        if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
          if aliceOk A ρ
              (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
            mass (words (d + v)) (fun u =>
              contMain hash dhash dir next ρs k (padOf key)
                (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
                (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                kd (us ++ [u]) vs)
          else
            mass (words (d + v)) (fun u =>
              contSolo hash dhash dir next ρs k
                (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
                (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                kd us (vs ++ [u]))
        else
          expIdealW hash .nil (compile (dhash kd) dir badV
              (idealState us vs used false
                (.inl (lift A ρ
                  (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) :: log))
              (post (lift A ρ
                (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))))
              k padA padB *
            (2^(d + v) * vol d v w m r))) ≤
      (a + e + (r + 1)) * bound * ((2^(d + v))^(a + e) * (2^(d + v) * vol d v w m r)) := by
    intro key masks
    by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
    · by_cases ok :
          aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
      · rw [mass_congr _ (fun kd => pend_congr (fun us vs => by
          rw [ite_eq_left ans, ite_eq_left ok]))]
        rw [mass_congr _ (fun kd => (pend_mass a e (words (d + v)) (fun u us vs =>
            contMain hash dhash dir next ρs k (padOf key)
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
              kd (us ++ [u]) vs)).trans
          (pend_shared_snoc a e (contMain hash dhash dir next ρs k (padOf key)
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) kd)))]
        refine Nat.le_trans (ihMain _ ρs k _ _ (a + 1) e used _) (Nat.le_of_eq ?_)
        have n1 : a + 1 + e + r = (a + e + r) + 1 := by omega
        have n2 : a + 1 + e = (a + e) + 1 := by omega
        have n3 : a + e + (r + 1) = (a + e + r) + 1 := by omega
        rw [n1, n2, n3, Nat.pow_succ]
        exact step_shared _ _ _ _ _
      · rw [mass_congr _ (fun kd => pend_congr (fun us vs => by
          rw [ite_eq_left ans, ite_eq_right ok]))]
        rw [mass_congr _ (fun kd => (pend_mass a e (words (d + v)) (fun u us vs =>
            contSolo hash dhash dir next ρs k
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
              kd us (vs ++ [u]))).trans
          (pend_extra_snoc a e (contSolo hash dhash dir next ρs k
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) kd)))]
        refine Nat.le_trans (ihSolo _ ρs k _ a (e + 1) used _) (Nat.le_of_eq ?_)
        have n1 : a + (e + 1) + r = (a + e + r) + 1 := by omega
        have n2 : a + (e + 1) = (a + e) + 1 := by omega
        have n3 : a + e + (r + 1) = (a + e + r) + 1 := by omega
        rw [n1, n2, n3, Nat.pow_succ]
        exact step_shared _ _ _ _ _
    · rw [mass_congr _ (fun kd => pend_congr (fun us vs => by rw [ite_eq_right ans])),
        mass_congr _ (fun kd => pend_scale a e _ _), mass_scale]
      have hp := ihPost
        (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) k padA padB
        a e used
        (.inl (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) :: log)
      have v0 : vol d v w m 0 = 1 := rfl
      rw [v0, Nat.mul_one, Nat.add_zero] at hp
      calc _ ≤ (a + e) * bound * (2^(d + v))^(a + e) * (2^(d + v) * vol d v w m r) :=
            Nat.mul_le_mul_right _ hp
        _ ≤ (a + e + (r + 1)) * bound * (2^(d + v))^(a + e) * (2^(d + v) * vol d v w m r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.le_add_right _ _)))
        _ = _ := Nat.mul_assoc _ _ _
  rw [mass_congr _ (fun kd => pend_congr (fun us vs => unfoldL kd us vs)), pull_round]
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
    (post : CView ((d + v) + w) c m w → IPlan d v w c m 0)
    (next : CView ((d + v) + w) c m w → IPlan d v w c m r)
    (ihPost : ∀ (cv : CView ((d + v) + w) c m w) (k : K) (padA padB : BitVec w),
      AuthInv dkeys dhash dir bound (fun t => expIdealW hash .nil t k padA padB) (post cv))
    (ihSolo : ∀ (cv : CView ((d + v) + w) c m w) (ρs : Tape (Coin c m) r) (k : K)
      (padB : BitVec w),
      AuthInv dkeys dhash dir bound (fun t => expSoloIdealW hash ρs t k padB) (next cv))
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w) :
    AuthInv dkeys dhash dir bound (fun t => expSoloIdealW hash (.cons ρ ρs) t k padB)
      (.round A post next) := by
  intro a e used log
  have unfoldL : ∀ (kd : KD) (us vs : List (BitVec (d + v))),
      expSoloIdealW hash (.cons ρ ρs)
          (compile (dhash kd) dir badV (idealState us vs used false log) (.round A post next))
          k padB =
        if soloAccepts hash A k padB = true then
          roundSize ((d + v) + w) m * mass (words (d + v)) (fun u =>
            contSolo hash dhash dir next ρs k (padOf (soloKey A)) used log (soloView A true)
              kd us (vs ++ [u]))
        else
          expIdealW hash .nil (compile (dhash kd) dir badV
              (idealState us vs used false (.inl (soloView A false) :: log))
              (post (soloView A false))) k padB padB *
            vol d v w m (r+1) := by
    intro kd us vs
    rw [compile, expSoloIdealW]
    by_cases acc : soloAccepts hash A k padB = true
    · rw [ite_eq_left acc, ite_eq_left acc]
      rfl
    · rw [ite_eq_right acc, ite_eq_right acc, leaf_ideal hash _ k padB padB]
      rfl
  rw [mass_congr _ (fun kd => pend_congr (fun us vs => unfoldL kd us vs))]
  by_cases acc : soloAccepts hash A k padB = true
  · rw [mass_congr _ (fun kd => pend_congr (fun us vs => by rw [ite_eq_left acc])),
      mass_congr _ (fun kd => (pend_scale_left a e _ _).trans (congrArg _
        ((pend_mass a e (words (d + v)) (fun u us vs =>
          contSolo hash dhash dir next ρs k (padOf (soloKey A)) used log (soloView A true)
            kd us (vs ++ [u]))).trans
        (pend_extra_snoc a e (contSolo hash dhash dir next ρs k (padOf (soloKey A)) used log
          (soloView A true) kd))))), mass_scale_left]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (ihSolo _ ρs k _ a (e + 1) used _))
      (Nat.le_of_eq ?_)
    have n1 : a + (e + 1) + r = (a + e + r) + 1 := by omega
    have n2 : a + (e + 1) = (a + e) + 1 := by omega
    have n3 : a + e + (r + 1) = (a + e + r) + 1 := by omega
    rw [n1, n2, n3, Nat.pow_succ, ← vol_succ]
    ac_rfl
  · rw [mass_congr _ (fun kd => pend_congr (fun us vs => by rw [ite_eq_right acc])),
      mass_congr _ (fun kd => pend_scale a e _ _), mass_scale]
    have hp := ihPost (soloView A false) k padB padB a e used (.inl (soloView A false) :: log)
    have v0 : vol d v w m 0 = 1 := rfl
    rw [v0, Nat.mul_one, Nat.add_zero] at hp
    calc _ ≤ (a + e) * bound * (2^(d + v))^(a + e) * vol d v w m (r+1) :=
          Nat.mul_le_mul_right _ hp
      _ ≤ (a + e + (r + 1)) * bound * (2^(d + v))^(a + e) * vol d v w m (r+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.le_add_right _ _)))
      _ = _ := Nat.mul_assoc _ _ _

/-- Authenticity of data on an ideal key under any interleaving of rounds and slots. The hash
key of the data tag is uniform on `dkeys`, the family is AXU with a parameter `bound` not
smaller than the fraction `1 / 2^v`; the pieces are uniform, independent and equal for the
two parties; Bob's extra pieces are uniform as well. Then for any strategy, for any
randomness of the confirmations, any hash key of the rounds and any masks of the parties, a
forgery happens in at most the fraction `(a + e + r) · bound / dkeys.length` of variants: `a`
and `e` are the unused pieces at the start, `r` the remaining rounds. It holds both for
ordinary rounds and for single ones. The adversary chooses the attack on a round from
everything it saw in the data slots. -/
theorem auth_inv (hash : K → BitVec ((d + v) + w) → BitVec w) {bound : Nat} {dkeys : List KD}
    {dhash : KD → BitVec d → BitVec v} (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) :
    ∀ {r : Nat} (plan : IPlan d v w c m r),
      (∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
        AuthInv dkeys dhash dir bound (fun t => expIdealW hash ρs t k padA padB) plan) ∧
      (∀ (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w),
        AuthInv dkeys dhash dir bound (fun t => expSoloIdealW hash ρs t k padB) plan) := by
  intro r plan
  induction plan with
  | done =>
    constructor
    · intro ρs k padA padB a e used log
      cases ρs
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
      have z : ∀ kd : KD, pend a e (fun us vs =>
          expIdealW hash Tape.nil
            (compile (dhash kd) dir badV (idealState us vs used false log) IPlan.done)
            k padA padB) = 0 := by
        intro kd
        refine Eq.trans (pend_congr (G := fun _ _ => 0) (fun us vs => ?_)) ?_
        · rfl
        · rw [pend_const, Nat.mul_zero]
      exact (mass_congr _ z).trans (by rw [mass_const, Nat.mul_zero])
    · intro ρs k padB a e used log
      cases ρs
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
      have z : ∀ kd : KD, pend a e (fun us vs =>
          expSoloIdealW hash Tape.nil
            (compile (dhash kd) dir badV (idealState us vs used false log) IPlan.done)
            k padB) = 0 := by
        intro kd
        refine Eq.trans (pend_congr (G := fun _ _ => 0) (fun us vs => ?_)) ?_
        · rfl
        · rw [pend_const, Nat.mul_zero]
      exact (mass_congr _ z).trans (by rw [mass_const, Nat.mul_zero])
  | slot x deliver next ih =>
    constructor
    · intro ρs k padA padB
      exact slot_auth axu big dir _ (fun t => expIdealW_le hash t ρs k padA padB) x deliver next
        (fun p ok => (ih p ok).1 ρs k padA padB)
    · intro ρs k padB
      exact slot_auth axu big dir _ (fun t => expSoloIdealW_le hash t ρs k padB) x deliver next
        (fun p ok => (ih p ok).2 ρs k padB)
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

end IdealAuthRounds

/-! ## Secrecy of data on an ideal key -/

section IdealSecrecy

variable {d v w c m : Nat}

/-- A verdict by the log of observations: a check that is given everything the adversary
saw. -/
def logV (T : List (Event d v w c m) → Bool) (s : DState d v w c m) : Bool := T s.log

/-- If the verdict is passed only on the log, the game does not depend on the forgery flag. -/
theorem compile_bad (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) : ∀ {r : Nat} (plan : IPlan d v w c m r)
      (qs : List (BitVec (d + v) × BitVec (d + v))) (qe : List (BitVec (d + v))) (used : Nat)
      (b₁ b₂ : Bool) (log : List (Event d v w c m)),
      compile h dir (logV T) ⟨qs, qe, used, b₁, log⟩ plan =
        compile h dir (logV T) ⟨qs, qe, used, b₂, log⟩ plan := by
  intro r plan
  induction plan with
  | done =>
    intro qs qe used b₁ b₂ log
    rfl
  | slot x deliver next ih =>
    intro qs qe used b₁ b₂ log
    rw [compile, compile]
    show compile h dir (logV T) (slotStep h dir x deliver qs qe used b₁ log).2
        (next (slotStep h dir x deliver qs qe used b₁ log).1.1
          (slotStep h dir x deliver qs qe used b₁ log).1.2) =
      compile h dir (logV T) (slotStep h dir x deliver qs qe used b₂ log).2
        (next (slotStep h dir x deliver qs qe used b₂ log).1.1
          (slotStep h dir x deliver qs qe used b₂ log).1.2)
    match qs, qe with
    | (a, b) :: qs, qe =>
      by_cases hd : dir (used + 1) = true
      · rw [slotStep, slotStep, ite_eq_left hd, ite_eq_left hd]
        exact ih _ _ _ _ _ _ _ _
      · rw [slotStep, slotStep, ite_eq_right hd, ite_eq_right hd]
        exact ih _ _ _ _ _ _ _ _
    | [], y :: qe =>
      by_cases hd : dir (used + 1) = true
      · rw [slotStep, slotStep, ite_eq_left hd, ite_eq_left hd]
        exact ih _ _ _ _ _ _ _ _
      · rw [slotStep, slotStep, ite_eq_right hd, ite_eq_right hd]
        exact ih _ _ _ _ _ _ _ _
    | [], [] => exact ih _ _ _ _ _ _ _ _
  | round A post next ihPost ihNext =>
    intro qs qe used b₁ b₂ log
    rw [compile, compile]
    congr 1
    · funext cv
      exact congrArg verdictOf (ihPost cv qs qe used b₁ b₂ (.inl cv :: log))
    · funext cv oa ob
      cases oa with
      | none => exact ihNext cv qs (qe ++ [ob]) used b₁ b₂ (.inl cv :: log)
      | some a => exact ihNext cv (qs ++ [(a, ob)]) qe used b₁ b₂ (.inl cv :: log)

theorem compile_ideal_bad (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (plan : IPlan d v w c m r)
    (us vs : List (BitVec (d + v))) (used : Nat) (b : Bool) (log : List (Event d v w c m)) :
    compile h dir (logV T) (idealState us vs used b log) plan =
      compile h dir (logV T) (idealState us vs used false log) plan :=
  compile_bad h dir T plan _ _ _ _ _ _

/-- A statement on secrecy on an ideal key for one strategy and one way of counting: the
number of variants in which the check on the log fires does not change if all messages are
replaced by zeros. The tag hash function is arbitrary and may be known to the adversary. -/
def SecInv (h : BitVec d → BitVec v) (dir : Nat → Bool) (T : List (Event d v w c m) → Bool)
    {r : Nat} (ev : CExp (d + v) w c m r → Nat) (plan : IPlan d v w c m r) : Prop :=
  ∀ (a e used : Nat) (log : List (Event d v w c m)),
    pend a e (fun us vs =>
      ev (compile h dir (logV T) (idealState us vs used false log) plan)) =
    pend a e (fun us vs =>
      ev (compile h dir (logV T) (idealState us vs used false log) plan.blank))

private theorem seal_mass (h : BitVec d → BitVec v) (x : BitVec d)
    (F : Packet d v → BitVec v → Nat) :
    mass (words (d + v)) (fun u => F (sealPacket h u x) (padOf u)) =
      mass (words d) (fun ct => mass (words v) (fun b => F (ct, tag h b ct) b)) := by
  rw [KeyGrowth.mass_split]
  simp only [sealPacket, KeyGrowth.outOf_joinKey, KeyGrowth.padOf_joinKey]
  exact xor_mass x (fun ct => mass (words v) (fun b => F (ct, tag h b ct) b))

/-- A slot of a shared piece as a sum over packets: the message does not enter this form. -/
private theorem shared_form (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (a e used : Nat) (log : List (Event d v w c m)) :
    pend (a+1) e (fun us vs =>
      ev (compile h dir (logV T) (idealState us vs used false log) (.slot x deliver next))) =
    mass (words d) (fun ct => mass (words v) (fun b =>
      pend a e (fun us vs => ev (compile h dir (logV T)
        (idealState us vs (used + 1) false
          (.inr ((ct, tag h b ct),
            decide (tag h b (deliver (ct, tag h b ct)).1 = (deliver (ct, tag h b ct)).2)) :: log))
        (next (ct, tag h b ct)
          (decide (tag h b (deliver (ct, tag h b ct)).1 = (deliver (ct, tag h b ct)).2))))))) := by
  rw [pend_shared_cons]
  refine Eq.trans (mass_congr _ (fun u => ?_)) (seal_mass h x (fun p b =>
    pend a e (fun us vs => ev (compile h dir (logV T)
      (idealState us vs (used + 1) false
        (.inr (p, decide (tag h b (deliver p).1 = (deliver p).2)) :: log))
      (next p (decide (tag h b (deliver p).1 = (deliver p).2)))))))
  apply pend_congr
  intro us vs
  rw [compile_slot_shared, compile_ideal_bad]
  rfl

/-- Alice's slot for Bob's extra piece: only Bob's answer enters the observation. -/
private theorem inject_form (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (e used : Nat) (log : List (Event d v w c m)) (toBob : dir (used + 1) = true) :
    pend 0 (e+1) (fun us vs =>
      ev (compile h dir (logV T) (idealState us vs used false log) (.slot x deliver next))) =
    mass (words (d + v)) (fun y =>
      pend 0 e (fun us vs => ev (compile h dir (logV T)
        (idealState us vs (used + 1) false (.inr ((0, 0), verify h y (deliver (0, 0))) :: log))
        (next (0, 0) (verify h y (deliver (0, 0))))))) := by
  rw [pend_extra_cons]
  apply mass_congr
  intro y
  refine Eq.trans (pend_nil e _) (Eq.trans (pend_congr (fun us vs => ?_)) (pend_nil e _).symm)
  rw [compile_slot_inject _ _ _ _ _ _ _ _ _ _ _ toBob, compile_ideal_bad]

/-- Bob's slot for his extra piece as a sum over packets. -/
private theorem bob_form (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (e used : Nat) (log : List (Event d v w c m)) (toAlice : ¬ (dir (used + 1) = true)) :
    pend 0 (e+1) (fun us vs =>
      ev (compile h dir (logV T) (idealState us vs used false log) (.slot x deliver next))) =
    mass (words d) (fun ct => mass (words v) (fun t =>
      pend 0 e (fun us vs => ev (compile h dir (logV T)
        (idealState us vs (used + 1) false (.inr ((ct, t), false) :: log))
        (next (ct, t) false))))) := by
  rw [pend_extra_cons]
  refine Eq.trans (mass_congr _ (fun y => ?_)) (seal_all h x (fun p =>
    pend 0 e (fun us vs => ev (compile h dir (logV T)
      (idealState us vs (used + 1) false (.inr (p, false) :: log)) (next p false)))))
  refine Eq.trans (pend_nil e _) (Eq.trans (pend_congr (fun us vs => ?_)) (pend_nil e _).symm)
  rw [compile_slot_bob _ _ _ _ _ _ _ _ _ _ _ toAlice]

/-- A data slot on an ideal key: the adversary's observations do not depend on the message.
The count `ev` is arbitrary: this is the induction step both for the main rounds and for the
single ones. -/
theorem slot_sec (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (T : List (Event d v w c m) → Bool) {r : Nat} (ev : CExp (d + v) w c m r → Nat)
    (x : BitVec d) (deliver : Packet d v → Packet d v)
    (next : Packet d v → Bool → IPlan d v w c m r)
    (ih : ∀ p ok, SecInv h dir T ev (next p ok)) :
    SecInv h dir T ev (.slot x deliver next) := by
  intro a e used log
  show pend a e (fun us vs => ev (compile h dir (logV T) (idealState us vs used false log)
      (.slot x deliver next))) =
    pend a e (fun us vs => ev (compile h dir (logV T) (idealState us vs used false log)
      (.slot 0 deliver (fun p ok => (next p ok).blank))))
  cases a with
  | succ a =>
    rw [shared_form, shared_form]
    exact mass_congr _ (fun ct => mass_congr _ (fun b => ih _ _ a e (used + 1) _))
  | zero =>
    cases e with
    | succ e =>
      by_cases toBob : dir (used + 1) = true
      · rw [inject_form h dir T ev x deliver next e used log toBob,
          inject_form h dir T ev 0 deliver (fun p ok => (next p ok).blank) e used log toBob]
        exact mass_congr _ (fun y => ih _ _ 0 e (used + 1) _)
      · rw [bob_form h dir T ev x deliver next e used log toBob,
          bob_form h dir T ev 0 deliver (fun p ok => (next p ok).blank) e used log toBob]
        exact mass_congr _ (fun ct => mass_congr _ (fun t => ih _ _ 0 e (used + 1) _))
    | zero =>
      have hh := ih (0, 0) false 0 0 used log
      rw [pend_zero_zero, pend_zero_zero] at hh
      rw [pend_zero_zero, pend_zero_zero, compile_slot_void, compile_slot_void]
      exact hh

end IdealSecrecy

section IdealRounds

variable {K : Type} {d v w c m : Nat}

/-- The count of the continuation after a round in the comparison world, while Alice
continues. The verdict is arbitrary. -/
private def gMain (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (V : DState d v w c m → Bool) {r : Nat}
    (next : CView ((d + v) + w) c m w → IPlan d v w c m r) (ρs : Tape (Coin c m) r) (k : K)
    (padA padB : BitVec w) (used : Nat) (log : List (Event d v w c m))
    (cv : CView ((d + v) + w) c m w) (us vs : List (BitVec (d + v))) : Nat :=
  expIdealW hash ρs (compile h dir V (idealState us vs used false (.inl cv :: log)) (next cv))
    k padA padB

/-- The count of the continuation in single rounds. -/
private def gSolo (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (V : DState d v w c m → Bool) {r : Nat}
    (next : CView ((d + v) + w) c m w → IPlan d v w c m r) (ρs : Tape (Coin c m) r) (k : K)
    (padB : BitVec w) (used : Nat) (log : List (Event d v w c m))
    (cv : CView ((d + v) + w) c m w) (us vs : List (BitVec (d + v))) : Nat :=
  expSoloIdealW hash ρs (compile h dir V (idealState us vs used false (.inl cv :: log)) (next cv))
    k padB

private theorem pend_branch (a e : Nat) (ans ok : Prop) [Decidable ans] [Decidable ok]
    (Fm Fs Fp : List (BitVec (d + v)) → List (BitVec (d + v)) → Nat) (C : Nat) :
    pend a e (fun us vs =>
      if ans then
        (if ok then mass (words (d + v)) (fun u => Fm (us ++ [u]) vs)
          else mass (words (d + v)) (fun u => Fs us (vs ++ [u])))
      else Fp us vs * C) =
    if ans then (if ok then pend (a+1) e Fm else pend a (e+1) Fs) else pend a e Fp * C := by
  by_cases ha : ans
  · by_cases ho : ok
    · rw [ite_eq_left ha, ite_eq_left ho,
        pend_congr (fun us vs => by rw [ite_eq_left ha, ite_eq_left ho]),
        pend_mass a e (words (d + v)) (fun u us vs => Fm (us ++ [u]) vs)]
      exact pend_shared_snoc a e Fm
    · rw [ite_eq_left ha, ite_eq_right ho,
        pend_congr (fun us vs => by rw [ite_eq_left ha, ite_eq_right ho]),
        pend_mass a e (words (d + v)) (fun u us vs => Fs us (vs ++ [u]))]
      exact pend_extra_snoc a e Fs
  · rw [ite_eq_right ha, pend_congr (fun us vs => by rw [ite_eq_right ha]), pend_scale]

private theorem leaf_ideal' (hash : K → BitVec ((d + v) + w) → BitVec w)
    (t : CExp (d + v) w c m 0) (k : K) (padA padB : BitVec w) :
    (if verdictOf t = true then 1 else 0) = expIdealW hash .nil t k padA padB := by
  cases t with
  | leaf b => rfl

/-- A round in the comparison world, while Alice continues, after summation over the unused
pieces: an accepted round adds one piece, shared or extra. -/
private theorem pend_round_main (hash : K → BitVec ((d + v) + w) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : DState d v w c m → Bool) {r : Nat}
    (A : CAttack ((d + v) + w) c m w)
    (post : CView ((d + v) + w) c m w → IPlan d v w c m 0)
    (next : CView ((d + v) + w) c m w → IPlan d v w c m r)
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w)
    (a e used : Nat) (log : List (Event d v w c m)) :
    pend a e (fun us vs => expIdealW hash (.cons ρ ρs)
      (compile h dir V (idealState us vs used false log) (.round A post next)) k padA padB) =
    mass (words ((d + v) + w)) (fun key => mass (tapes (words ((d + v) + w)) m) (fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
        (if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
          pend (a+1) e (gMain hash h dir V next ρs k (padOf key)
            (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
        else
          pend a (e+1) (gSolo hash h dir V next ρs k
            (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))))
      else
        pend a e (gMain hash h dir V post Tape.nil k padA padB used log
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) *
          (2^(d + v) * vol d v w m r))) := by
  have unfoldL : ∀ us vs : List (BitVec (d + v)),
      expIdealW hash (.cons ρ ρs)
          (compile h dir V (idealState us vs used false log) (.round A post next)) k padA padB =
        mass (words ((d + v) + w)) (fun key => mass (tapes (words ((d + v) + w)) m)
          (fun masks =>
            if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
              (if aliceOk A ρ
                  (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
                mass (words (d + v)) (fun u =>
                  gMain hash h dir V next ρs k (padOf key)
                    (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
                    (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                    (us ++ [u]) vs)
              else
                mass (words (d + v)) (fun u =>
                  gSolo hash h dir V next ρs k
                    (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
                    (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                    us (vs ++ [u])))
            else
              gMain hash h dir V post Tape.nil k padA padB used log
                  (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) us vs *
                (2^(d + v) * vol d v w m r))) := by
    intro us vs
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
        rw [idealState_push_shared]
      · rw [ite_eq_right ok, ite_eq_right ok]
        rfl
    · rw [ite_eq_right ans, ite_eq_right ans, leaf_ideal' hash _ k padA padB]
      rfl
  rw [pend_congr unfoldL,
    pend_mass a e (words ((d + v) + w)) (fun key us vs =>
      mass (tapes (words ((d + v) + w)) m) (fun masks =>
        if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
          (if aliceOk A ρ
              (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
            mass (words (d + v)) (fun u =>
              gMain hash h dir V next ρs k (padOf key)
                (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
                (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                (us ++ [u]) vs)
          else
            mass (words (d + v)) (fun u =>
              gSolo hash h dir V next ρs k
                (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
                (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
                us (vs ++ [u])))
        else
          gMain hash h dir V post Tape.nil k padA padB used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) us vs *
            (2^(d + v) * vol d v w m r)))]
  apply mass_congr
  intro key
  rw [pend_mass a e (tapes (words ((d + v) + w)) m) (fun masks us vs =>
    if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
      (if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true then
        mass (words (d + v)) (fun u =>
          gMain hash h dir V next ρs k (padOf key)
            (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
            (us ++ [u]) vs)
      else
        mass (words (d + v)) (fun u =>
          gSolo hash h dir V next ρs k
            (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))
            us (vs ++ [u])))
    else
      gMain hash h dir V post Tape.nil k padA padB used log
          (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) us vs *
        (2^(d + v) * vol d v w m r))]
  apply mass_congr
  intro masks
  exact pend_branch a e _ _ _ _ _ _

/-- A single round in the comparison world after summation over the unused pieces. -/
private theorem pend_round_solo (hash : K → BitVec ((d + v) + w) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : DState d v w c m → Bool) {r : Nat}
    (A : CAttack ((d + v) + w) c m w)
    (post : CView ((d + v) + w) c m w → IPlan d v w c m 0)
    (next : CView ((d + v) + w) c m w → IPlan d v w c m r)
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w)
    (a e used : Nat) (log : List (Event d v w c m)) :
    pend a e (fun us vs => expSoloIdealW hash (.cons ρ ρs)
      (compile h dir V (idealState us vs used false log) (.round A post next)) k padB) =
    if soloAccepts hash A k padB = true then
      roundSize ((d + v) + w) m *
        pend a (e+1) (gSolo hash h dir V next ρs k (padOf (soloKey A)) used log
          (soloView A true))
    else
      pend a e (gMain hash h dir V post Tape.nil k padB padB used log (soloView A false)) *
        vol d v w m (r+1) := by
  have unfoldL : ∀ us vs : List (BitVec (d + v)),
      expSoloIdealW hash (.cons ρ ρs)
          (compile h dir V (idealState us vs used false log) (.round A post next)) k padB =
        if soloAccepts hash A k padB = true then
          roundSize ((d + v) + w) m * mass (words (d + v)) (fun u =>
            gSolo hash h dir V next ρs k (padOf (soloKey A)) used log (soloView A true)
              us (vs ++ [u]))
        else
          gMain hash h dir V post Tape.nil k padB padB used log (soloView A false) us vs *
            vol d v w m (r+1) := by
    intro us vs
    rw [compile, expSoloIdealW]
    by_cases acc : soloAccepts hash A k padB = true
    · rw [ite_eq_left acc, ite_eq_left acc]
      rfl
    · rw [ite_eq_right acc, ite_eq_right acc, leaf_ideal' hash _ k padB padB]
      rfl
  rw [pend_congr unfoldL]
  by_cases acc : soloAccepts hash A k padB = true
  · rw [ite_eq_left acc, pend_congr (fun us vs => by rw [ite_eq_left acc]), pend_scale_left,
      pend_mass a e (words (d + v)) (fun u us vs =>
        gSolo hash h dir V next ρs k (padOf (soloKey A)) used log (soloView A true)
          us (vs ++ [u])),
      pend_extra_snoc a e (gSolo hash h dir V next ρs k (padOf (soloKey A)) used log
        (soloView A true))]
  · rw [ite_eq_right acc, pend_congr (fun us vs => by rw [ite_eq_right acc]), pend_scale]

end IdealRounds

section IdealSecrecyRounds

variable {K : Type} {d v w c m : Nat}

/-- Secrecy of data on an ideal key under any interleaving of rounds and slots. The pieces are
uniform, independent and equal for the two parties; the tag hash function is arbitrary and may
be known to the adversary. Then for any strategy and any check on everything the adversary
saw — the observations of rounds and slots — the number of variants in which the check fires
does not change if all messages are replaced by zeros. It holds for any randomness of the
confirmations, any hash key of the rounds and any masks of the parties, both for ordinary
rounds and for single ones. -/
theorem sec_inv (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (T : List (Event d v w c m) → Bool) :
    ∀ {r : Nat} (plan : IPlan d v w c m r),
      (∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
        SecInv h dir T (fun t => expIdealW hash ρs t k padA padB) plan) ∧
      (∀ (ρs : Tape (Coin c m) r) (k : K) (padB : BitVec w),
        SecInv h dir T (fun t => expSoloIdealW hash ρs t k padB) plan) := by
  intro r plan
  induction plan with
  | done =>
    constructor
    · intro ρs k padA padB a e used log
      rfl
    · intro ρs k padB a e used log
      rfl
  | slot x deliver next ih =>
    constructor
    · intro ρs k padA padB
      exact slot_sec h dir T _ x deliver next (fun p ok => (ih p ok).1 ρs k padA padB)
    · intro ρs k padB
      exact slot_sec h dir T _ x deliver next (fun p ok => (ih p ok).2 ρs k padB)
  | round A post next ihPost ihNext =>
    constructor
    · intro ρs k padA padB
      cases ρs with
      | cons ρ ρs =>
        intro a e used log
        show pend a e (fun us vs => expIdealW hash (.cons ρ ρs)
            (compile h dir (logV T) (idealState us vs used false log) (.round A post next))
            k padA padB) =
          pend a e (fun us vs => expIdealW hash (.cons ρ ρs)
            (compile h dir (logV T) (idealState us vs used false log)
              (.round A (fun cv => (post cv).blank) (fun cv => (next cv).blank))) k padA padB)
        rw [pend_round_main, pend_round_main]
        apply mass_congr
        intro key
        apply mass_congr
        intro masks
        have hm : pend (a+1) e (gMain hash h dir (logV T) next ρs k (padOf key)
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) =
            pend (a+1) e (gMain hash h dir (logV T) (fun cv => (next cv).blank) ρs k (padOf key)
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) :=
          (ihNext _).1 ρs k _ _ (a + 1) e used _
        have hs : pend a (e+1) (gSolo hash h dir (logV T) next ρs k
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) =
            pend a (e+1) (gSolo hash h dir (logV T) (fun cv => (next cv).blank) ρs k
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) :=
          (ihNext _).2 ρs k _ a (e + 1) used _
        have hp : pend a e (gMain hash h dir (logV T) post Tape.nil k padA padB used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) =
            pend a e (gMain hash h dir (logV T) (fun cv => (post cv).blank) Tape.nil k padA padB
              used log
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) :=
          (ihPost _).1 Tape.nil k padA padB a e used _
        rw [hm, hs, hp]
    · intro ρs k padB
      cases ρs with
      | cons ρ ρs =>
        intro a e used log
        show pend a e (fun us vs => expSoloIdealW hash (.cons ρ ρs)
            (compile h dir (logV T) (idealState us vs used false log) (.round A post next))
            k padB) =
          pend a e (fun us vs => expSoloIdealW hash (.cons ρ ρs)
            (compile h dir (logV T) (idealState us vs used false log)
              (.round A (fun cv => (post cv).blank) (fun cv => (next cv).blank))) k padB)
        rw [pend_round_solo, pend_round_solo]
        have hs : pend a (e+1) (gSolo hash h dir (logV T) next ρs k (padOf (soloKey A)) used
              log (soloView A true)) =
            pend a (e+1) (gSolo hash h dir (logV T) (fun cv => (next cv).blank) ρs k
              (padOf (soloKey A)) used log (soloView A true)) :=
          (ihNext _).2 ρs k _ a (e + 1) used _
        have hp : pend a e (gMain hash h dir (logV T) post Tape.nil k padB padB used log
              (soloView A false)) =
            pend a e (gMain hash h dir (logV T) (fun cv => (post cv).blank) Tape.nil k padB padB
              used log (soloView A false)) :=
          (ihPost _).1 Tape.nil k padB padB a e used _
        rw [hs, hp]

end IdealSecrecyRounds

/-! ## Data interleaved with rounds on a grown key -/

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

/-- The counter of forgeries on an ideal key in the game from the start: at most `r · bound`
for each variant of the randomness of the confirmations, the hash key of the rounds and the
mask. -/
private theorem ideal_forged_sum {bound : Nat} {keys : List K} {dkeys : List KD}
    (hash : K → BitVec ((d + v) + w) → BitVec w) {dhash : KD → BitVec d → BitVec v}
    (axu : WC.AXU dkeys dhash bound) (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool)
    {r : Nat} (plan : IPlan d v w c m r) :
    mass dkeys (fun kd =>
        expIdealSum keys hash (compile (dhash kd) dir badV DState.start plan)) ≤
      ((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r))) := by
  unfold expIdealSum
  rw [swap_out]
  have each : ∀ (ρ : Tape (Coin c m) r) (k : K) (pad : BitVec w),
      mass dkeys (fun kd => expIdealW hash ρ
        (compile (dhash kd) dir badV DState.start plan) k pad pad) ≤
      r * bound * vol d v w m r := by
    intro ρ k pad
    have h := (auth_inv hash axu big dir plan).1 ρ k pad pad 0 0 0 []
    rw [mass_congr _ (fun kd => pend_zero_zero _), Nat.zero_add, Nat.zero_add, Nat.pow_zero,
      Nat.one_mul] at h
    exact h
  calc mass (tapes (coins c m) r) (fun ρ => mass keys (fun k => mass (words w) (fun pad =>
          mass dkeys (fun kd => expIdealW hash ρ
            (compile (dhash kd) dir badV DState.start plan) k pad pad))))
      ≤ mass (tapes (coins c m) r) (fun _ => mass keys (fun _ => mass (words w) (fun _ =>
          r * bound * vol d v w m r))) :=
        mass_mono _ (fun ρ => mass_mono _ (fun k => mass_mono _ (fun pad => each ρ k pad)))
    _ = ((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r))) := by
        rw [mass_congr _ (fun _ => (mass_congr _ (fun _ => mass_const _ _)).trans
          (mass_const _ _)), mass_const, WC.tapes_length, WC.words_length]

/-- Authenticity of data when data slots are interleaved with rounds. Model: the session with
confirmation from `Confirmation.lean`, the adversary replaces Bob's answer arbitrarily and
reads not all channels in each round. A data slot consumes the oldest unused piece; the
sender in a slot is determined by the round number of the piece (`dir`), the data go in both
directions. The adversary assigns the messages, replaces packets, sees the receiver's answers
and from all this chooses the attack on the following rounds. The hash key of the data tag is
uniform on `dkeys`, the family is AXU with a parameter `bound` not smaller than the fraction
`1 / 2^v`. The fraction of variants in which a receiver at least once obtained a text
different from the sender's message, or Bob accepted a packet under an extra piece, is at
most `r · bound / dkeys.length + 4r · (1 / 2^(d+v+w) + 1 / 2^w)`. The total number of
variants is `dkeys.length · keys.length · 2^w · (coins.length · roundSize)^r`. This is a
bound for the game `compile`. The game coincides with the protocol in the variants without
false confirmation; the variants in which Alice continued after a round rejected by Bob are
counted as bad as a whole in `inter_total_bound`. -/
theorem inter_forgery_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) {r : Nat}
    (plan : IPlan d v w c m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd =>
          expSum keys hash (compile (dhash kd) dir badV DState.start plan)) ≤
      (keys.length * 2^((d + v) + w))^r *
          (((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r)))) +
        dkeys.length * (((coins c m).length)^r * slack keys share (d + v) w m r) := by
  have summed := sum_affine dkeys _ _ _ _ _ (fun kd =>
    exp_upper xu (compile (dhash kd) dir badV DState.start plan)
      (compile_incomplete (dhash kd) dir badV plan DState.start incomplete))
  exact Nat.le_trans summed (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (ideal_forged_sum hash axu big dir plan)) _)

/-- On an ideal key the check on the log does not distinguish two strategies that differ only
in the messages. -/
private theorem ideal_same (keys : List K) (hash : K → BitVec ((d + v) + w) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (T : List (Event d v w c m) → Bool) {r : Nat}
    (plan0 plan1 : IPlan d v w c m r) (same : plan0.blank = plan1.blank) :
    expIdealSum keys hash (compile h dir (logV T) DState.start plan0) =
      expIdealSum keys hash (compile h dir (logV T) DState.start plan1) := by
  unfold expIdealSum
  apply mass_congr
  intro ρ
  apply mass_congr
  intro k
  apply mass_congr
  intro pad
  have h0 := (sec_inv hash h dir T plan0).1 ρ k pad pad 0 0 0 []
  have h1 := (sec_inv hash h dir T plan1).1 ρ k pad pad 0 0 0 []
  rw [pend_zero_zero, pend_zero_zero] at h0 h1
  rw [same] at h0
  exact h0.trans h1.symm

/-- Secrecy of data when data slots are interleaved with rounds. The model is the same as in
`inter_forgery_bound`; nothing is required of the hash of the data tag. Two strategies differ
only in the messages. The check is given everything the adversary saw: the observations of
rounds and slots in the order of appearance. It fires on the first strategy not more often
than on the second, up to a tolerance of `8r · (1 / 2^(d+v+w) + 1 / 2^w)` in fractions. This
is a bound for the game `compile`; the variants with false confirmation, in which the game
does not describe the protocol, are accounted for in `inter_total_secrecy`. -/
theorem inter_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) (dir : Nat → Bool) {r : Nat}
    (plan0 plan1 : IPlan d v w c m r) (inc0 : plan0.Incomplete) (inc1 : plan1.Incomplete)
    (same : plan0.blank = plan1.blank) (T : List (Event d v w c m) → Bool) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd =>
          expSum keys hash (compile (dhash kd) dir (logV T) DState.start plan0)) ≤
      (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          mass dkeys (fun kd =>
            expSum keys hash (compile (dhash kd) dir (logV T) DState.start plan1)) +
        dkeys.length * (2 * (((coins c m).length)^r * slack keys share (d + v) w m r)) := by
  apply sum_affine
  intro kd
  have up := exp_upper xu (compile (dhash kd) dir (logV T) DState.start plan0)
    (compile_incomplete (dhash kd) dir (logV T) plan0 DState.start inc0)
  have low := exp_lower xu (compile (dhash kd) dir (logV T) DState.start plan1)
    (compile_incomplete (dhash kd) dir (logV T) plan1 DState.start inc1)
  rw [ideal_same keys hash (dhash kd) dir T plan0 plan1 same] at up
  omega

/-! ### Total bounds -/

/-- A check on the log that does not fire if the log contains a false confirmation. -/
def quietT (T : List (Event d v w c m) → Bool) (log : List (Event d v w c m)) : Bool :=
  !ackInLog log && T log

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

/-- False confirmation in the game for any hash key of the data tag: at most `1 / 2^c`. -/
private theorem ack_sum {keys : List K} (dkeys : List KD)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (dhash : KD → BitVec d → BitVec v)
    (dir : Nat → Bool) (V : DState d v w c m → Bool) {r : Nat}
    (plan : IPlan d v w c m r) (incomplete : plan.Incomplete) :
    2^c * mass dkeys (fun kd =>
        expAckSum keys hash (compile (dhash kd) dir V DState.start plan)) ≤
      dkeys.length *
        (keys.length * (2^w * ((coins c m).length * roundSize ((d + v) + w) m)^r)) :=
  sum_le_const dkeys _ _ _ (fun kd =>
    exp_false_ack_sum keys hash (compile (dhash kd) dir V DState.start plan)
      (compile_incomplete (dhash kd) dir V plan DState.start incomplete))

/-- Total bound on authenticity given a ready shared secret, when data slots are interleaved
with rounds and go in both directions. The model is the same as in `inter_forgery_bound`. A
bad outcome: Alice at least once continued after a round rejected by Bob, or a receiver
obtained a text different from the sender's message, or Bob accepted a packet under an extra
piece. The fraction of variants with a bad outcome is at most
`r · bound / dkeys.length + 4r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c`. -/
theorem inter_total_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) {r : Nat}
    (plan : IPlan d v w c m r) (incomplete : plan.Incomplete) :
    2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd =>
          expSum keys hash (compile (dhash kd) dir badV DState.start plan).withAck)) ≤
      2^c * ((keys.length * 2^((d + v) + w))^r *
            (((coins c m).length)^r * (keys.length * (2^w * (r * bound * vol d v w m r)))) +
          dkeys.length * (((coins c m).length)^r * slack keys share (d + v) w m r)) +
        (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          (dkeys.length * (keys.length * (2^w * ((coins c m).length *
            roundSize ((d + v) + w) m)^r))) :=
  total_arith' (2^c) _ _ _ _ _ _ _
    (mass_le_add' dkeys _ _ _ (fun kd =>
      expSum_withAck_le keys hash (compile (dhash kd) dir badV DState.start plan)))
    (inter_forgery_bound xu axu big dir plan incomplete)
    (ack_sum dkeys hash dhash dir badV plan incomplete)

/-- Total bound on secrecy given a ready shared secret. The model is the same as in
`inter_secrecy`. The model asserts nothing about what the adversary sees after a false
confirmation, so such variants are counted in the worst way. On the left, on the first
strategy, the verdict "yes" is a false confirmation or a check that fired. On the right, on
the second strategy, there was no false confirmation and the check fired. Then the left
count is at most the right one up to a tolerance of
`8r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c` in fractions. -/
theorem inter_total_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) (dir : Nat → Bool) {r : Nat}
    (plan0 plan1 : IPlan d v w c m r) (inc0 : plan0.Incomplete) (inc1 : plan1.Incomplete)
    (same : plan0.blank = plan1.blank) (T : List (Event d v w c m) → Bool) :
    2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd => expSum keys hash
          (compile (dhash kd) dir (logV (quietT T)) DState.start plan0).withAck)) ≤
      2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          mass dkeys (fun kd => expSum keys hash
            (compile (dhash kd) dir (logV (quietT T)) DState.start plan1))) +
        (2^c * (dkeys.length *
            (2 * (((coins c m).length)^r * slack keys share (d + v) w m r))) +
          (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
            (dkeys.length * (keys.length * (2^w * ((coins c m).length *
              roundSize ((d + v) + w) m)^r)))) :=
  secrecy_arith' (2^c) _ _ _ _ _ _ _ _
    (mass_le_add' dkeys _ _ _ (fun kd =>
      expSum_withAck_le keys hash (compile (dhash kd) dir (logV (quietT T)) DState.start plan0)))
    (inter_secrecy dkeys dhash xu dir plan0 plan1 inc0 inc1 same (quietT T))
    (ack_sum dkeys hash dhash dir (logV (quietT T)) plan0 inc0)

end Real

/-! ## The whole construction: the broker only at the start -/

section BootInter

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

/-- Total bound on authenticity for the whole construction, when data slots are interleaved
with rounds and go in both directions, and the broker takes part only at the start. The
initial session: the model of `PD.session_secrecy` and `PD.session_forgery_bound`. After
that, the game from `inter_total_bound`; the adversary's strategy in it depends on the whole
history of the initial session. A bad outcome: in the initial session Bob accepted a foreign
output, whatever follows, or the secrets of the parties coincided and at least one of three
things happened: Alice continued after a round rejected by Bob; a receiver obtained a text
different from the sender's message; Bob accepted a packet under an extra piece. The fraction
of variants with a bad outcome is at most
`r · bound / dkeys.length + 4r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c +
r₀ · share₀ / keys₀.length`. The total number of variants is
`roundCount^r₀ · coins.length^r · roundSize^r`. -/
theorem boot_inter_total_bound (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share bound : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (dir : Nat → Bool) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → IPlan d v w c m r)
    (incomplete : ∀ hist, (plan hist).Incomplete) :
    keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            expW hash ρ (compile (dhash kd) dir badV DState.start (plan hist)).withAck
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
      expW hash ρ (compile (dhash kd) dir badV DState.start (plan hist)).withAck k pad pad))
    (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r)) _
    (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r)
    (fun hist => by
      rw [seedSum_exp dkeys keys hash
        (fun kd => (compile (dhash kd) dir badV DState.start (plan hist)).withAck),
        Nat.mul_assoc]
      exact inter_total_bound xu axu big dir (plan hist) (incomplete hist))

/-- Total bound on secrecy for the whole construction, when data slots are interleaved with
rounds and go in both directions. The model is the same as in `boot_inter_total_bound`;
nothing is required of the hash of the data tag. Two strategies differ only in the messages.
The check is given the history of the initial session and everything the adversary saw
afterwards. The uncovered variants — a forgery in the initial session and a false
confirmation — are counted in the worst way: on the left, on the first strategy, the check is
counted as fired in all such variants, on the right, on the second, in none. Then the left
count is at most the right one up to a tolerance of
`8r · (1 / 2^(d+v+w) + 1 / 2^w) + 1 / 2^c + 2 · r₀ · share₀ / keys₀.length` in fractions. The
variants in which the initial session is rejected do not enter either part: the parties
stopped, there are no data, and the adversary's observations do not depend on the messages. -/
theorem boot_inter_total_secrecy (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) (dir : Nat → Bool) {r : Nat}
    (plan0 plan1 : List (PD.View KH g₀ w₀ m₀) → IPlan d v w c m r)
    (inc0 : ∀ hist, (plan0 hist).Incomplete) (inc1 : ∀ hist, (plan1 hist).Incomplete)
    (same : ∀ hist, (plan0 hist).blank = (plan1 hist).blank)
    (T : List (PD.View KH g₀ w₀ m₀) → List (Event d v w c m) → Bool) :
    keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            expW hash ρ
              (compile (dhash kd) dir (logV (quietT (T hist))) DState.start
                (plan0 hist)).withAck k pad pad)) plan₀ +
          ((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            PD.forgeW keys₀ hash₀ plan₀))) ≤
      keys₀.length * (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) *
          ((2^g₀)^r₀ * Boot.bootW keys₀ hash₀ dec
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              expW hash ρ
                (compile (dhash kd) dir (logV (quietT (T hist))) DState.start (plan1 hist))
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
        (compile (dhash kd) dir (logV (quietT (T hist))) DState.start (plan0 hist)).withAck
        k pad pad))
    (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
      expW hash ρ
        (compile (dhash kd) dir (logV (quietT (T hist))) DState.start (plan1 hist)) k pad pad))
    (2^c * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r)) _
    (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r)
    (fun hist kd k pad => by
      have h := mass_mono (tapes (coins c m) r) (fun ρ =>
        expW_le hash
          (compile (dhash kd) dir (logV (quietT (T hist))) DState.start (plan1 hist)) ρ k pad pad)
      rw [mass_const, WC.tapes_length] at h
      exact h)
    (fun hist => by
      rw [seedSum_exp dkeys keys hash (fun kd =>
          (compile (dhash kd) dir (logV (quietT (T hist))) DState.start (plan0 hist)).withAck),
        seedSum_exp dkeys keys hash (fun kd =>
          compile (dhash kd) dir (logV (quietT (T hist))) DState.start (plan1 hist)),
        Nat.mul_assoc (2^c) ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) _,
        Nat.mul_assoc (2^c) ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) _]
      exact inter_total_secrecy dkeys dhash xu dir (plan0 hist) (plan1 hist) (inc0 hist)
        (inc1 hist) (same hist) (T hist))

end BootInter

/-! ## Matrix hash -/

/-- The whole construction with matrix hashes, when data slots are interleaved with rounds and
go in both directions. The broker takes part only in the initial session (`r₀` rounds,
output of `g₀ + 1` bits, check string of `w₀` bits); its outputs are cut by the parse
`Boot.matrixSeed` into the hash key of the data tag, the hash key of the rounds and the first
mask of the tag. Then comes the growth session with a confirmation string of `c` bits, and
the data slots stand anywhere between its rounds and after it: the message is `d + 1` bits,
the data tag `v` bits, the round tag `w + 1` bits. A slot consumes the oldest unused piece;
the sender is determined by the round number of the piece (`dir`). The adversary replaces
Bob's answer arbitrarily, chooses the attack on a round from everything seen in the data
slots, and in each round of both sessions reads not all channels.
Here `ε = 1 / 2^((d+1)+v+(w+1)) + 1 / 2^(w+1)`. Two statements.
First, authenticity. A bad outcome: in the initial session Bob accepted a foreign output, or
the secrets coincided and at least one of three things happened: Alice continued after a
round rejected by Bob; a receiver obtained a text different from the sender's message; Bob
accepted a packet under an extra piece. The fraction of variants with a bad outcome is at
most `r / 2^v + 4r · ε + 1 / 2^c + r₀ / 2^w₀`.
Second, secrecy. The uncovered variants — a forgery in the initial session and a false
confirmation — are counted in the worst way. Two strategies that differ only in the messages
are distinguishable by no more than `8r · ε + 1 / 2^c + 2r₀ / 2^w₀`. -/
theorem matrix_interleave {g₀ w₀ m₀ r₀ d v w c m r : Nat}
    (size : (g₀+1) * r₀ = (v * (d+1) + (w+1) * (((d+1) + v) + (w+1))) + (w+1))
    (plan₀ : PD.Plan (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀ r₀)
    (incomplete₀ : plan₀.Incomplete) (dir : Nat → Bool)
    (plan plan' : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      IPlan (d+1) v (w+1) c m r)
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
                (compile (bitHash kd) dir badV DState.start (plan hist)).withAck k pad pad))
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
                (compile (bitHash kd) dir (logV (quietT (T hist))) DState.start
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
                  (compile (bitHash kd) dir (logV (quietT (T hist))) DState.start (plan' hist))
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
  ⟨boot_inter_total_bound (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (Boot.matrixSeed_fair size)
      (matrix_exact_xu (w+1) (((d+1) + v) + w)) axu (Nat.le_of_eq (matrix_exact_xu v d).1)
      dir plan incomplete,
    boot_inter_total_secrecy (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (Boot.matrixSeed_fair size) bitHash
      (matrix_exact_xu (w+1) (((d+1) + v) + w)) dir plan plan' incomplete incomplete' same T⟩

/-! ## The construction without interference -/

section Honest

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {d v w c m : Nat}

/-- Data slots without interference: messages from a list, packets delivered as they are. -/
def relaySlots : List (BitVec d) → IPlan d v w c m 0
  | [] => .done
  | x :: xs => .slot x (fun p => p) (fun _ _ => relaySlots xs)

/-- A strategy without interference. In every round the adversary only reads the channels
`taps` and passes Bob's answer as it is. After each round comes a data slot with the next
message from the list, while messages remain; packets are delivered as they are. The
remaining messages go after the session. -/
def honestI (taps : Tape Bool (m+1)) : (r : Nat) → List (BitVec d) → IPlan d v w c m r
  | 0, xs => relaySlots xs
  | r+1, [] => .round (honestAttack taps) (fun _ => .done) (fun _ => honestI taps r [])
  | r+1, x :: xs => .round (honestAttack taps) (fun _ => .done)
      (fun _ => .slot x (fun p => p) (fun _ _ => honestI taps r xs))

/-- A state without consequences of interference: no forgeries, Bob has no extra pieces, the
shared pieces of the parties are equal. -/
def Clean (s : DState d v w c m) : Prop :=
  s.bad = false ∧ s.qe = [] ∧ ∀ pr ∈ s.qs, pr.1 = pr.2

theorem clean_start : Clean (DState.start : DState d v w c m) :=
  ⟨rfl, rfl, fun _ hp => by cases hp⟩

theorem clean_push (s : DState d v w c m) (cv : CView ((d + v) + w) c m w)
    (o : BitVec (d + v)) (cl : Clean s) : Clean ((s.see cv).push (some o) o) := by
  obtain ⟨hb, he, hq⟩ := cl
  refine ⟨hb, he, ?_⟩
  intro pr hp
  have hp' : pr ∈ s.qs ++ [(o, o)] := hp
  cases List.mem_append.mp hp' with
  | inl h1 => exact hq pr h1
  | inr h2 =>
    rw [List.mem_singleton.mp h2]

theorem clean_slot (h : BitVec d → BitVec v) (dir : Nat → Bool) (x : BitVec d)
    (s : DState d v w c m) (cl : Clean s) : Clean (takeSlot h dir x (fun p => p) s).2 := by
  obtain ⟨qs, qe, used, bad, log⟩ := s
  obtain ⟨hb, he, hq⟩ := cl
  have hb' : bad = false := hb
  have he' : qe = [] := he
  subst hb'
  subst he'
  cases qs with
  | nil => exact ⟨rfl, rfl, hq⟩
  | cons pr qs =>
    obtain ⟨a, b⟩ := pr
    have ab : a = b := hq (a, b) List.mem_cons_self
    subst ab
    have keep : (false || (verify h a (sealPacket h a x) &&
        decide ((sealPacket h a x).1 ^^^ outOf a ≠ x))) = false := by
      have t : (sealPacket h a x).1 ^^^ outOf a = x := xor_cancel_right x (outOf a)
      rw [t]
      simp
    show Clean (slotStep h dir x (fun p => p) ((a, a) :: qs) [] used false log).2
    rw [slotStep]
    split
    · exact ⟨keep, rfl, fun pr hp => hq pr (List.mem_cons_of_mem _ hp)⟩
    · exact ⟨keep, rfl, fun pr hp => hq pr (List.mem_cons_of_mem _ hp)⟩

private theorem relaySlots_leaf (h : BitVec d → BitVec v) (dir : Nat → Bool) :
    ∀ (xs : List (BitVec d)) (s : DState d v w c m), Clean s →
      compile h dir badV s (relaySlots xs) = .leaf false
  | [], s, cl => by
    show CExp.leaf (badV s) = _
    rw [show badV s = false from cl.1]
  | x :: xs, s, cl => by
    show compile h dir badV (takeSlot h dir x (fun p => p) s).2 (relaySlots xs) = _
    exact relaySlots_leaf h dir xs _ (clean_slot h dir x s cl)

/-- Without interference there are no bad outcomes at all. The adversary only reads the
channels and passes Bob's answers as they are, data packets are delivered as they are, and the
data slots stand between rounds. Then for any randomness of the confirmations, any hash keys,
mask and Alice's private randomness, there is no variant in which Alice continued after Bob's
rejection, a receiver obtained a text different from the message, or Bob accepted a packet
under an extra piece. The direction of the slots is arbitrary. -/
theorem honest_run (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (taps : Tape Bool (m+1)) :
    ∀ (r : Nat) (xs : List (BitVec d)) (s : DState d v w c m), Clean s →
      ∀ (ρs : Tape (Coin c m) r) (k : K) (pad : BitVec w),
        expW hash ρs (compile h dir badV s (honestI taps r xs)).withAck k pad pad = 0 := by
  intro r
  induction r with
  | zero =>
    intro xs s cl ρs k pad
    cases ρs
    rw [show honestI (d := d) (v := v) (w := w) (c := c) taps 0 xs = relaySlots xs from by
      cases xs <;> rfl, relaySlots_leaf h dir xs s cl]
    rfl
  | succ r ih =>
    intro xs s cl ρs k pad
    cases ρs with
    | cons ρ ρs =>
      cases xs with
      | nil =>
        rw [honestI, compile, CExp.withAck, expW]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words ((d + v) + w)) m)
          (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
        · obtain ⟨ans, bk, ok⟩ := honest_round hash taps ρ k pad key masks
          rw [ite_eq_left ans, ite_eq_left ok, bk]
          exact ih [] _ (clean_push s _ _ cl) ρs k (padOf key)
        · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]
      | cons x xs =>
        rw [honestI, compile, CExp.withAck, expW]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words ((d + v) + w)) m)
          (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
        · obtain ⟨ans, bk, ok⟩ := honest_round hash taps ρ k pad key masks
          rw [ite_eq_left ans, ite_eq_left ok, bk, compile]
          exact ih xs _ (clean_slot h dir x _ (clean_push s _ _ cl)) ρs k (padOf key)
        · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- The same for uniform randomness of the confirmations, hash key of the rounds and mask. -/
theorem honest_inter_zero (keys : List K) (hash : K → BitVec ((d + v) + w) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1)) (r : Nat)
    (xs : List (BitVec d)) :
    expSum keys hash
      (compile h dir badV (DState.start (c := c)) (honestI taps r xs)).withAck = 0 := by
  unfold expSum
  rw [mass_congr _ (fun ρ => mass_congr _ (fun k => mass_congr _ (fun pad =>
    honest_run hash h dir taps r xs DState.start clean_start ρ k pad)))]
  simp [mass_const]

/-- The whole construction without interference, from the initial session to data interleaved
with rounds. For any strategy of the adversary in the initial session there is no variant in
which the secrets of the parties coincided and a bad outcome followed. Together with
`Boot.boot_honest_seed`: without interference, also in the initial session, the fraction of
bad outcomes is zero. -/
theorem boot_honest_inter_zero (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (dhash : KD → BitVec d → BitVec v)
    (dir : Nat → Bool) (taps : Tape Bool (m+1)) (r : Nat) (xs : List (BitVec d)) :
    Boot.bootW keys₀ hash₀ dec
      (fun _ kd k pad => mass (tapes (coins c m) r) (fun ρ =>
        expW hash ρ
          (compile (dhash kd) dir badV DState.start (honestI taps r xs)).withAck k pad pad))
      plan₀ = 0 :=
  Boot.bootW_zero keys₀ hash₀ dec _ plan₀ (fun _ kd k pad => by
    rw [mass_congr _ (fun ρ => honest_run hash (dhash kd) dir taps r xs DState.start
      clean_start ρ k pad), mass_const, Nat.mul_zero])

/-! ### Delivery -/

/-- The number of data slots in the log in which the receiver accepted the packet. -/
def acceptedSlots : List (Event d v w c m) → Nat
  | [] => 0
  | .inl _ :: log => acceptedSlots log
  | .inr seen :: log => (if seen.2 then 1 else 0) + acceptedSlots log

/-- The verdict "the receivers did not accept exactly `n` packets". -/
def lostV (n : Nat) (s : DState d v w c m) : Bool := decide (acceptedSlots s.log ≠ n)

/-- A round accepted by both parties adds one shared piece and does not change the count of
accepted packets. -/
theorem push_count (s : DState d v w c m) (cv : CView ((d + v) + w) c m w)
    (o : BitVec (d + v)) :
    ((s.see cv).push (some o) o).qs.length = s.qs.length + 1 ∧
    acceptedSlots ((s.see cv).push (some o) o).log = acceptedSlots s.log := by
  constructor
  · show (s.qs ++ [(o, o)]).length = _
    rw [List.length_append]
    rfl
  · rfl

/-- A slot without interference in a state without consequences of interference. If a piece
exists, it is consumed and the receiver accepts the packet; if there are no pieces, nothing
changes. The direction of the slot is arbitrary. -/
theorem honest_slot_count (h : BitVec d → BitVec v) (dir : Nat → Bool) (x : BitVec d)
    (s : DState d v w c m) (cl : Clean s) :
    (takeSlot h dir x (fun p => p) s).2.qs.length = s.qs.length - 1 ∧
    acceptedSlots (takeSlot h dir x (fun p => p) s).2.log +
        (takeSlot h dir x (fun p => p) s).2.qs.length =
      acceptedSlots s.log + s.qs.length := by
  obtain ⟨qs, qe, used, bad, log⟩ := s
  obtain ⟨_, he, hq⟩ := cl
  have he' : qe = [] := he
  subst he'
  cases qs with
  | nil => exact ⟨rfl, rfl⟩
  | cons pr qs =>
    obtain ⟨a, b⟩ := pr
    have ab : a = b := hq (a, b) List.mem_cons_self
    subst ab
    show (slotStep h dir x (fun p => p) ((a, a) :: qs) [] used bad log).2.qs.length =
        ((a, a) :: qs).length - 1 ∧
      acceptedSlots (slotStep h dir x (fun p => p) ((a, a) :: qs) [] used bad log).2.log +
          (slotStep h dir x (fun p => p) ((a, a) :: qs) [] used bad log).2.qs.length =
        acceptedSlots log + ((a, a) :: qs).length
    rw [slotStep]
    split
    · refine ⟨rfl, ?_⟩
      show ((if verify h a (sealPacket h a x) = true then 1 else 0) + acceptedSlots log) +
          qs.length = acceptedSlots log + (qs.length + 1)
      rw [ite_eq_left (KeyUse.verify_seal h a x)]
      omega
    · refine ⟨rfl, ?_⟩
      show ((if verify h a (sealPacket h a x) = true then 1 else 0) + acceptedSlots log) +
          qs.length = acceptedSlots log + (qs.length + 1)
      rw [ite_eq_left (KeyUse.verify_seal h a x)]
      omega

private theorem idle_count (s : DState d v w c m) (cv : CView ((d + v) + w) c m w)
    (o : BitVec (d + v)) (n r : Nat)
    (hn : n = acceptedSlots s.log + min (s.qs.length + (r + 1)) ([] : List (BitVec d)).length) :
    n = acceptedSlots ((s.see cv).push (some o) o).log +
      min (((s.see cv).push (some o) o).qs.length + r) ([] : List (BitVec d)).length := by
  rw [(push_count s cv o).1, (push_count s cv o).2, hn]
  omega

private theorem step_count (h : BitVec d → BitVec v) (dir : Nat → Bool) (x : BitVec d)
    (s : DState d v w c m) (cl : Clean s) (cv : CView ((d + v) + w) c m w)
    (o : BitVec (d + v)) (n r : Nat) (xs : List (BitVec d))
    (hn : n = acceptedSlots s.log + min (s.qs.length + (r + 1)) (x :: xs).length) :
    n = acceptedSlots (takeSlot h dir x (fun p => p) ((s.see cv).push (some o) o)).2.log +
      min ((takeSlot h dir x (fun p => p) ((s.see cv).push (some o) o)).2.qs.length + r)
        xs.length := by
  obtain ⟨p1, p2⟩ := push_count s cv o
  obtain ⟨t1, t2⟩ := honest_slot_count h dir x _ (clean_push s cv o cl)
  rw [hn, List.length_cons]
  omega

private theorem relaySlots_delivery (h : BitVec d → BitVec v) (dir : Nat → Bool) :
    ∀ (xs : List (BitVec d)) (s : DState d v w c m), Clean s → ∀ (n : Nat),
      n = acceptedSlots s.log + min s.qs.length xs.length →
      compile h dir (lostV n) s (relaySlots xs) = .leaf false
  | [], s, _, n, hn => by
    show CExp.leaf (lostV n s) = _
    have e : lostV n s = false := by
      unfold lostV
      apply decide_eq_false
      intro ne
      apply ne
      rw [hn]
      show acceptedSlots s.log = acceptedSlots s.log + min s.qs.length 0
      omega
    rw [e]
  | x :: xs, s, cl, n, hn => by
    show compile h dir (lostV n) (takeSlot h dir x (fun p => p) s).2 (relaySlots xs) = _
    obtain ⟨t1, t2⟩ := honest_slot_count h dir x s cl
    apply relaySlots_delivery h dir xs _ (clean_slot h dir x s cl) n
    rw [hn, List.length_cons]
    omega

/-- Delivery without interference. The adversary only reads the channels and passes Bob's
answers as they are, data packets are delivered as they are, after each round comes a data
slot while messages remain. Then for any randomness of the confirmations, any hash keys, mask
and Alice's private randomness, the receivers accept exactly as many packets as the key
suffices for: to those already accepted is added the smaller of two numbers — the pieces in
reserve together with the remaining rounds, and the messages. The direction of the slots is
arbitrary: both Bob and Alice accept. That the accepted packets carry the senders' texts is
stated by `honest_run`. -/
theorem honest_delivery (hash : K → BitVec ((d + v) + w) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (taps : Tape Bool (m+1)) :
    ∀ (r : Nat) (xs : List (BitVec d)) (s : DState d v w c m), Clean s → ∀ (n : Nat),
      n = acceptedSlots s.log + min (s.qs.length + r) xs.length →
      ∀ (ρs : Tape (Coin c m) r) (k : K) (pad : BitVec w),
        expW hash ρs (compile h dir (lostV n) s (honestI taps r xs)) k pad pad = 0 := by
  intro r
  induction r with
  | zero =>
    intro xs s cl n hn ρs k pad
    cases ρs
    rw [show honestI (d := d) (v := v) (w := w) (c := c) taps 0 xs = relaySlots xs from by
      cases xs <;> rfl, relaySlots_delivery h dir xs s cl n hn]
    rfl
  | succ r ih =>
    intro xs s cl n hn ρs k pad
    cases ρs with
    | cons ρ ρs =>
      cases xs with
      | nil =>
        rw [honestI, compile, expW]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words ((d + v) + w)) m)
          (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
        · obtain ⟨ans, bk, ok⟩ := honest_round hash taps ρ k pad key masks
          rw [ite_eq_left ans, ite_eq_left ok, bk]
          exact ih [] _ (clean_push s _ _ cl) n (idle_count s _ _ n r hn) ρs k (padOf key)
        · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]
      | cons x xs =>
        rw [honestI, compile, expW]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words ((d + v) + w)) m)
          (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
        · obtain ⟨ans, bk, ok⟩ := honest_round hash taps ρ k pad key masks
          rw [ite_eq_left ans, ite_eq_left ok, bk, compile]
          exact ih xs _ (clean_slot h dir x _ (clean_push s _ _ cl)) n
            (step_count h dir x s cl _ _ n r xs hn) ρs k (padOf key)
        · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

private theorem start_count (r : Nat) (xs : List (BitVec d)) :
    min r xs.length =
      acceptedSlots (DState.start (d := d) (v := v) (w := w) (c := c) (m := m)).log +
        min ((DState.start (d := d) (v := v) (w := w) (c := c) (m := m)).qs.length + r)
          xs.length := by
  show min r xs.length = 0 + min (0 + r) xs.length
  rw [Nat.zero_add, Nat.zero_add]

/-- The same from the start of the game, for uniform randomness of the confirmations, hash key
of the rounds and mask. There is no variant in which the receivers accepted other than
`min r xs.length` packets: a message arrives after each round while messages remain. For
messages beyond the number of rounds there is no key, and the strategy does not send them. -/
theorem honest_inter_delivery (keys : List K) (hash : K → BitVec ((d + v) + w) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1)) (r : Nat)
    (xs : List (BitVec d)) :
    expSum keys hash
      (compile h dir (lostV (min r xs.length)) (DState.start (c := c)) (honestI taps r xs)) =
        0 := by
  unfold expSum
  rw [mass_congr _ (fun ρ => mass_congr _ (fun k => mass_congr _ (fun pad =>
    honest_delivery hash h dir taps r xs DState.start clean_start _ (start_count r xs)
      ρ k pad)))]
  simp [mass_const]

/-- Delivery for the whole construction without interference in the growth session and in the
data. For any strategy of the adversary in the initial session there is no variant in which
the secrets of the parties coincided and the receivers accepted other than `min r xs.length`
packets. -/
theorem boot_honest_inter_delivery (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (dhash : KD → BitVec d → BitVec v)
    (dir : Nat → Bool) (taps : Tape Bool (m+1)) (r : Nat) (xs : List (BitVec d)) :
    Boot.bootW keys₀ hash₀ dec
      (fun _ kd k pad => mass (tapes (coins c m) r) (fun ρ =>
        expW hash ρ
          (compile (dhash kd) dir (lostV (min r xs.length)) DState.start (honestI taps r xs))
          k pad pad))
      plan₀ = 0 :=
  Boot.bootW_zero keys₀ hash₀ dec _ plan₀ (fun _ kd k pad => by
    rw [mass_congr _ (fun ρ => honest_delivery hash (dhash kd) dir taps r xs DState.start
      clean_start _ (start_count r xs) ρ k pad), mass_const, Nat.mul_zero])

end Honest

/-! ## Limits of the assumptions and examples -/

/-- Why the sender in a slot is determined by the round number of the piece and not by the
parties themselves. If the same piece sealed a message from each party, the XOR of the
ciphertexts would equal the XOR of the messages: the one-time pad is used twice. -/
theorem one_chunk_both_ways_leaks {d v : Nat} (h : BitVec d → BitVec v)
    (chunk : BitVec (d + v)) (x y : BitVec d) :
    (sealPacket h chunk x).1 ^^^ (sealPacket h chunk y).1 = x ^^^ y :=
  (KeyUse.reused_chunk_leaks h chunk x y).1

/-- An attack for the example: everything is delivered honestly, but Bob's answer does not
reach Alice. The message is 1 bit, the data tag 1 bit, the round tag 1 bit, there is no
confirmation string, one channel is closed. -/
def demoCutI : CAttack ((1 + 1) + 1) 0 0 1 :=
  ⟨.cons false .nil, fun _ _ t => (untouched ((1 + 1) + 1) 1, untouched 0 1, t),
    fun _ _ _ _ => none⟩

/-- A strategy for the example: Alice is stopped in the only round, then comes a data slot in
which the packet `(0, 0)` arrives at the receiver. -/
def demoInject : IPlan 1 1 1 0 0 1 :=
  .round demoCutI (fun _ => .done) (fun _ => .slot 0 (fun _ => (0, 0)) (fun _ _ => .done))

theorem demoInject_incomplete : demoInject.Incomplete :=
  ⟨Nat.le_refl 0, fun _ => trivial, fun _ _ _ => trivial⟩

/-- The definitions are not empty, and the direction of the slot matters. Under `demoInject`
Bob has an extra piece. If this is Alice's slot, Bob accepts the slipped-in packet in 128
variants out of 256: exactly the fraction `1 / 2^v`. If this is Bob's slot, he sends the
packet himself and there is nothing to forge: there are no such variants. -/
theorem demoInject_counts :
    mass (WC.matrixKeys 1 1) (fun kd =>
      expSum (WC.matrixKeys 1 ((1 + 1) + 1)) bitHash
        (compile (bitHash kd) (fun _ => true) badV DState.start demoInject)) = 128 ∧
    mass (WC.matrixKeys 1 1) (fun kd =>
      expSum (WC.matrixKeys 1 ((1 + 1) + 1)) bitHash
        (compile (bitHash kd) (fun _ => false) badV DState.start demoInject)) = 0 ∧
    (WC.matrixKeys 1 1).length * ((WC.matrixKeys 1 ((1 + 1) + 1)).length * (2^1 *
      ((coins 0 0).length * roundSize ((1 + 1) + 1) 0))) = 256 := by
  decide

/-- The definitions of delivery are not empty, and the data arrive in both directions. A game
without interference: two rounds, three messages, the slot of the first round is Alice's, the
slot of the second is Bob's. The verdict "not two packets accepted" is passed in no variant.
The verdict "not three packets accepted" is passed in all 1024 variants: there is no key for
the third message. -/
theorem demoDelivery_counts :
    expSum (WC.matrixKeys 1 ((1 + 1) + 1)) bitHash
      (compile (bitHash (.cons 1 .nil)) (fun n => n == 1) (lostV 2) (DState.start (c := 0))
        (honestI (m := 0) (.cons false .nil) 2 [1, 0, 1])) = 0 ∧
    expSum (WC.matrixKeys 1 ((1 + 1) + 1)) bitHash
      (compile (bitHash (.cons 1 .nil)) (fun n => n == 1) (lostV 3) (DState.start (c := 0))
        (honestI (m := 0) (.cons false .nil) 2 [1, 0, 1])) = 1024 ∧
    (WC.matrixKeys 1 ((1 + 1) + 1)).length * (2^1 *
      ((coins 0 0).length * roundSize ((1 + 1) + 1) 0)^2) = 1024 := by
  decide

end Confirm
