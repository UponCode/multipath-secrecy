import PublicDiscussion
import KeyUse
import Bootstrap

set_option autoImplicit false

/-!
# Bob's answer under the adversary's control: the confirmation string

In `KeyGrowth.lean` Bob's answer "accepted" or "rejected" reaches Alice unchanged: this is a
restriction of the model. Here it is lifted. In each round Alice sends, together with the key, a
random confirmation string of `c` bits, split over the same channels; the tag does not cover it.
Having accepted a round, Bob openly returns the string he has assembled. Alice continues only if
she has received her own string. The adversary replaces Bob's message with anything or does not
deliver it.

* `guess_bound`, `false_ack_bound`, `false_ack_sum_bound`: Alice continues after a round rejected
  by Bob at most with probability `1 / 2^c` over the whole session.
* `pairWC_eq_old`, `idealWC_eq_old`: a reduction: for any given randomness of the confirmations
  the session with confirmation equals a session of the earlier model with another strategy and
  another check.
* `confirm_agreed_key_upper`, `confirm_agreed_key_lower`: the keys of the parties are
  indistinguishable from an ideal shared key with the earlier tolerance (T6).
* `confirm_forgery_bound`: Bob accepts what Alice did not send at most with the earlier bound
  plus `1 / 2^(g+w)` (T5).
* `key_sync_bound`: all pieces of Alice's key are present at Bob in the same places.
* `honest_round`, `honest_session`, `honest_no_false_ack`: without interference everything goes
  through.
* `confirm_accounting`, `matrix_confirm`: accounting of the spending, and the matrix hash.
* `boot_confirm_agreed_key_upper`, `boot_confirm_agreed_key_lower`, `boot_false_ack_bound`,
  `boot_confirm_forgery_bound`, `boot_key_sync_bound`: the same when the initial secret is
  obtained through a broker (`Bootstrap.lean`).
* `demoGarble_counts`, `demoRead_counts`, `demoCut_counts`: the limits of the assumptions.

Assumptions and where they are recorded:
* Everything assumed by `AuthenticatedRound.lean` and `KeyGrowth.lean`, except honest delivery of
  Bob's answer: a shared secret (the hash key and the first mask), Alice's private randomness, a
  key packet is replaced only whole, Bob stops at the first rejection.
* The adversary also shifts or replaces the packet of the confirmation string whole. It chooses
  the edits of the key packet and of the string packet independently of each other
  (`CAttack.act`).
* The adversary replaces Bob's answer with any string or does not deliver it (`CAttack.reply`).
  Alice accepts one reply message per round and stops at the first mismatch.
* After Alice stops, the adversary itself conducts rounds with Bob (`soloW`): it assigns him
  packets and a tag. Bob does not know that Alice has stopped.
* If Alice continued after a round rejected by Bob, the count stops: this file asserts nothing
  about what follows. The share of such variants is at most `1 / 2^c`.
* For the bound `1 / 2^c` and for secrecy: in each round the adversary reads not all channels.
* The randomness of the confirmations does not depend on the rest of the randomness. In the
  counts it is given by a tape `ρ` for the whole session and enumerated from outside.

What is not here. The data phase in the new model: the theorems of `KeyUse.lean` about data are
proved for parties with identical lists of key pieces, while here Bob may end up with an extra
piece. Protection against a stop: the adversary can always stop Alice earlier than Bob.
Confirmations in the initial session with a broker: there Bob's answer goes over an
authentic channel.
-/

namespace Confirm

open WC (Tape tapes words mass tag)
open Multipath (split combine observe tapped)
open Counting
open AuthRound (Edit deliver ExactXU bitHash matrix_exact_xu untouched)
open KeyGrowth (outOf padOf roundSize)

/-! ## A round with a confirmation string -/

/-- The randomness of the confirmation in one round: a confirmation string of `c` bits and `m`
masks with which Alice splits it over the channels, in the same way as the key. -/
abbrev Coin (c m : Nat) : Type := BitVec c × Tape (BitVec c) m

/-- All variants of the randomness of the confirmation in one round. -/
def coins (c m : Nat) : List (Coin c m) := pairs (words c) (tapes (words c) m)

theorem mass_coins {c m : Nat} (F : Coin c m → Nat) :
    mass (coins c m) F =
      mass (words c) (fun conf => mass (tapes (words c) m) (fun cmasks => F (conf, cmasks))) :=
  mass_pairs _ _ F

theorem coins_length (c m : Nat) : (coins c m).length = 2^c * (2^c)^m := by
  rw [coins, pairs_length, WC.words_length, WC.tapes_length, WC.words_length]

/-- The adversary's strategy in a round with confirmation. It reads the channels from `taps`: both
the key packets and the packets of the confirmation string. From what it saw and from the honest
tag it chooses an edit for each key packet, an edit for each string packet, and the tag that will
reach Bob (`act`). Then it sees Bob's message and itself decides what reaches Alice (`reply`):
any string or nothing. The edit of a key packet and the edit of a string packet are a shift or a
whole replacement; they are chosen independently of each other. -/
structure CAttack (L c m w : Nat) where
  taps : Tape Bool (m+1)
  act : Tape (Option (BitVec L)) (m+1) → Tape (Option (BitVec c)) (m+1) → BitVec w →
    Tape (Edit L) (m+1) × Tape (Edit c) (m+1) × BitVec w
  reply : Tape (Option (BitVec L)) (m+1) → Tape (Option (BitVec c)) (m+1) → BitVec w →
    Option (BitVec c) → Option (BitVec c)

/-- Everything the adversary sees during a round with confirmation: the key packets and the string
packets in the available channels, the honest tag, Bob's message, and whether Alice continued.
Bob's message is the confirmation string he assembled if he accepted the round, and nothing if he
rejected. -/
abbrev CView (L c m w : Nat) : Type :=
  Tape (Option (BitVec L)) (m+1) × Tape (Option (BitVec c)) (m+1) × BitVec w ×
    Option (BitVec c) × Bool

section Round

variable {K : Type} {L c m w : Nat}

/-- The packets of the confirmation string that the adversary sees. -/
def confSeen (A : CAttack L c m w) (ρ : Coin c m) : Tape (Option (BitVec c)) (m+1) :=
  observe A.taps (split ρ.1 ρ.2)

/-- The attack on the key in the sense of `AuthenticatedRound.lean` into which an attack on a round
with confirmation turns when the randomness of the confirmation is given: the same channels, the
same edits of the key packets, the same tag. -/
def CAttack.toOld (A : CAttack L c m w) (ρ : Coin c m) : AuthRound.Attack L m w :=
  ⟨A.taps, fun obs t => ((A.act obs (confSeen A ρ) t).1, (A.act obs (confSeen A ρ) t).2.2)⟩

/-- The confirmation string assembled by Bob: the sum of the string packets that arrived, after
the edits. -/
def echo (A : CAttack L c m w) (ρ : Coin c m) (obs : Tape (Option (BitVec L)) (m+1))
    (t : BitVec w) : BitVec c :=
  combine (deliver (A.act obs (confSeen A ρ) t).2.1 (split ρ.1 ρ.2))

/-- Bob's message: the assembled string if he accepted the round, and nothing if he rejected. The
first argument of the observation `v` is the key packets seen, the second is the honest tag, the
third is Bob's decision. -/
def bobMsg (A : CAttack L c m w) (ρ : Coin c m) (v : KeyGrowth.View L m w) : Option (BitVec c) :=
  if v.2.2 then some (echo A ρ v.1 v.2.1) else none

/-- Alice continues the session only if the reply that reached her equals her confirmation
string. -/
def aliceOk (A : CAttack L c m w) (ρ : Coin c m) (v : KeyGrowth.View L m w) : Bool :=
  decide (A.reply v.1 (confSeen A ρ) v.2.1 (bobMsg A ρ v) = some ρ.1)

/-- The observation of a round with confirmation assembled from the observation of the key and the
randomness of the confirmation. -/
def lift (A : CAttack L c m w) (ρ : Coin c m) (v : KeyGrowth.View L m w) : CView L c m w :=
  (v.1, confSeen A ρ, v.2.1, bobMsg A ρ v, aliceOk A ρ v)

/-- A round with confirmation, written out step by step. Bob assembles the key from the packets
after the edits and accepts the round if the tag matches. These are the same `bobKey` and `answer`
as in the earlier model, for the attack `A.toOld ρ`. -/
theorem round_spec (hash : K → BitVec L → BitVec w) (A : CAttack L c m w) (ρ : Coin c m) (k : K)
    (padA padB : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) :
    AuthRound.bobKey hash (A.toOld ρ) k padA key masks =
        combine (deliver (A.act (observe A.taps (split key masks))
          (observe A.taps (split ρ.1 ρ.2)) (tag (hash k) padA key)).1 (split key masks)) ∧
      KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks =
        decide (tag (hash k) padB (AuthRound.bobKey hash (A.toOld ρ) k padA key masks) =
          (A.act (observe A.taps (split key masks))
            (observe A.taps (split ρ.1 ρ.2)) (tag (hash k) padA key)).2.2) :=
  ⟨rfl, rfl⟩

/-! ### A solo round: Alice has stopped, the adversary itself conducts the round with Bob -/

/-- The empty observation: the adversary has nothing to read. -/
def blank {X : Type} : (n : Nat) → Tape (Option X) n
  | 0 => .nil
  | n+1 => .cons none (blank n)

/-- A set of zero packets. -/
def zeros (L : Nat) : (n : Nat) → Tape (BitVec L) n
  | 0 => .nil
  | n+1 => .cons 0 (zeros L n)

/-- The key that Bob assembles in a solo round. Alice sent nothing, so the adversary assigns the
packets whole: the edits are applied to zero packets. -/
def soloKey (A : CAttack L c m w) : BitVec L :=
  combine (deliver (A.act (blank (m+1)) (blank (m+1)) 0).1 (zeros L (m+1)))

/-- The tag that Bob receives in a solo round. -/
def soloTag (A : CAttack L c m w) : BitVec w := (A.act (blank (m+1)) (blank (m+1)) 0).2.2

/-- The confirmation string that Bob assembles in a solo round. -/
def soloEcho (A : CAttack L c m w) : BitVec c :=
  combine (deliver (A.act (blank (m+1)) (blank (m+1)) 0).2.1 (zeros c (m+1)))

/-- Bob's decision in a solo round: the tag matches his mask. -/
def soloAccepts (hash : K → BitVec L → BitVec w) (A : CAttack L c m w) (k : K)
    (padB : BitVec w) : Bool :=
  decide (tag (hash k) padB (soloKey A) = soloTag A)

/-- The adversary's observation in a solo round: only Bob's message. -/
def soloView (A : CAttack L c m w) (ok : Bool) : CView L c m w :=
  (blank (m+1), blank (m+1), 0, if ok then some (soloEcho A) else none, false)

/-- Edits that replace each packet with the given value. -/
def overwriteAll : {n : Nat} → Tape (BitVec L) n → Tape (Edit L) n
  | _, .nil => .nil
  | _, .cons v vs => .cons (.overwrite v) (overwriteAll vs)

theorem deliver_overwriteAll : ∀ {n : Nat} (vs ps : Tape (BitVec L) n),
    deliver (overwriteAll vs) ps = vs
  | _, .nil, .nil => rfl
  | _, .cons v vs, .cons p ps => by
    show Tape.cons ((Edit.overwrite v).apply p) (deliver (overwriteAll vs) ps) = Tape.cons v vs
    rw [deliver_overwriteAll vs ps]
    rfl

/-- The adversary reads no channel. -/
def noTaps : (n : Nat) → Tape Bool n
  | 0 => .nil
  | n+1 => .cons false (noTaps n)

theorem tapped_noTaps : ∀ n : Nat, tapped (noTaps n) = 0
  | 0 => rfl
  | n+1 => by
    show (if false = true then 1 else 0) + tapped (noTaps n) = 0
    rw [tapped_noTaps n]
    rfl

/-- An attack of the earlier model that repeats a solo round: the adversary reads nothing, replaces
all of Alice's packets with its own, and substitutes its own tag. -/
def CAttack.toSolo (A : CAttack L c m w) : AuthRound.Attack L m w :=
  ⟨noTaps (m+1), fun _ _ =>
    (overwriteAll (deliver (A.act (blank (m+1)) (blank (m+1)) 0).1 (zeros L (m+1))), soloTag A)⟩

theorem solo_bobKey (hash : K → BitVec L → BitVec w) (A : CAttack L c m w) (k : K)
    (pad : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) :
    AuthRound.bobKey hash A.toSolo k pad key masks = soloKey A := by
  show combine (deliver (overwriteAll _) (split key masks)) = _
  rw [deliver_overwriteAll]
  rfl

theorem solo_answer (hash : K → BitVec L → BitVec w) (A : CAttack L c m w) (k : K)
    (padA padB : BitVec w) (key : BitVec L) (masks : Tape (BitVec L) m) :
    KeyGrowth.answer hash A.toSolo k padA padB key masks = soloAccepts hash A k padB := by
  unfold KeyGrowth.answer soloAccepts
  rw [solo_bobKey]
  rfl

end Round

/-! ## The session -/

/-- The adversary's strategy for a session of `r` rounds with confirmation. It chooses the next
step from everything it saw in the round. While Alice continues, the round is an ordinary one.
After Alice has stopped, the remaining rounds are solo: the adversary itself assigns Bob the
packets and the tag, and of its strategy only what it outputs on the empty observation is used.
-/
inductive CPlan (L c m w : Nat) : Nat → Type where
  | done : CPlan L c m w 0
  | round {r : Nat} (attack : CAttack L c m w) (next : CView L c m w → CPlan L c m w r) :
      CPlan L c m w (r+1)

/-- In each round the adversary reads at most `m` of the `m + 1` channels. -/
def CPlan.Incomplete {L c m w : Nat} : {r : Nat} → CPlan L c m w r → Prop
  | _, .done => True
  | _, .round attack next => tapped attack.taps ≤ m ∧ ∀ v, (next v).Incomplete

section Counters

variable {K : Type} {g w c m : Nat}

/-- The count of solo rounds. Alice has stopped, her outputs `aN` no longer grow. If the
adversary's tag matches Bob's mask, Bob accepts the round, appends the output of the key assigned
to him and takes the next mask from it; otherwise Bob stops. There is no randomness of Alice in
these rounds; for a uniform normalization each solo round is counted as `roundSize` variants. -/
def soloW (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) :
    {r : Nat} → Tape (Coin c m) r → CPlan (g + w) c m w r → List (CView (g + w) c m w) →
      List (BitVec g) → List (BitVec g) → K → BitVec w → Nat
  | _, .nil, .done, hN, aN, bN, _, _ => if T hN aN bN then 1 else 0
  | r+1, .cons _ ρs, .round A next, hN, aN, bN, k, padB =>
    if soloAccepts hash A k padB then
      roundSize (g + w) m *
        soloW hash T ρs (next (soloView A true)) (soloView A true :: hN) aN
          (outOf (soloKey A) :: bN) k (padOf (soloKey A))
    else
      (if T (soloView A false :: hN) aN bN then 1 else 0) * (roundSize (g + w) m)^(r+1)

/-- The real world of a session with confirmation. The randomness of the confirmations `ρ` is
given for the whole session; Alice's private randomness for the keys is enumerated. The check `T`
receives the history of observations, Alice's outputs and Bob's outputs. In a round there are
three outcomes. Bob accepted and Alice continued: both parties append the output and take a new
mask. Bob accepted and Alice stopped: only Bob appends the output, and solo rounds follow. Bob
rejected: the session ends, and the count is multiplied by the number of unplayed variants;
whether Alice continued at that point is visible in the observation. -/
def pairWC (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) :
    {r : Nat} → Tape (Coin c m) r → CPlan (g + w) c m w r → List (CView (g + w) c m w) →
      List (BitVec g) → List (BitVec g) → K → BitVec w → BitVec w → Nat
  | _, .nil, .done, hN, aN, bN, _, _, _ => if T hN aN bN then 1 else 0
  | r+1, .cons ρ ρs, .round A next, hN, aN, bN, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
        if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
          pairWC hash T ρs
            (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN)
            (outOf key :: aN)
            (outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks) :: bN) k
            (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
        else
          soloW hash T ρs
            (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
            (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN) aN
            (outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks) :: bN) k
            (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
      else
        (if T (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN) aN bN
          then 1 else 0) * (roundSize (g + w) m)^r

/-- The comparison world for solo rounds: instead of the output of each accepted round, all values
are substituted. -/
def soloIdealW (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) :
    {r : Nat} → Tape (Coin c m) r → CPlan (g + w) c m w r → List (CView (g + w) c m w) →
      List (BitVec g) → List (BitVec g) → K → BitVec w → Nat
  | _, .nil, .done, hN, aN, bN, _, _ => if T hN aN bN then 1 else 0
  | r+1, .cons _ ρs, .round A next, hN, aN, bN, k, padB =>
    if soloAccepts hash A k padB then
      roundSize (g + w) m * mass (words g) fun u =>
        soloIdealW hash T ρs (next (soloView A true)) (soloView A true :: hN) aN
          (u :: bN) k (padOf (soloKey A))
    else
      (if T (soloView A false :: hN) aN bN then 1 else 0) *
        (roundSize (g + w) m * 2^g)^(r+1)

/-- The comparison world. The observations are generated as in the real world, but instead of the
output of each accepted round all values are substituted: the parties have the same independent
uniform outputs; if Alice stopped and Bob accepted a round, his extra output is also uniform and
independent. -/
def idealWC (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) :
    {r : Nat} → Tape (Coin c m) r → CPlan (g + w) c m w r → List (CView (g + w) c m w) →
      List (BitVec g) → List (BitVec g) → K → BitVec w → BitVec w → Nat
  | _, .nil, .done, hN, aN, bN, _, _, _ => if T hN aN bN then 1 else 0
  | r+1, .cons ρ ρs, .round A next, hN, aN, bN, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
        if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
          mass (words g) fun u =>
            idealWC hash T ρs
              (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN)
              (u :: aN) (u :: bN) k
              (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
        else
          mass (words g) fun u =>
            soloIdealW hash T ρs
              (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
              (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN) aN
              (u :: bN) k
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
      else
        (if T (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN) aN bN
          then 1 else 0) * (2^g * (roundSize (g + w) m * 2^g)^r)

/-- The number of variants in which Alice continued the session after a round that Bob rejected:
the adversary guessed her confirmation string. After such a round all continuations are counted.
In solo rounds Alice has already stopped, and this event is impossible. -/
def falseAckW (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Tape (Coin c m) r → CPlan (g + w) c m w r → K → BitVec w → BitVec w → Nat
  | _, .nil, .done, _, _, _ => 0
  | r+1, .cons ρ ρs, .round A next, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
        if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
          falseAckW hash ρs
            (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) k
            (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
        else 0
      else
        if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
          (roundSize (g + w) m)^r
        else 0

/-- The real world with uniform randomness of the confirmations, hash key and initial mask shared
by the parties. In all there are `(coins.length · roundSize)^r · keys.length · 2^w` variants. -/
def pairSumC (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) : Nat :=
  mass (tapes (coins c m) r) fun ρ => mass keys fun k => mass (words w) fun pad =>
    pairWC hash T ρ plan [] [] [] k pad pad

/-- The comparison world with the same uniform choices. -/
def idealSumC (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) : Nat :=
  mass (tapes (coins c m) r) fun ρ => mass keys fun k => mass (words w) fun pad =>
    idealWC hash T ρ plan [] [] [] k pad pad

end Counters


/-! ## Reduction to the earlier model -/

section Reduction

variable {K : Type} {g w c m : Nat}

/-- A strategy of the earlier model that repeats the solo rounds: in each round the attack
`toSolo`, the continuation is chosen by Bob's decision. -/
def toOldSolo {L : Nat} : {r : Nat} → Tape (Coin c m) r → CPlan L c m w r →
    KeyGrowth.Plan L m w r
  | _, .nil, .done => .done
  | _, .cons _ ρs, .round A next =>
    .round A.toSolo (fun v => toOldSolo ρs (next (soloView A v.2.2)))

/-- A strategy of the earlier model that repeats a session with confirmation for given randomness
of the confirmations. While Alice continues, the round is repeated by the attack `toOld`. After a
round in which Bob accepted and Alice stopped, solo rounds follow. -/
def toOldPlan {L : Nat} : {r : Nat} → Tape (Coin c m) r → CPlan L c m w r →
    KeyGrowth.Plan L m w r
  | _, .nil, .done => .done
  | _, .cons ρ ρs, .round A next =>
    .round (A.toOld ρ) (fun v =>
      if aliceOk A ρ v then toOldPlan ρs (next (lift A ρ v))
      else toOldSolo ρs (next (lift A ρ v)))

theorem toOldSolo_incomplete {L : Nat} : ∀ {r : Nat} (ρs : Tape (Coin c m) r)
    (plan : CPlan L c m w r), (toOldSolo ρs plan).Incomplete
  | _, .nil, .done => trivial
  | _, .cons _ ρs, .round A next =>
    ⟨by
      show tapped (noTaps (m+1)) ≤ m
      rw [tapped_noTaps]
      exact Nat.zero_le m,
    fun _ => toOldSolo_incomplete ρs _⟩

/-- If in a session with confirmation the adversary reads not all channels in each round, the same
holds for the strategy of the earlier model that repeats it. -/
theorem toOldPlan_incomplete {L : Nat} : ∀ {r : Nat} (ρs : Tape (Coin c m) r)
    (plan : CPlan L c m w r), plan.Incomplete → (toOldPlan ρs plan).Incomplete
  | _, .nil, .done, _ => trivial
  | _, .cons ρ ρs, .round A next, h =>
    ⟨h.1, fun v => by
      show (if aliceOk A ρ v = true then toOldPlan ρs (next (lift A ρ v))
        else toOldSolo ρs (next (lift A ρ v))).Incomplete
      split
      · exact toOldPlan_incomplete ρs _ (h.2 _)
      · exact toOldSolo_incomplete ρs _⟩

/-- The check of the earlier model for solo rounds. From the history and the outputs of Bob of the
earlier model, recorded from the first round to the last, it restores the history and the outputs
of the session with confirmation and applies the check `T` to them. -/
def backSolo {L : Nat}
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) :
    {r : Nat} → Tape (Coin c m) r → CPlan L c m w r → List (CView L c m w) →
      List (BitVec g) → List (BitVec g) → List (KeyGrowth.View L m w) → List (BitVec g) → Bool
  | _, .nil, .done, hN, aN, bN, _, _ => T hN aN bN
  | _, .cons _ ρs, .round A next, hN, aN, bN, Hr, Br =>
    match Hr with
    | [] => false
    | v :: Hr' =>
      if v.2.2 then
        match Br with
        | [] => false
        | ob :: Br' =>
          backSolo T ρs (next (soloView A true)) (soloView A true :: hN) aN (ob :: bN) Hr' Br'
      else T (soloView A false :: hN) aN bN

/-- The check of the earlier model for a session with confirmation. The lists of the earlier model
are recorded from the first round to the last. After a round in which Alice stopped, her outputs
of the earlier model are disregarded. -/
def backT {L : Nat}
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) :
    {r : Nat} → Tape (Coin c m) r → CPlan L c m w r → List (CView L c m w) →
      List (BitVec g) → List (BitVec g) → List (KeyGrowth.View L m w) → List (BitVec g) →
      List (BitVec g) → Bool
  | _, .nil, .done, hN, aN, bN, _, _, _ => T hN aN bN
  | _, .cons ρ ρs, .round A next, hN, aN, bN, Hr, Ar, Br =>
    match Hr with
    | [] => false
    | v :: Hr' =>
      if v.2.2 then
        match Ar, Br with
        | o :: Ar', ob :: Br' =>
          if aliceOk A ρ v then
            backT T ρs (next (lift A ρ v)) (lift A ρ v :: hN) (o :: aN) (ob :: bN) Hr' Ar' Br'
          else
            backSolo T ρs (next (lift A ρ v)) (lift A ρ v :: hN) aN (ob :: bN) Hr' Br'
        | _, _ => false
      else T (lift A ρ v :: hN) aN bN

/-- A check of the earlier model equivalent to the check `T` in a session with confirmation: the
lists of the earlier model go from the last round to the first, so they are reversed. -/
def oldTest {L : Nat} (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    {r : Nat} (ρ : Tape (Coin c m) r) (plan : CPlan L c m w r) :
    List (KeyGrowth.View L m w) → List (BitVec g) → List (BitVec g) → Bool :=
  fun H A B => backT T ρ plan [] [] [] H.reverse A.reverse B.reverse

private theorem backSolo_round {L : Nat}
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (A : CAttack L c m w)
    (next : CView L c m w → CPlan L c m w r) (hN : List (CView L c m w))
    (aN bN : List (BitVec g)) (v : KeyGrowth.View L m w) (Hr : List (KeyGrowth.View L m w))
    (ob : BitVec g) (Br : List (BitVec g)) :
    backSolo T (.cons ρ ρs) (.round A next) hN aN bN (v :: Hr) (ob :: Br) =
      if v.2.2 then
        backSolo T ρs (next (soloView A true)) (soloView A true :: hN) aN (ob :: bN) Hr Br
      else T (soloView A false :: hN) aN bN := rfl

private theorem backSolo_stop {L : Nat}
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (A : CAttack L c m w)
    (next : CView L c m w → CPlan L c m w r) (hN : List (CView L c m w))
    (aN bN : List (BitVec g)) (v : KeyGrowth.View L m w) :
    backSolo T (.cons ρ ρs) (.round A next) hN aN bN [v] [] =
      if v.2.2 then false else T (soloView A false :: hN) aN bN := rfl

private theorem backT_round {L : Nat}
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (A : CAttack L c m w)
    (next : CView L c m w → CPlan L c m w r) (hN : List (CView L c m w))
    (aN bN : List (BitVec g)) (v : KeyGrowth.View L m w) (Hr : List (KeyGrowth.View L m w))
    (o : BitVec g) (Ar : List (BitVec g)) (ob : BitVec g) (Br : List (BitVec g)) :
    backT T (.cons ρ ρs) (.round A next) hN aN bN (v :: Hr) (o :: Ar) (ob :: Br) =
      if v.2.2 then
        if aliceOk A ρ v then
          backT T ρs (next (lift A ρ v)) (lift A ρ v :: hN) (o :: aN) (ob :: bN) Hr Ar Br
        else
          backSolo T ρs (next (lift A ρ v)) (lift A ρ v :: hN) aN (ob :: bN) Hr Br
      else T (lift A ρ v :: hN) aN bN := rfl

private theorem backT_stop {L : Nat}
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (A : CAttack L c m w)
    (next : CView L c m w → CPlan L c m w r) (hN : List (CView L c m w))
    (aN bN : List (BitVec g)) (v : KeyGrowth.View L m w) :
    backT T (.cons ρ ρs) (.round A next) hN aN bN [v] [] [] =
      if v.2.2 then false else T (lift A ρ v :: hN) aN bN := rfl

private theorem snoc_append {X : Type} (xs : List X) (x : X) (ys : List X) :
    (xs ++ [x]) ++ ys = xs ++ x :: ys := by simp

private theorem reverse_snoc {X : Type} (xs : List X) (x : X) :
    (xs ++ [x]).reverse = x :: xs.reverse := by simp

private theorem round_count (L m : Nat) :
    (words L).length * (tapes (words L) m).length = roundSize L m := by
  rw [WC.words_length, WC.tapes_length, WC.words_length]
  rfl

/-- Solo rounds in the real world: the count of the earlier model for the repeating strategy equals
the count of solo rounds. The condition ties the check of the earlier model to the check `T` on
all continuations of the lists. -/
private theorem solo_real (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (Q : List (KeyGrowth.View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool)
      (hist : List (KeyGrowth.View (g + w) m w)) (a b : List (BitVec g)) (k : K)
      (padA padB : BitVec w),
      (∀ X Y Z, Q (X ++ hist) (Y ++ a) (Z ++ b) =
        backSolo T ρs plan hN aN bN X.reverse Z.reverse) →
      KeyUse.pairW hash Q (toOldSolo ρs plan) hist a b k padA padB =
        soloW hash T ρs plan hN aN bN k padB := by
  induction plan with
  | done =>
    intro ρs hN aN bN Q hist a b k padA padB inv
    cases ρs
    have e : Q hist a b = T hN aN bN := inv [] [] []
    rw [toOldSolo, KeyUse.pairW, soloW, e]
  | @round r A next ih =>
    intro ρs hN aN bN Q hist a b k padA padB inv
    cases ρs with
    | cons ρ ρs =>
      rw [toOldSolo, KeyUse.pairW, soloW]
      by_cases acc : soloAccepts hash A k padB = true
      · rw [ite_eq_left acc]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
            soloW hash T ρs (next (soloView A true)) (soloView A true :: hN) aN
              (outOf (soloKey A) :: bN) k (padOf (soloKey A)))) _
          (fun key => mass_congr (g := fun _ =>
            soloW hash T ρs (next (soloView A true)) (soloView A true :: hN) aN
              (outOf (soloKey A) :: bN) k (padOf (soloKey A))) _ (fun masks => ?_))) ?_
        · have ans : KeyGrowth.answer hash A.toSolo k padA padB key masks = true :=
            (solo_answer hash A k padA padB key masks).trans acc
          have vok : (KeyGrowth.sessView hash A.toSolo k padA padB key masks).2.2 = true := ans
          rw [ite_eq_left ans, vok, solo_bobKey]
          apply ih
          intro X Y Z
          have h := inv (X ++ [KeyGrowth.sessView hash A.toSolo k padA padB key masks])
            (Y ++ [outOf key]) (Z ++ [outOf (soloKey A)])
          rw [snoc_append, snoc_append, snoc_append, reverse_snoc, reverse_snoc, backSolo_round,
            ite_eq_left vok] at h
          exact h
        · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count]
      · rw [ite_eq_right acc]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
            (if T (soloView A false :: hN) aN bN = true then 1 else 0) *
              (roundSize (g + w) m)^r)) _
          (fun key => mass_congr (g := fun _ =>
            (if T (soloView A false :: hN) aN bN = true then 1 else 0) *
              (roundSize (g + w) m)^r) _ (fun masks => ?_))) ?_
        · have ans : ¬ (KeyGrowth.answer hash A.toSolo k padA padB key masks = true) := by
            rw [solo_answer]
            exact acc
          have vno : (KeyGrowth.sessView hash A.toSolo k padA padB key masks).2.2 = false :=
            Bool.eq_false_iff.mpr ans
          have h := inv [KeyGrowth.sessView hash A.toSolo k padA padB key masks] [] []
          have e : Q (KeyGrowth.sessView hash A.toSolo k padA padB key masks :: hist) a b =
              T (soloView A false :: hN) aN bN := by
            refine h.trans ?_
            show backSolo T (.cons ρ ρs) (.round A next) hN aN bN
              [KeyGrowth.sessView hash A.toSolo k padA padB key masks] [] = _
            rw [backSolo_stop, vno]
            rfl
          rw [ite_eq_right ans, e]
        · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ]
          ac_rfl

/-- A session with confirmation in the real world: the count of the earlier model for the
repeating strategy equals the count of the session with confirmation. -/
private theorem main_real (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (Q : List (KeyGrowth.View (g + w) m w) → List (BitVec g) → List (BitVec g) → Bool)
      (hist : List (KeyGrowth.View (g + w) m w)) (a b : List (BitVec g)) (k : K)
      (padA padB : BitVec w),
      (∀ X Y Z, Q (X ++ hist) (Y ++ a) (Z ++ b) =
        backT T ρs plan hN aN bN X.reverse Y.reverse Z.reverse) →
      KeyUse.pairW hash Q (toOldPlan ρs plan) hist a b k padA padB =
        pairWC hash T ρs plan hN aN bN k padA padB := by
  induction plan with
  | done =>
    intro ρs hN aN bN Q hist a b k padA padB inv
    cases ρs
    have e : Q hist a b = T hN aN bN := inv [] [] []
    rw [toOldPlan, KeyUse.pairW, pairWC, e]
  | @round r A next ih =>
    intro ρs hN aN bN Q hist a b k padA padB inv
    cases ρs with
    | cons ρ ρs =>
      rw [toOldPlan, KeyUse.pairW, pairWC]
      apply mass_congr
      intro key
      apply mass_congr
      intro masks
      by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
      · have vok : (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks).2.2 = true := ans
        rw [ite_eq_left ans, ite_eq_left ans]
        by_cases ok : aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        · rw [ite_eq_left ok, ite_eq_left ok]
          apply ih
          intro X Y Z
          have h := inv (X ++ [KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks])
            (Y ++ [outOf key])
            (Z ++ [outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)])
          rw [snoc_append, snoc_append, snoc_append, reverse_snoc, reverse_snoc, reverse_snoc,
            backT_round, ite_eq_left vok, ite_eq_left ok] at h
          exact h
        · rw [ite_eq_right ok, ite_eq_right ok]
          apply solo_real
          intro X Y Z
          have h := inv (X ++ [KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks])
            (Y ++ [outOf key])
            (Z ++ [outOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)])
          rw [snoc_append, snoc_append, snoc_append, reverse_snoc, reverse_snoc, reverse_snoc,
            backT_round, ite_eq_left vok, ite_eq_right ok] at h
          exact h
      · have vno : (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks).2.2 = false :=
          Bool.eq_false_iff.mpr ans
        have h := inv [KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks] [] []
        have e : Q (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks :: hist) a b =
            T (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN)
              aN bN := by
          refine h.trans ?_
          show backT T (.cons ρ ρs) (.round A next) hN aN bN
            [KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks] [] [] = _
          rw [backT_stop, vno]
          rfl
        rw [ite_eq_right ans, ite_eq_right ans, e]

/-- Solo rounds in the comparison world. -/
private theorem solo_ideal (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (Q : List (KeyGrowth.View (g + w) m w) → List (BitVec g) → Bool)
      (hist : List (KeyGrowth.View (g + w) m w)) (o : List (BitVec g)) (k : K)
      (padA padB : BitVec w),
      (∀ X Y, Q (X ++ hist) (Y ++ o) = backSolo T ρs plan hN aN bN X.reverse Y.reverse) →
      KeyGrowth.idealW hash Q (toOldSolo ρs plan) hist o k padA padB =
        soloIdealW hash T ρs plan hN aN bN k padB := by
  induction plan with
  | done =>
    intro ρs hN aN bN Q hist o k padA padB inv
    cases ρs
    have e : Q hist o = T hN aN bN := inv [] []
    rw [toOldSolo, KeyGrowth.idealW, soloIdealW, e]
  | @round r A next ih =>
    intro ρs hN aN bN Q hist o k padA padB inv
    cases ρs with
    | cons ρ ρs =>
      rw [toOldSolo, KeyGrowth.idealW, soloIdealW]
      by_cases acc : soloAccepts hash A k padB = true
      · rw [ite_eq_left acc]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
            mass (words g) fun u =>
              soloIdealW hash T ρs (next (soloView A true)) (soloView A true :: hN) aN
                (u :: bN) k (padOf (soloKey A)))) _
          (fun key => mass_congr (g := fun _ =>
            mass (words g) fun u =>
              soloIdealW hash T ρs (next (soloView A true)) (soloView A true :: hN) aN
                (u :: bN) k (padOf (soloKey A))) _ (fun masks => ?_))) ?_
        · have ans : KeyGrowth.answer hash A.toSolo k padA padB key masks = true :=
            (solo_answer hash A k padA padB key masks).trans acc
          have vok : (KeyGrowth.sessView hash A.toSolo k padA padB key masks).2.2 = true := ans
          rw [ite_eq_left ans, vok, solo_bobKey]
          apply mass_congr
          intro u
          apply ih
          intro X Y
          have h := inv (X ++ [KeyGrowth.sessView hash A.toSolo k padA padB key masks])
            (Y ++ [u])
          rw [snoc_append, snoc_append, reverse_snoc, reverse_snoc, backSolo_round,
            ite_eq_left vok] at h
          exact h
        · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count]
      · rw [ite_eq_right acc]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
            (if T (soloView A false :: hN) aN bN = true then 1 else 0) *
              (2^g * (roundSize (g + w) m * 2^g)^r))) _
          (fun key => mass_congr (g := fun _ =>
            (if T (soloView A false :: hN) aN bN = true then 1 else 0) *
              (2^g * (roundSize (g + w) m * 2^g)^r)) _ (fun masks => ?_))) ?_
        · have ans : ¬ (KeyGrowth.answer hash A.toSolo k padA padB key masks = true) := by
            rw [solo_answer]
            exact acc
          have vno : (KeyGrowth.sessView hash A.toSolo k padA padB key masks).2.2 = false :=
            Bool.eq_false_iff.mpr ans
          have h := inv [KeyGrowth.sessView hash A.toSolo k padA padB key masks] []
          have e : Q (KeyGrowth.sessView hash A.toSolo k padA padB key masks :: hist) o =
              T (soloView A false :: hN) aN bN := by
            refine h.trans ?_
            show backSolo T (.cons ρ ρs) (.round A next) hN aN bN
              [KeyGrowth.sessView hash A.toSolo k padA padB key masks] [] = _
            rw [backSolo_stop, vno]
            rfl
          rw [ite_eq_right ans, e]
        · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count, Nat.pow_succ]
          ac_rfl

/-- A session with confirmation in the comparison world. -/
private theorem main_ideal (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (Q : List (KeyGrowth.View (g + w) m w) → List (BitVec g) → Bool)
      (hist : List (KeyGrowth.View (g + w) m w)) (o : List (BitVec g)) (k : K)
      (padA padB : BitVec w),
      (∀ X Y, Q (X ++ hist) (Y ++ o) =
        backT T ρs plan hN aN bN X.reverse Y.reverse Y.reverse) →
      KeyGrowth.idealW hash Q (toOldPlan ρs plan) hist o k padA padB =
        idealWC hash T ρs plan hN aN bN k padA padB := by
  induction plan with
  | done =>
    intro ρs hN aN bN Q hist o k padA padB inv
    cases ρs
    have e : Q hist o = T hN aN bN := inv [] []
    rw [toOldPlan, KeyGrowth.idealW, idealWC, e]
  | @round r A next ih =>
    intro ρs hN aN bN Q hist o k padA padB inv
    cases ρs with
    | cons ρ ρs =>
      rw [toOldPlan, KeyGrowth.idealW, idealWC]
      apply mass_congr
      intro key
      apply mass_congr
      intro masks
      by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
      · have vok : (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks).2.2 = true := ans
        rw [ite_eq_left ans, ite_eq_left ans]
        by_cases ok : aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        · rw [ite_eq_left ok, ite_eq_left ok]
          apply mass_congr
          intro u
          apply ih
          intro X Y
          have h := inv (X ++ [KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks])
            (Y ++ [u])
          rw [snoc_append, snoc_append, reverse_snoc, reverse_snoc, backT_round,
            ite_eq_left vok, ite_eq_left ok] at h
          exact h
        · rw [ite_eq_right ok, ite_eq_right ok]
          apply mass_congr
          intro u
          apply solo_ideal
          intro X Y
          have h := inv (X ++ [KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks])
            (Y ++ [u])
          rw [snoc_append, snoc_append, reverse_snoc, reverse_snoc, backT_round,
            ite_eq_left vok, ite_eq_right ok] at h
          exact h
      · have vno : (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks).2.2 = false :=
          Bool.eq_false_iff.mpr ans
        have h := inv [KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks] []
        have e : Q (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks :: hist) o =
            T (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN)
              aN bN := by
          refine h.trans ?_
          show backT T (.cons ρ ρs) (.round A next) hN aN bN
            [KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks] [] [] = _
          rw [backT_stop, vno]
          rfl
        rw [ite_eq_right ans, ite_eq_right ans, e]

/-- Reduction of the real world. For any given randomness of the confirmations the count of the
session with confirmation equals the count of the earlier model for the strategy `toOldPlan` and
the check `oldTest`. Replacing Bob's answer gives the adversary only what is in the earlier model,
plus the ability to stop Alice. -/
theorem pairWC_eq_old (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Tape (Coin c m) r) (plan : CPlan (g + w) c m w r) (k : K) (padA padB : BitVec w) :
    pairWC hash T ρ plan [] [] [] k padA padB =
      KeyUse.pairW hash (oldTest T ρ plan) (toOldPlan ρ plan) [] [] [] k padA padB :=
  (main_real hash T plan ρ [] [] [] (oldTest T ρ plan) [] [] [] k padA padB
    (fun X Y Z => by simp only [oldTest, List.append_nil])).symm

/-- Reduction of the comparison world. -/
theorem idealWC_eq_old (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Tape (Coin c m) r) (plan : CPlan (g + w) c m w r) (k : K) (padA padB : BitVec w) :
    idealWC hash T ρ plan [] [] [] k padA padB =
      KeyGrowth.idealW hash (fun H O => oldTest T ρ plan H O O) (toOldPlan ρ plan) [] [] k
        padA padB :=
  (main_ideal hash T plan ρ [] [] [] (fun H O => oldTest T ρ plan H O O) [] [] k padA padB
    (fun X Y => by simp only [oldTest, List.append_nil])).symm

end Reduction


/-! ## The confirmation string cannot be guessed -/

/-- The main lemma about confirmation. A string of `c` bits is split over `m + 1` channels, the
adversary reads at most `m` of them. `rej` is any event that depends only on what was read,
`guess` is any guess of the string from what was read. Then the guess is correct in at most a
share `1 / 2^c` of those variants in which the event occurred: what was read says nothing about
the string. -/
theorem guess_bound {c m : Nat} (taps : Tape Bool (m+1)) (closed : tapped taps ≤ m)
    (rej : Tape (Option (BitVec c)) (m+1) → Bool)
    (guess : Tape (Option (BitVec c)) (m+1) → Option (BitVec c)) :
    2^c * mass (coins c m) (fun ρ =>
        if rej (observe taps (split ρ.1 ρ.2)) = true ∧
          guess (observe taps (split ρ.1 ρ.2)) = some ρ.1 then 1 else 0) ≤
      mass (coins c m) (fun ρ => if rej (observe taps (split ρ.1 ρ.2)) = true then 1 else 0) := by
  rw [mass_coins, mass_coins]
  have shift : ∀ κ : BitVec c,
      mass (words c) (fun conf => mass (tapes (words c) m) (fun cm =>
        if rej (observe taps (split conf cm)) = true ∧
          guess (observe taps (split conf cm)) = some conf then 1 else 0)) =
      mass (words c) (fun conf => mass (tapes (words c) m) (fun cm =>
        if rej (observe taps (split conf cm)) = true ∧
          guess (observe taps (split conf cm)) = some (conf ^^^ κ) then 1 else 0)) :=
    fun κ => PD.blind_shift κ taps closed (fun _ => untouched c (m+1))
      (fun o _ x => if rej o = true ∧ guess o = some x then 1 else 0) (fun _ _ _ => rfl)
  have once : ∀ (o : Tape (Option (BitVec c)) (m+1)),
      mass (words c) (fun x => if rej o = true ∧ guess o = some x then 1 else 0) ≤
        if rej o = true then 1 else 0 := by
    intro o
    by_cases hr : rej o = true
    · rw [ite_eq_left hr]
      cases hg : guess o with
      | none =>
        have z : ∀ x : BitVec c,
            (if rej o = true ∧ (none : Option (BitVec c)) = some x then 1 else 0) = 0 := by
          intro x
          simp
        rw [mass_congr _ z, mass_const, Nat.mul_zero]
        exact Nat.zero_le 1
      | some y =>
        have e : ∀ x : BitVec c,
            (if rej o = true ∧ some y = some x then 1 else 0) =
              (if x = y then (fun _ : BitVec c => 1) x else 0) := by
          intro x
          by_cases h : x = y
          · simp [hr, h]
          · have h' : ¬ (y = x) := fun e => h e.symm
            simp [h, h']
        rw [mass_congr _ e, mass_pick y (fun _ => 1)]
        exact Nat.le_refl 1
    · rw [ite_eq_right hr]
      have z : ∀ x : BitVec c,
          (if rej o = true ∧ guess o = some x then 1 else 0) = 0 := by
        intro x
        simp [hr]
      rw [mass_congr _ z, mass_const, Nat.mul_zero]
      exact Nat.le_refl 0
  calc 2^c * mass (words c) (fun conf => mass (tapes (words c) m) (fun cm =>
          if rej (observe taps (split conf cm)) = true ∧
            guess (observe taps (split conf cm)) = some conf then 1 else 0))
      = mass (words c) (fun _ => mass (words c) (fun conf => mass (tapes (words c) m) (fun cm =>
          if rej (observe taps (split conf cm)) = true ∧
            guess (observe taps (split conf cm)) = some conf then 1 else 0))) := by
        rw [mass_const, WC.words_length]
    _ = mass (words c) (fun κ => mass (words c) (fun conf => mass (tapes (words c) m) (fun cm =>
          if rej (observe taps (split conf cm)) = true ∧
            guess (observe taps (split conf cm)) = some (conf ^^^ κ) then 1 else 0))) :=
        mass_congr _ shift
    _ = mass (words c) (fun conf => mass (tapes (words c) m) (fun cm => mass (words c) (fun κ =>
          if rej (observe taps (split conf cm)) = true ∧
            guess (observe taps (split conf cm)) = some (conf ^^^ κ) then 1 else 0))) := by
        rw [mass_swap]
        apply mass_congr
        intro conf
        exact mass_swap _ _ _
    _ = mass (words c) (fun conf => mass (tapes (words c) m) (fun cm => mass (words c) (fun x =>
          if rej (observe taps (split conf cm)) = true ∧
            guess (observe taps (split conf cm)) = some x then 1 else 0))) := by
        apply mass_congr
        intro conf
        apply mass_congr
        intro cm
        exact xor_mass conf (fun x =>
          if rej (observe taps (split conf cm)) = true ∧
            guess (observe taps (split conf cm)) = some x then 1 else 0)
    _ ≤ _ := mass_mono _ (fun conf => mass_mono _ (fun cm => once _))

section Bounds

variable {K : Type} {g w c m : Nat}

private theorem swap22 {A B C D : Type} (as : List A) (bs : List B) (cs : List C) (ds : List D)
    (f : A → B → C → D → Nat) :
    mass as (fun a => mass bs (fun b => mass cs (fun c => mass ds (fun d => f a b c d)))) =
      mass cs (fun c => mass ds (fun d => mass as (fun a => mass bs (fun b => f a b c d)))) := by
  calc mass as (fun a => mass bs (fun b => mass cs (fun c => mass ds (fun d => f a b c d))))
      = mass as (fun a => mass cs (fun c => mass bs (fun b => mass ds (fun d => f a b c d)))) :=
        mass_congr _ (fun a => mass_swap bs cs _)
    _ = mass cs (fun c => mass as (fun a => mass bs (fun b => mass ds (fun d => f a b c d)))) :=
        mass_swap as cs _
    _ = mass cs (fun c => mass as (fun a => mass ds (fun d => mass bs (fun b => f a b c d)))) :=
        mass_congr _ (fun c => mass_congr _ (fun a => mass_swap bs ds _))
    _ = _ := mass_congr _ (fun c => mass_swap as ds _)

private theorem sum_le_const {X : Type} (xs : List X) (c d : Nat) (F : X → Nat)
    (h : ∀ x, c * F x ≤ d) : c * mass xs F ≤ xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d]
  exact mass_mono xs h

private theorem sum_affine {X : Type} (xs : List X) (a b c : Nat) (F G : X → Nat)
    (h : ∀ x, a * F x ≤ b * G x + c) : a * mass xs F ≤ b * mass xs G + xs.length * c := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs c, ← mass_add]
  exact mass_mono xs h

private theorem swap_coins {X Y Z : Type} (xs : List X) (ys : List Y) (zs : List Z)
    (f : Z → X → Y → Nat) :
    mass xs (fun x => mass ys (fun y => mass zs (fun z => f z x y))) =
      mass zs (fun z => mass xs (fun x => mass ys (fun y => f z x y))) := by
  refine Eq.trans (mass_congr _ (fun x => mass_swap ys zs _)) ?_
  exact mass_swap xs zs _

/-- The contribution of one variant of a round to the count of false confirmations. -/
private def ackStep (hash : K → BitVec (g + w) → BitVec w) {r : Nat} (A : CAttack (g + w) c m w)
    (next : CView (g + w) c m w → CPlan (g + w) c m w r) (k : K) (padA padB : BitVec w)
    (ρ : Coin c m) (ρs : Tape (Coin c m) r) (key : BitVec (g + w))
    (masks : Tape (BitVec (g + w)) m) : Nat :=
  if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
    if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
      falseAckW hash ρs
        (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) k
        (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
    else 0
  else
    if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
      (roundSize (g + w) m)^r
    else 0

private theorem falseAckW_round (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (A : CAttack (g + w) c m w) (next : CView (g + w) c m w → CPlan (g + w) c m w r) (k : K)
    (padA padB : BitVec w) (ρ : Coin c m) (ρs : Tape (Coin c m) r) :
    falseAckW hash (.cons ρ ρs) (.round A next) k padA padB =
      mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun masks =>
        ackStep hash A next k padA padB ρ ρs key masks)) := rfl

/-- For one round, with the key and the masks given. Weight `1` goes to the variants of the
randomness of the confirmation in which Bob accepted the round, weight `2^c` to the variants in
which Bob rejected and Alice continued. The sum of the weights does not exceed the number of
variants: a false confirmation occurs in at most a share `1 / 2^c` of the rejections. -/
private theorem weight_bound (hash : K → BitVec (g + w) → BitVec w) (A : CAttack (g + w) c m w)
    (closed : tapped A.taps ≤ m) (k : K) (padA padB : BitVec w) (key : BitVec (g + w))
    (masks : Tape (BitVec (g + w)) m) :
    mass (coins c m) (fun ρ =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
      else if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
        then 2^c else 0) ≤ (coins c m).length := by
  let acc : Tape (Option (BitVec c)) (m+1) → Bool := fun o =>
    decide (tag (hash k) padB (combine (deliver
      (A.act (observe A.taps (split key masks)) o (tag (hash k) padA key)).1 (split key masks))) =
        (A.act (observe A.taps (split key masks)) o (tag (hash k) padA key)).2.2)
  let rej : Tape (Option (BitVec c)) (m+1) → Bool := fun o => !acc o
  let guess : Tape (Option (BitVec c)) (m+1) → Option (BitVec c) := fun o =>
    A.reply (observe A.taps (split key masks)) o (tag (hash k) padA key) none
  have pt : ∀ ρ : Coin c m,
      (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
        else if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
          then 2^c else 0) =
      (if rej (observe A.taps (split ρ.1 ρ.2)) = true then 0 else 1) +
        2^c * (if rej (observe A.taps (split ρ.1 ρ.2)) = true ∧
          guess (observe A.taps (split ρ.1 ρ.2)) = some ρ.1 then 1 else 0) := by
    intro ρ
    have ea : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks =
        acc (observe A.taps (split ρ.1 ρ.2)) := rfl
    by_cases h : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
    · have hr : rej (observe A.taps (split ρ.1 ρ.2)) = false := by
        show (!acc (observe A.taps (split ρ.1 ρ.2))) = false
        rw [← ea, h]
        rfl
      rw [ite_eq_left h]
      simp [hr]
    · have hf : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = false :=
        Bool.eq_false_iff.mpr h
      have hr : rej (observe A.taps (split ρ.1 ρ.2)) = true := by
        show (!acc (observe A.taps (split ρ.1 ρ.2))) = true
        rw [← ea, hf]
        rfl
      have bm : bobMsg A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) =
          none := by
        show (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
          then some _ else none) = none
        rw [ite_eq_right h]
      have eo : aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) =
          decide (guess (observe A.taps (split ρ.1 ρ.2)) = some ρ.1) := by
        show decide (A.reply _ _ _
          (bobMsg A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)) = some ρ.1) = _
        rw [bm]
        rfl
      rw [ite_eq_right h, eo]
      by_cases hg : guess (observe A.taps (split ρ.1 ρ.2)) = some ρ.1
      · simp [hr, hg]
      · simp [hr, hg]
  rw [mass_congr _ pt, mass_add, mass_scale_left]
  have gb := guess_bound A.taps closed rej guess
  have whole : mass (coins c m) (fun ρ =>
        if rej (observe A.taps (split ρ.1 ρ.2)) = true then 0 else 1) +
      mass (coins c m) (fun ρ =>
        if rej (observe A.taps (split ρ.1 ρ.2)) = true then 1 else 0) = (coins c m).length := by
    rw [← mass_add]
    have one : ∀ ρ : Coin c m,
        (if rej (observe A.taps (split ρ.1 ρ.2)) = true then 0 else 1) +
          (if rej (observe A.taps (split ρ.1 ρ.2)) = true then 1 else 0) = 1 := by
      intro ρ
      split <;> rfl
    rw [mass_congr _ one, mass_const, Nat.mul_one]
  rw [← whole]
  exact Nat.add_le_add_left gb _

/-- Authenticity of Bob's answer. In a session with confirmation the adversary replaces Bob's
answer arbitrarily, and in each round reads at most `m` of the `m + 1` channels. Then the share of
variants in which Alice at least once continued the session after a round rejected by Bob is at
most `1 / 2^c`, whatever the number of rounds. The bound holds for any hash function, hash key and
masks of the parties: it follows only from the confirmation string being invisible to the
adversary. -/
theorem false_ack_bound (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    plan.Incomplete → ∀ (k : K) (padA padB : BitVec w),
      2^c * mass (tapes (coins c m) r) (fun ρ => falseAckW hash ρ plan k padA padB) ≤
        ((coins c m).length * roundSize (g + w) m)^r := by
  induction plan with
  | done =>
    intro _ k padA padB
    rw [mass_tapes_zero, falseAckW, Nat.mul_zero]
    exact Nat.zero_le _
  | @round r A next ih =>
    intro inc k padA padB
    obtain ⟨closed, incNext⟩ := inc
    rw [mass_tapes,
      mass_congr _ (fun ρ => mass_congr _ (fun ρs => falseAckW_round hash A next k padA padB ρ ρs)),
      swap22]
    have step : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
        2^c * mass (coins c m) (fun ρ => mass (tapes (coins c m) r) (fun ρs =>
          ackStep hash A next k padA padB ρ ρs key masks)) ≤
        (coins c m).length * ((coins c m).length * roundSize (g + w) m)^r := by
      intro key masks
      have perρ : ∀ ρ : Coin c m,
          2^c * mass (tapes (coins c m) r) (fun ρs =>
            ackStep hash A next k padA padB ρ ρs key masks) ≤
          ((coins c m).length * roundSize (g + w) m)^r *
            (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
              else if aliceOk A ρ
                  (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
                then 2^c else 0) := by
        intro ρ
        by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
        · by_cases ok : aliceOk A ρ
              (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
          · have e : ∀ ρs : Tape (Coin c m) r,
                ackStep hash A next k padA padB ρ ρs key masks =
                  falseAckW hash ρs
                    (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
                    k (padOf key)
                    (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) := by
              intro ρs
              unfold ackStep
              rw [ite_eq_left ans, ite_eq_left ok]
            rw [mass_congr _ e, ite_eq_left ans, Nat.mul_one]
            exact ih _ (incNext _) k _ _
          · have e : ∀ ρs : Tape (Coin c m) r,
                ackStep hash A next k padA padB ρ ρs key masks = 0 := by
              intro ρs
              unfold ackStep
              rw [ite_eq_left ans, ite_eq_right ok]
            rw [mass_congr _ e, mass_const, Nat.mul_zero, Nat.mul_zero]
            exact Nat.zero_le _
        · by_cases ok : aliceOk A ρ
              (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
          · have e : ∀ ρs : Tape (Coin c m) r,
                ackStep hash A next k padA padB ρ ρs key masks = (roundSize (g + w) m)^r := by
              intro ρs
              unfold ackStep
              rw [ite_eq_right ans, ite_eq_left ok]
            rw [mass_congr _ e, mass_const, WC.tapes_length, ite_eq_right ans, ite_eq_left ok,
              Nat.mul_pow]
            exact Nat.le_of_eq (Nat.mul_comm _ _)
          · have e : ∀ ρs : Tape (Coin c m) r,
                ackStep hash A next k padA padB ρ ρs key masks = 0 := by
              intro ρs
              unfold ackStep
              rw [ite_eq_right ans, ite_eq_right ok]
            rw [mass_congr _ e, mass_const, Nat.mul_zero, Nat.mul_zero]
            exact Nat.zero_le _
      calc 2^c * mass (coins c m) (fun ρ => mass (tapes (coins c m) r) (fun ρs =>
              ackStep hash A next k padA padB ρ ρs key masks))
          = mass (coins c m) (fun ρ => 2^c * mass (tapes (coins c m) r) (fun ρs =>
              ackStep hash A next k padA padB ρ ρs key masks)) := (mass_scale_left _ _ _).symm
        _ ≤ mass (coins c m) (fun ρ => ((coins c m).length * roundSize (g + w) m)^r *
              (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
                else if aliceOk A ρ
                    (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
                  then 2^c else 0)) := mass_mono _ perρ
        _ = ((coins c m).length * roundSize (g + w) m)^r * mass (coins c m) (fun ρ =>
              (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then 1
                else if aliceOk A ρ
                    (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
                  then 2^c else 0)) := mass_scale_left _ _ _
        _ ≤ ((coins c m).length * roundSize (g + w) m)^r * (coins c m).length :=
            Nat.mul_le_mul_left _ (weight_bound hash A closed k padA padB key masks)
        _ = _ := Nat.mul_comm _ _
    have total := sum_le_const (words (g + w)) (2^c) _ _ (fun key =>
      sum_le_const (tapes (words (g + w)) m) (2^c) _ _ (fun masks => step key masks))
    have size : (words (g + w)).length * ((tapes (words (g + w)) m).length *
        ((coins c m).length * ((coins c m).length * roundSize (g + w) m)^r)) =
        ((coins c m).length * roundSize (g + w) m)^(r+1) := by
      rw [Nat.pow_succ, ← round_count (g + w) m]
      ac_rfl
    rw [size] at total
    exact total

/-- The keys of both parties and an ideal shared key when the adversary replaces Bob's answer: an
upper bound (T6 without the assumption of honest delivery of the answer). The model: everything
assumed by `KeyUse.agreed_key_upper`, except one thing: the adversary replaces Bob's answer with
anything; after Alice stops it itself conducts rounds with Bob. The check receives all
observations, Alice's outputs and Bob's outputs. It fires in the real world at most as often as in
the comparison world, with the earlier tolerance `agreedSlack`, that is
`6r · (1 / 2^(g+w) + 1 / 2^w)`. The comparison world: the parties have the same independent
uniform outputs, and Bob's extra outputs are also uniform and independent. Both worlds stop if
Alice continued after a rejection by Bob; the share of such variants is bounded in
`false_ack_bound`. -/
theorem confirm_agreed_key_upper {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * (2^g)^r * pairSumC keys hash T plan ≤
      (keys.length * 2^(g + w))^r * idealSumC keys hash T plan +
        ((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r := by
  have point : ∀ ρ : Tape (Coin c m) r,
      (keys.length * 2^(g + w))^r * (2^g)^r *
          (mass keys fun k => mass (words w) fun pad =>
            pairWC hash T ρ plan [] [] [] k pad pad) ≤
        (keys.length * 2^(g + w))^r *
          (mass keys fun k => mass (words w) fun pad =>
            idealWC hash T ρ plan [] [] [] k pad pad) +
          KeyUse.agreedSlack keys share g w m r := by
    intro ρ
    have h := KeyUse.agreed_key_upper xu (oldTest T ρ plan) (toOldPlan ρ plan)
      (toOldPlan_incomplete ρ plan incomplete)
    unfold KeyUse.pairSum KeyGrowth.idealSum at h
    rw [mass_congr _ (fun k => mass_congr _ (fun pad => pairWC_eq_old hash T ρ plan k pad pad)),
      mass_congr _ (fun k => mass_congr _ (fun pad => idealWC_eq_old hash T ρ plan k pad pad))]
    exact h
  have s := sum_affine (tapes (coins c m) r) _ _ _ _ _ point
  rw [WC.tapes_length] at s
  exact s

/-- The same in the opposite direction. Together with `confirm_agreed_key_upper` this is
indistinguishability in both directions. -/
theorem confirm_agreed_key_lower {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * idealSumC keys hash T plan ≤
      (keys.length * 2^(g + w))^r * (2^g)^r * pairSumC keys hash T plan +
        ((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r := by
  have point : ∀ ρ : Tape (Coin c m) r,
      (keys.length * 2^(g + w))^r *
          (mass keys fun k => mass (words w) fun pad =>
            idealWC hash T ρ plan [] [] [] k pad pad) ≤
        (keys.length * 2^(g + w))^r * (2^g)^r *
          (mass keys fun k => mass (words w) fun pad =>
            pairWC hash T ρ plan [] [] [] k pad pad) +
          KeyUse.agreedSlack keys share g w m r := by
    intro ρ
    have h := KeyUse.agreed_key_lower xu (oldTest T ρ plan) (toOldPlan ρ plan)
      (toOldPlan_incomplete ρ plan incomplete)
    unfold KeyUse.pairSum KeyGrowth.idealSum at h
    rw [mass_congr _ (fun k => mass_congr _ (fun pad => pairWC_eq_old hash T ρ plan k pad pad)),
      mass_congr _ (fun k => mass_congr _ (fun pad => idealWC_eq_old hash T ρ plan k pad pad))]
    exact h
  have s := sum_affine (tapes (coins c m) r) _ _ _ _ _ point
  rw [WC.tapes_length] at s
  exact s

end Bounds


/-! ## Authenticity of the key when the answer is replaced -/

section Forgery

variable {K : Type} {g w c m : Nat}

/-- The count of forgery in solo rounds: Bob accepted the very first solo round, that is, a key
that Alice did not send. Then all continuations are counted. If Bob rejected it, he stopped and
there is no forgery. -/
def soloForgeW (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → CPlan (g + w) c m w r → K → BitVec w → Nat
  | _, .done, _, _ => 0
  | r+1, .round A _, k, padB =>
    if soloAccepts hash A k padB then (roundSize (g + w) m)^(r+1) else 0

/-- The number of variants in which Bob at least once accepted something that Alice did not send:
a key different from her key in that round, or a solo round after she stopped. After the first
such round all continuations are counted. -/
def forgeWC (hash : K → BitVec (g + w) → BitVec w) :
    {r : Nat} → Tape (Coin c m) r → CPlan (g + w) c m w r → K → BitVec w → BitVec w → Nat
  | _, .nil, .done, _, _, _ => 0
  | r+1, .cons ρ ρs, .round A next, k, padA, padB =>
    mass (words (g + w)) fun key => mass (tapes (words (g + w)) m) fun masks =>
      if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks then
        if AuthRound.bobKey hash (A.toOld ρ) k padA key masks = key then
          if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) then
            forgeWC hash ρs
              (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) k
              (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
          else
            soloForgeW hash
              (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))) k
              (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
        else (roundSize (g + w) m)^r
      else 0

/-- The same for uniform randomness of the confirmations, hash key and initial mask. -/
def forgeSumC (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) : Nat :=
  mass (tapes (coins c m) r) fun ρ => mass keys fun k => mass (words w) fun pad =>
    forgeWC hash ρ plan k pad pad

private theorem sum_le_const' {X : Type} (xs : List X) (c d : Nat) (F : X → Nat)
    (h : ∀ x, c * F x ≤ d) : c * mass xs F ≤ xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d]
  exact mass_mono xs h

private theorem sum_affine' {X : Type} (xs : List X) (a b c : Nat) (F G : X → Nat)
    (h : ∀ x, a * F x ≤ b * G x + c) : a * mass xs F ≤ b * mass xs G + xs.length * c := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs c, ← mass_add]
  exact mass_mono xs h

/-- A solo round against the earlier model. In the earlier model Alice sends her key in this round
too; the key of the adversary accepted by Bob differs from it in all variants except a share
`1 / 2^(g+w)`. Hence the addend `roundSize^r`. -/
private theorem solo_forge (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w) :
    2^(g + w) * soloForgeW hash plan k padB ≤
      2^(g + w) * KeyGrowth.forgeW hash (toOldSolo ρs plan) k padA padB +
        (roundSize (g + w) m)^r := by
  cases plan with
  | done =>
    cases ρs
    rw [soloForgeW, Nat.mul_zero]
    exact Nat.zero_le _
  | @round r A next =>
    cases ρs with
    | cons ρ ρs =>
      rw [soloForgeW]
      by_cases acc : soloAccepts hash A k padB = true
      · rw [ite_eq_left acc, toOldSolo, KeyGrowth.forgeW]
        have count : mass (words (g + w)) (fun key => mass (tapes (words (g + w)) m) (fun _ =>
              if key = soloKey A then 0 else (roundSize (g + w) m)^r)) +
            (tapes (words (g + w)) m).length * (roundSize (g + w) m)^r =
            (roundSize (g + w) m)^(r+1) := by
          have inner : ∀ key : BitVec (g + w),
              mass (tapes (words (g + w)) m) (fun _ =>
                if key = soloKey A then 0 else (roundSize (g + w) m)^r) =
              if key = soloKey A then 0
              else (fun _ : BitVec (g + w) =>
                (tapes (words (g + w)) m).length * (roundSize (g + w) m)^r) key := by
            intro key
            rw [mass_const]
            split
            · rw [Nat.mul_zero]
            · rfl
          have ex := mass_except (soloKey A) (fun _ : BitVec (g + w) =>
            (tapes (words (g + w)) m).length * (roundSize (g + w) m)^r)
          rw [mass_const] at ex
          rw [mass_congr _ inner, Nat.add_comm, ← ex, Nat.pow_succ, ← round_count (g + w) m]
          ac_rfl
        refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left _
          (mass_mono (f := fun key => mass (tapes (words (g + w)) m) (fun _ =>
            if key = soloKey A then 0 else (roundSize (g + w) m)^r)) _
            (fun key => mass_mono _ (fun masks => ?_)))) _)
        · have big : 2^(g + w) * ((tapes (words (g + w)) m).length * (roundSize (g + w) m)^r) =
              (roundSize (g + w) m)^(r+1) := by
            rw [Nat.pow_succ, ← round_count (g + w) m, WC.words_length]
            ac_rfl
          calc 2^(g + w) * (roundSize (g + w) m)^(r+1)
              = 2^(g + w) * (mass (words (g + w)) (fun key =>
                  mass (tapes (words (g + w)) m) (fun _ =>
                    if key = soloKey A then 0 else (roundSize (g + w) m)^r)) +
                  (tapes (words (g + w)) m).length * (roundSize (g + w) m)^r) := by rw [count]
            _ = 2^(g + w) * mass (words (g + w)) (fun key =>
                  mass (tapes (words (g + w)) m) (fun _ =>
                    if key = soloKey A then 0 else (roundSize (g + w) m)^r)) +
                2^(g + w) * ((tapes (words (g + w)) m).length * (roundSize (g + w) m)^r) :=
                Nat.mul_add _ _ _
            _ = 2^(g + w) * mass (words (g + w)) (fun key =>
                  mass (tapes (words (g + w)) m) (fun _ =>
                    if key = soloKey A then 0 else (roundSize (g + w) m)^r)) +
                (roundSize (g + w) m)^(r+1) := by rw [big]
            _ ≤ _ := Nat.le_refl _
        · have ans : KeyGrowth.answer hash A.toSolo k padA padB key masks = true :=
            (solo_answer hash A k padA padB key masks).trans acc
          rw [ite_eq_left ans, solo_bobKey]
          by_cases e : key = soloKey A
          · rw [ite_eq_left e]
            exact Nat.zero_le _
          · rw [ite_eq_right e, ite_eq_right (fun e' => e e'.symm)]
            exact Nat.le_refl _
      · rw [ite_eq_right acc, Nat.mul_zero]
        exact Nat.zero_le _

/-- Comparison of the forgery count of a session with confirmation with the count of the earlier
model. -/
private theorem main_forge (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (k : K) (padA padB : BitVec w),
      2^(g + w) * forgeWC hash ρs plan k padA padB ≤
        2^(g + w) * KeyGrowth.forgeW hash (toOldPlan ρs plan) k padA padB +
          (roundSize (g + w) m)^r := by
  induction plan with
  | done =>
    intro ρs k padA padB
    cases ρs
    rw [forgeWC, Nat.mul_zero]
    exact Nat.zero_le _
  | @round r A next ih =>
    intro ρs k padA padB
    cases ρs with
    | cons ρ ρs =>
      rw [forgeWC, toOldPlan, KeyGrowth.forgeW]
      have pt : ∀ (key : BitVec (g + w)) (masks : Tape (BitVec (g + w)) m),
          2^(g + w) *
            (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
              if AuthRound.bobKey hash (A.toOld ρ) k padA key masks = key then
                if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
                then
                  forgeWC hash ρs
                    (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
                    k (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
                else
                  soloForgeW hash
                    (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
                    k (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
              else (roundSize (g + w) m)^r
            else 0) ≤
          2^(g + w) *
            (if KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true then
              if AuthRound.bobKey hash (A.toOld ρ) k padA key masks = key then
                KeyGrowth.forgeW hash
                  (if aliceOk A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
                    then toOldPlan ρs (next (lift A ρ
                      (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
                    else toOldSolo ρs (next (lift A ρ
                      (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks))))
                  k (padOf key) (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks))
              else (roundSize (g + w) m)^r
            else 0) + (roundSize (g + w) m)^r := by
        intro key masks
        by_cases ans : KeyGrowth.answer hash (A.toOld ρ) k padA padB key masks = true
        · rw [ite_eq_left ans, ite_eq_left ans]
          by_cases same : AuthRound.bobKey hash (A.toOld ρ) k padA key masks = key
          · rw [ite_eq_left same, ite_eq_left same]
            by_cases ok : aliceOk A ρ
                (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) = true
            · rw [ite_eq_left ok, ite_eq_left ok]
              exact ih _ ρs k _ _
            · rw [ite_eq_right ok, ite_eq_right ok]
              exact solo_forge hash _ ρs k _ _
          · rw [ite_eq_right same, ite_eq_right same]
            exact Nat.le_add_right _ _
        · rw [ite_eq_right ans, ite_eq_right ans, Nat.mul_zero]
          exact Nat.zero_le _
      have size : (roundSize (g + w) m)^(r+1) =
          (words (g + w)).length * ((tapes (words (g + w)) m).length *
            (roundSize (g + w) m)^r) := by
        rw [Nat.pow_succ, ← round_count (g + w) m]
        ac_rfl
      rw [size]
      exact sum_affine' (words (g + w)) _ _ _ _ _ (fun key =>
        sum_affine' (tapes (words (g + w)) m) _ _ _ _ _ (fun masks => pt key masks))

/-- Authenticity of the key when the adversary replaces Bob's answer (T5 without the assumption of
honest delivery of the answer). The model is the same as in `confirm_agreed_key_upper`. The share
of variants in which Bob at least once accepted a key different from Alice's key, or a round that
Alice did not send, is at most `2r · (1 / 2^(g+w) + 1 / 2^w) + 1 / 2^(g+w)`: the earlier bound
`KeyGrowth.session_forgery_bound` and an addend for a solo round. In all there are
`coins.length^r · keys.length · 2^w · roundSize^r` variants. -/
theorem confirm_forgery_bound {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share) {r : Nat}
    (plan : CPlan (g + w) c m w r) (incomplete : plan.Incomplete) :
    2^(g + w) * (keys.length * 2^(g + w))^r * forgeSumC keys hash plan ≤
      ((coins c m).length)^r * (2^(g + w) * KeyGrowth.forgeSlack keys share g w m r +
        (keys.length * 2^(g + w))^r * (keys.length * (2^w * (roundSize (g + w) m)^r))) := by
  have point : ∀ ρ : Tape (Coin c m) r,
      2^(g + w) * (keys.length * 2^(g + w))^r *
          (mass keys fun k => mass (words w) fun pad => forgeWC hash ρ plan k pad pad) ≤
        2^(g + w) * KeyGrowth.forgeSlack keys share g w m r +
          (keys.length * 2^(g + w))^r * (keys.length * (2^w * (roundSize (g + w) m)^r)) := by
    intro ρ
    have old := KeyGrowth.session_forgery_bound xu (toOldPlan ρ plan)
      (toOldPlan_incomplete ρ plan incomplete)
    have summed := sum_affine' keys (2^(g + w)) (2^(g + w)) _ _ _ (fun k =>
      sum_affine' (words w) (2^(g + w)) (2^(g + w)) _ _ _ (fun pad =>
        main_forge hash plan ρ k pad pad))
    rw [WC.words_length] at summed
    have scaled := Nat.mul_le_mul_left ((keys.length * 2^(g + w))^r) summed
    have oldS := Nat.mul_le_mul_left (2^(g + w)) old
    unfold KeyGrowth.forgeSum at oldS
    calc 2^(g + w) * (keys.length * 2^(g + w))^r *
          (mass keys fun k => mass (words w) fun pad => forgeWC hash ρ plan k pad pad)
        = (keys.length * 2^(g + w))^r * (2^(g + w) *
          (mass keys fun k => mass (words w) fun pad => forgeWC hash ρ plan k pad pad)) := by
          ac_rfl
      _ ≤ (keys.length * 2^(g + w))^r * (2^(g + w) *
            (mass keys fun k => mass (words w) fun pad =>
              KeyGrowth.forgeW hash (toOldPlan ρ plan) k pad pad) +
            keys.length * (2^w * (roundSize (g + w) m)^r)) := scaled
      _ = 2^(g + w) * ((keys.length * 2^(g + w))^r *
            (mass keys fun k => mass (words w) fun pad =>
              KeyGrowth.forgeW hash (toOldPlan ρ plan) k pad pad)) +
          (keys.length * 2^(g + w))^r * (keys.length * (2^w * (roundSize (g + w) m)^r)) := by
          rw [Nat.mul_add]
          ac_rfl
      _ ≤ _ := Nat.add_le_add_right oldS _
  have s := sum_le_const' (tapes (coins c m) r) _ _ _ point
  rw [WC.tapes_length] at s
  exact s

end Forgery

/-! ## Operation without interference -/

section Honest

variable {K : Type} {g w c m : Nat}

/-- An adversary that only reads the channels `taps` and passes Bob's answer to Alice as it is. -/
def honestAttack {L : Nat} (taps : Tape Bool (m+1)) : CAttack L c m w :=
  ⟨taps, fun _ _ t => (untouched L (m+1), untouched c (m+1), t), fun _ _ _ msg => msg⟩

/-- A strategy for `r` rounds without interference. -/
def honestPlan (L : Nat) (taps : Tape Bool (m+1)) : (r : Nat) → CPlan L c m w r
  | 0 => .done
  | r+1 => .round (honestAttack taps) (fun _ => honestPlan L taps r)

/-- A reading adversary with an incomplete set of channels is an admissible strategy: the
conditions of the theorems of this file are non-empty. -/
theorem honestPlan_incomplete {L : Nat} (taps : Tape Bool (m+1)) (closed : tapped taps ≤ m) :
    ∀ r : Nat, (honestPlan (c := c) (w := w) L taps r).Incomplete
  | 0 => trivial
  | r+1 => ⟨closed, fun _ => honestPlan_incomplete taps closed r⟩

/-- A round without interference: Bob assembles Alice's key and accepts the round, his answer
equals Alice's string, and she continues. Holds for any randomness. -/
theorem honest_round (hash : K → BitVec (g + w) → BitVec w) (taps : Tape Bool (m+1))
    (ρ : Coin c m) (k : K) (pad : BitVec w) (key : BitVec (g + w))
    (masks : Tape (BitVec (g + w)) m) :
    KeyGrowth.answer hash ((honestAttack taps).toOld ρ) k pad pad key masks = true ∧
    AuthRound.bobKey hash ((honestAttack taps).toOld ρ) k pad key masks = key ∧
    aliceOk (honestAttack taps) ρ
      (KeyGrowth.sessView hash ((honestAttack taps).toOld ρ) k pad pad key masks) = true := by
  have h := AuthRound.honest_round hash taps k pad key masks
  have ans : KeyGrowth.answer hash ((honestAttack (c := c) taps).toOld ρ) k pad pad key masks =
      true := h.2
  have bk : AuthRound.bobKey hash ((honestAttack (c := c) taps).toOld ρ) k pad key masks =
      key := h.1
  refine ⟨ans, bk, ?_⟩
  have e : echo (honestAttack (L := g + w) (w := w) taps) ρ (observe taps (split key masks))
      (tag (hash k) pad key) = ρ.1 :=
    (AuthRound.honest_round (K := Unit) (fun _ _ => (0 : BitVec 0)) taps () 0 ρ.1 ρ.2).1
  show decide ((if KeyGrowth.answer hash ((honestAttack (c := c) taps).toOld ρ) k pad pad key
    masks = true then some (echo (honestAttack (L := g + w) (w := w) taps) ρ
      (observe taps (split key masks)) (tag (hash k) pad key)) else none) = some ρ.1) = true
  rw [ite_eq_left ans, e]
  exact decide_eq_true rfl

/-- A session without interference. For any randomness of the confirmations, hash key, shared
initial mask and Alice's private randomness, all `r` rounds are accepted by both parties and
their outputs coincide. The count counts the variants in which the outputs of the parties are equal
and there are exactly `n` of them. -/
theorem honest_session (hash : K → BitVec (g + w) → BitVec w) (taps : Tape Bool (m+1))
    (n : Nat) :
    ∀ (r : Nat) (ρ : Tape (Coin c m) r) (hN : List (CView (g + w) c m w))
      (o : List (BitVec g)) (k : K) (pad : BitVec w),
      pairWC hash (fun _ a b => decide (a = b) && decide (a.length = n)) ρ
        (honestPlan (g + w) taps r) hN o o k pad pad =
        if o.length + r = n then (roundSize (g + w) m)^r else 0 := by
  intro r
  induction r with
  | zero =>
    intro ρ hN o k pad
    cases ρ
    simp [honestPlan, pairWC]
  | succ r ih =>
    intro ρ hN o k pad
    cases ρ with
    | cons ρ ρs =>
      rw [honestPlan, pairWC]
      refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ =>
          if o.length + (r + 1) = n then (roundSize (g + w) m)^r else 0)) _
        (fun key => mass_congr
          (g := fun _ => if o.length + (r + 1) = n then (roundSize (g + w) m)^r else 0) _
          (fun masks => ?_))) ?_
      · obtain ⟨ans, bk, ok⟩ := honest_round hash taps ρ k pad key masks
        rw [ite_eq_left ans, ite_eq_left ok, bk, ih]
        have len : (outOf key :: o).length + r = o.length + (r + 1) := by
          simp only [List.length_cons]
          omega
        rw [len]
      · rw [mass_const, mass_const, ← Nat.mul_assoc, round_count]
        split
        · rw [Nat.pow_succ, Nat.mul_comm]
        · rw [Nat.mul_zero]

/-- In a session without interference Alice never continues after a rejection by Bob: there are no
rejections. -/
theorem honest_no_false_ack (hash : K → BitVec (g + w) → BitVec w) (taps : Tape Bool (m+1)) :
    ∀ (r : Nat) (ρ : Tape (Coin c m) r) (k : K) (pad : BitVec w),
      falseAckW hash ρ (honestPlan (g + w) taps r) k pad pad = 0 := by
  intro r
  induction r with
  | zero =>
    intro ρ k pad
    cases ρ
    rfl
  | succ r ih =>
    intro ρ k pad
    cases ρ with
    | cons ρ ρs =>
      rw [honestPlan, falseAckW]
      refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
        (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
      · obtain ⟨ans, bk, ok⟩ := honest_round hash taps ρ k pad key masks
        rw [ite_eq_left ans, ite_eq_left ok, bk]
        exact ih ρs k (padOf key)
      · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

end Honest


/-! ## The keys of the parties do not diverge -/

section Sync

variable {K : Type} {g w c m : Nat}

/-- "All pieces of Alice's key are present at Bob, in the same places": the last `|aN|` outputs of
Bob coincide with Alice's outputs. The lists go from the last round to the first, so this means:
the outputs of the first rounds are common to the parties, and Bob's extra outputs, if there are
any, belong to later rounds. -/
def within (aN bN : List (BitVec g)) : Bool :=
  decide (bN.drop (bN.length - aN.length) = aN)

private theorem within_append (E aN : List (BitVec g)) : within aN (E ++ aN) = true := by
  unfold within
  have e : (E ++ aN).length - aN.length = E.length := by
    rw [List.length_append]
    omega
  rw [e, List.drop_left]
  exact decide_eq_true rfl

private theorem solo_within (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN E : List (BitVec g))
      (k : K) (padB : BitVec w),
      soloIdealW hash (fun _ a b => !within a b) ρs plan hN aN (E ++ aN) k padB = 0 := by
  induction plan with
  | done =>
    intro ρs hN aN E k padB
    cases ρs
    simp [soloIdealW, within_append]
  | @round r A next ih =>
    intro ρs hN aN E k padB
    cases ρs with
    | cons ρ ρs =>
      rw [soloIdealW]
      split
      · have z : ∀ u : BitVec g,
            soloIdealW hash (fun _ a b => !within a b) ρs (next (soloView A true))
              (soloView A true :: hN) aN (u :: (E ++ aN)) k (padOf (soloKey A)) = 0 :=
          fun u => ih _ ρs _ aN (u :: E) k _
        rw [mass_congr _ z, mass_const, Nat.mul_zero, Nat.mul_zero]
      · simp [within_append]

private theorem main_within (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (o : List (BitVec g))
      (k : K) (padA padB : BitVec w),
      idealWC hash (fun _ a b => !within a b) ρs plan hN o o k padA padB = 0 := by
  induction plan with
  | done =>
    intro ρs hN o k padA padB
    cases ρs
    have e : within o o = true := within_append [] o
    simp [idealWC, e]
  | @round r A next ih =>
    intro ρs hN o k padA padB
    cases ρs with
    | cons ρ ρs =>
      rw [idealWC]
      refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
        (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
      · split
        · split
          · have z : ∀ u : BitVec g,
                idealWC hash (fun _ a b => !within a b) ρs
                  (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
                  (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN)
                  (u :: o) (u :: o) k (padOf key)
                  (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) = 0 :=
              fun u => ih _ ρs _ (u :: o) k _ _
            rw [mass_congr _ z, mass_const, Nat.mul_zero]
          · have z : ∀ u : BitVec g,
                soloIdealW hash (fun _ a b => !within a b) ρs
                  (next (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks)))
                  (lift A ρ (KeyGrowth.sessView hash (A.toOld ρ) k padA padB key masks) :: hN)
                  o (u :: o) k
                  (padOf (AuthRound.bobKey hash (A.toOld ρ) k padA key masks)) = 0 :=
              fun u => solo_within hash _ ρs _ o [u] k _
            rw [mass_congr _ z, mass_const, Nat.mul_zero]
        · have e : within o o = true := within_append [] o
          simp [e]
      · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- The keys of the parties do not diverge when the adversary replaces Bob's answer. The model is
the same as in `confirm_agreed_key_upper`. The share of variants in which Alice has a key piece
that Bob does not have in the same place is at most `agreedSlack`, that is
`6r · (1 / 2^(g+w) + 1 / 2^w)`. The count stops if Alice continued after a rejection by Bob; the
share of such variants is at most `1 / 2^c` by `false_ack_sum_bound`. Bob may end up with an extra
piece: the adversary can always stop Alice earlier (`demoCut_counts`). -/
theorem key_sync_bound {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share) {r : Nat}
    (plan : CPlan (g + w) c m w r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(g + w))^r * (2^g)^r *
        pairSumC keys hash (fun _ a b => !within a b) plan ≤
      ((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r := by
  have h := confirm_agreed_key_upper xu
    (fun (_ : List (CView (g + w) c m w)) a b => !within a b) plan incomplete
  have z : idealSumC keys hash
      (fun (_ : List (CView (g + w) c m w)) a b => !within a b) plan = 0 := by
    unfold idealSumC
    rw [mass_congr _ (fun ρ => mass_congr _ (fun k => mass_congr _ (fun pad =>
      main_within hash plan ρ [] [] k pad pad)))]
    simp [mass_const]
  rw [z, Nat.mul_zero, Nat.zero_add] at h
  exact h

/-- The count of false confirmations for uniform randomness of the confirmations, hash key and
initial mask. -/
def falseAckSumC (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) : Nat :=
  mass (tapes (coins c m) r) fun ρ => mass keys fun k => mass (words w) fun pad =>
    falseAckW hash ρ plan k pad pad

/-- Authenticity of Bob's answer summed over the hash key and the initial mask: the share of
variants in which Alice at least once continued after a round rejected by Bob is at most
`1 / 2^c`. The conditions are the same as in `false_ack_bound`. -/
theorem false_ack_sum_bound (keys : List K) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) (incomplete : plan.Incomplete) :
    2^c * falseAckSumC keys hash plan ≤
      keys.length * (2^w * ((coins c m).length * roundSize (g + w) m)^r) := by
  have per : ∀ (k : K) (pad : BitVec w),
      2^c * mass (tapes (coins c m) r) (fun ρ => falseAckW hash ρ plan k pad pad) ≤
        ((coins c m).length * roundSize (g + w) m)^r :=
    fun k pad => false_ack_bound hash plan incomplete k pad pad
  have summed : 2^c * mass keys (fun k => mass (words w) (fun pad =>
        mass (tapes (coins c m) r) (fun ρ => falseAckW hash ρ plan k pad pad))) ≤
      keys.length * ((words w).length * ((coins c m).length * roundSize (g + w) m)^r) := by
    rw [← mass_scale_left, ← mass_const keys]
    apply mass_mono
    intro k
    rw [← mass_scale_left, ← mass_const (words w)]
    exact mass_mono _ (fun pad => per k pad)
  rw [WC.words_length] at summed
  have e : falseAckSumC keys hash plan = mass keys (fun k => mass (words w) (fun pad =>
      mass (tapes (coins c m) r) (fun ρ => falseAckW hash ρ plan k pad pad))) :=
    (swap_coins keys (words w) (tapes (coins c m) r)
      (fun ρ k pad => falseAckW hash ρ plan k pad pad)).symm
  rw [e]
  exact summed

end Sync


/-! ## Accounting of the spending and the matrix hash -/

/-- Accounting of the spending of the confirmation (T8), three equalities about sizes. The
randomness of the confirmation per round is a string and `m` masks, `(m+1)·c` bits. Together with
the key and its masks, Alice spends `(m+1)·(g+w+c)` bits of randomness per round; as many bits go
over the channels. Bob's answer is a string of `c` bits or a rejection: `2^c + 1` values instead of
two. The confirmation does not spend the shared secret and does not reduce the output of the
round. -/
theorem confirm_accounting (g w c m : Nat) :
    (coins c m).length = 2^((m + 1) * c) ∧
    roundSize (g + w) m * (coins c m).length = 2^((m + 1) * ((g + w) + c)) ∧
    (words c).length + 1 = 2^c + 1 := by
  have e1 : (coins c m).length = 2^((m + 1) * c) := by
    rw [coins_length, ← Nat.pow_succ', ← Nat.pow_mul, Nat.mul_comm]
  refine ⟨e1, ?_, ?_⟩
  · rw [e1, (KeyGrowth.growth_accounting g w m 0).1, ← Nat.pow_add, ← Nat.mul_add]
  · rw [WC.words_length]

/-- A session with confirmation and the matrix hash: the output is `g` bits, the tag `w + 1` bits,
the confirmation string `c` bits; the adversary replaces Bob's answer arbitrarily and in each round
reads not all channels. Four statements: a false confirmation occurs at most with probability
`1 / 2^c`; the keys of the parties are indistinguishable from an ideal shared key in both
directions with tolerance `agreedSlack`; Bob accepts what Alice did not send at most with the
earlier bound plus `1 / 2^(g+w+1)`. -/
theorem matrix_confirm {g w c m r : Nat} (plan : CPlan (g + (w+1)) c m (w+1) r)
    (incomplete : plan.Incomplete)
    (T : List (CView (g + (w+1)) c m (w+1)) → List (BitVec g) → List (BitVec g) → Bool) :
    (∀ (k : Tape (BitVec (w+1)) (g + (w+1))) (padA padB : BitVec (w+1)),
      2^c * mass (tapes (coins c m) r) (fun ρ => falseAckW bitHash ρ plan k padA padB) ≤
        ((coins c m).length * roundSize (g + (w+1)) m)^r) ∧
    ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r * (2^g)^r *
        pairSumC (WC.matrixKeys (w+1) (g + (w+1))) bitHash T plan ≤
      ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r *
          idealSumC (WC.matrixKeys (w+1) (g + (w+1))) bitHash T plan +
        ((coins c m).length)^r *
          KeyUse.agreedSlack (WC.matrixKeys (w+1) (g + (w+1))) ((2^(w+1))^(g + w)) g (w+1) m r ∧
    ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r *
        idealSumC (WC.matrixKeys (w+1) (g + (w+1))) bitHash T plan ≤
      ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r * (2^g)^r *
          pairSumC (WC.matrixKeys (w+1) (g + (w+1))) bitHash T plan +
        ((coins c m).length)^r *
          KeyUse.agreedSlack (WC.matrixKeys (w+1) (g + (w+1))) ((2^(w+1))^(g + w)) g (w+1) m r ∧
    2^(g + (w+1)) * ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r *
        forgeSumC (WC.matrixKeys (w+1) (g + (w+1))) bitHash plan ≤
      ((coins c m).length)^r * (2^(g + (w+1)) *
          KeyGrowth.forgeSlack (WC.matrixKeys (w+1) (g + (w+1))) ((2^(w+1))^(g + w)) g (w+1) m r +
        ((WC.matrixKeys (w+1) (g + (w+1))).length * 2^(g + (w+1)))^r *
          ((WC.matrixKeys (w+1) (g + (w+1))).length *
            (2^(w+1) * (roundSize (g + (w+1)) m)^r))) :=
  ⟨false_ack_bound bitHash plan incomplete,
    confirm_agreed_key_upper (matrix_exact_xu (w+1) (g + w)) T plan incomplete,
    confirm_agreed_key_lower (matrix_exact_xu (w+1) (g + w)) T plan incomplete,
    confirm_forgery_bound (matrix_exact_xu (w+1) (g + w)) plan incomplete⟩

/-! ## A broker only at the start, and a replaced answer -/

section Boot

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {g w c m : Nat}

private theorem pairWC_le (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Tape (Coin c m) r) (plan : CPlan (g + w) c m w r) (k : K) (padA padB : BitVec w) :
    pairWC hash T ρ plan [] [] [] k padA padB ≤ (roundSize (g + w) m)^r := by
  rw [pairWC_eq_old]
  exact Nat.le.intro (KeyUse.pairW_compl hash (oldTest T ρ plan) (toOldPlan ρ plan) [] [] []
    k padA padB)

/-- The keys of the parties and an ideal shared key when the initial secret is obtained through a
broker (`Bootstrap.lean`) and in the growth session the adversary replaces Bob's answer: an
upper bound. The model: `PD.session_secrecy` for the initial session, then
`confirm_agreed_key_upper` without the broker. On the left are the variants in which the
initial session went through, the secrets of the parties coincided, and the check fired. The
tolerance is the same as for a ready shared secret. -/
theorem boot_confirm_agreed_key_upper (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share : Nat} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan (g + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (T : List (PD.View KH g₀ w₀ m₀) → List (CView (g + w) c m w) → List (BitVec g) →
      List (BitVec g) → Bool) :
    (keys.length * 2^(g + w))^r * (2^g)^r *
        ((2^g₀)^r₀ * Boot.bootW keys₀ hash₀ dec
          (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) plan₀) ≤
      (keys.length * 2^(g + w))^r *
          Boot.bootIdeal keys₀ hash₀ dec
            (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
              idealWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) plan₀ +
        dkeys.length * (((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r) *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_transfer keys₀ hash₀ lin plan₀ incomplete₀ fair _ _ _ _ _ (fun hist => by
    have k1 : Boot.seedSum dkeys keys w (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
          pairWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) =
        dkeys.length * pairSumC keys hash (T hist) (plan hist) :=
      (Boot.seedSum_const dkeys keys _).trans (congrArg (dkeys.length * ·) (swap_coins _ _ _ _))
    have k2 : Boot.seedSum dkeys keys w (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
          idealWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) =
        dkeys.length * idealSumC keys hash (T hist) (plan hist) :=
      (Boot.seedSum_const dkeys keys _).trans (congrArg (dkeys.length * ·) (swap_coins _ _ _ _))
    have b := confirm_agreed_key_upper xu (T hist) (plan hist) (incomplete hist)
    show (keys.length * 2^(g + w))^r * (2^g)^r * Boot.seedSum dkeys keys w
          (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) ≤
        (keys.length * 2^(g + w))^r * Boot.seedSum dkeys keys w
          (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            idealWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) +
          dkeys.length * (((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r)
    rw [k1, k2, Nat.mul_left_comm, Nat.mul_left_comm ((keys.length * 2^(g + w))^r),
      ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ b)

/-- The same in the opposite direction. Added are the variants in which Bob in the initial session
accepted a foreign output; their share is at most `r₀ / 2^w₀`. -/
theorem boot_confirm_agreed_key_lower (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share : Nat} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan (g + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (T : List (PD.View KH g₀ w₀ m₀) → List (CView (g + w) c m w) → List (BitVec g) →
      List (BitVec g) → Bool) :
    (keys.length * 2^(g + w))^r *
        Boot.bootIdeal keys₀ hash₀ dec
          (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            idealWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) plan₀ ≤
      (keys.length * 2^(g + w))^r * (2^g)^r *
          ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
            (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) plan₀ +
            ((coins c m).length)^r * (roundSize (g + w) m)^r * PD.forgeW keys₀ hash₀ plan₀)) +
        dkeys.length * (((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r) *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_lower keys₀ hash₀ lin plan₀ incomplete₀ fair _ _ _ _ _
    (((coins c m).length)^r * (roundSize (g + w) m)^r)
    (fun hist _ k pad => by
      have h := mass_mono (tapes (coins c m) r) (fun ρ =>
        pairWC_le hash (T hist) ρ (plan hist) k pad pad)
      rw [mass_const, WC.tapes_length] at h
      exact h)
    (fun hist => by
      have k1 : Boot.seedSum dkeys keys w (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) =
          dkeys.length * pairSumC keys hash (T hist) (plan hist) :=
        (Boot.seedSum_const dkeys keys _).trans
          (congrArg (dkeys.length * ·) (swap_coins _ _ _ _))
      have k2 : Boot.seedSum dkeys keys w (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            idealWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) =
          dkeys.length * idealSumC keys hash (T hist) (plan hist) :=
        (Boot.seedSum_const dkeys keys _).trans
          (congrArg (dkeys.length * ·) (swap_coins _ _ _ _))
      have b := confirm_agreed_key_lower xu (T hist) (plan hist) (incomplete hist)
      show (keys.length * 2^(g + w))^r * Boot.seedSum dkeys keys w
            (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
              idealWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) ≤
          (keys.length * 2^(g + w))^r * (2^g)^r * Boot.seedSum dkeys keys w
            (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC hash (T hist) ρ (plan hist) [] [] [] k pad pad)) +
            dkeys.length * (((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r)
      rw [k1, k2, Nat.mul_left_comm,
        Nat.mul_left_comm ((keys.length * 2^(g + w))^r * (2^g)^r), ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ b)

/-- Authenticity of Bob's answer when the initial secret is obtained through a broker. The
share of variants in which the initial session went through, the secrets of the parties coincided,
and Alice continued the growth session after a round rejected by Bob is at most `1 / 2^c`. Of the
hashes and of the parsing of the secret only what `Boot.bootstrap_transfer` requires is needed
here. -/
theorem boot_false_ack_bound (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan (g + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete) :
    2^c * ((2^g₀)^r₀ * Boot.bootW keys₀ hash₀ dec
        (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
          falseAckW hash ρ (plan hist) k pad pad)) plan₀) ≤
      dkeys.length * (keys.length * (2^w * ((coins c m).length * roundSize (g + w) m)^r)) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ := by
  have h := Boot.bootstrap_transfer keys₀ hash₀ lin plan₀ incomplete₀ fair
    (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
      falseAckW hash ρ (plan hist) k pad pad)) (fun _ _ _ _ => 0) (2^c) 0
    (dkeys.length * (keys.length * (2^w * ((coins c m).length * roundSize (g + w) m)^r)))
    (fun hist => by
      have per : ∀ (k : K) (pad : BitVec w),
          2^c * mass (tapes (coins c m) r) (fun ρ => falseAckW hash ρ (plan hist) k pad pad) ≤
            ((coins c m).length * roundSize (g + w) m)^r :=
        fun k pad => false_ack_bound hash (plan hist) (incomplete hist) k pad pad
      have summed : 2^c * mass keys (fun k => mass (words w) (fun pad =>
            mass (tapes (coins c m) r) (fun ρ => falseAckW hash ρ (plan hist) k pad pad))) ≤
          keys.length * ((words w).length * ((coins c m).length * roundSize (g + w) m)^r) := by
        rw [← mass_scale_left, ← mass_const keys]
        apply mass_mono
        intro k
        rw [← mass_scale_left, ← mass_const (words w)]
        exact mass_mono _ (fun pad => per k pad)
      rw [WC.words_length] at summed
      show 2^c * Boot.seedSum dkeys keys w (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            falseAckW hash ρ (plan hist) k pad pad)) ≤
          0 * Boot.seedSum dkeys keys w (fun _ _ _ => 0) +
            dkeys.length * (keys.length * (2^w * ((coins c m).length * roundSize (g + w) m)^r))
      rw [Boot.seedSum_const, Nat.zero_mul, Nat.zero_add, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ summed)
  rw [Nat.zero_mul, Nat.zero_add] at h
  exact h

/-- Authenticity of the key in the whole work: the broker only at the start, Bob's answer in
the growth session under the adversary's control (T12 and T13 for T5). The model:
`PD.session_secrecy` and `PD.session_forgery_bound` for the initial session, then
`confirm_forgery_bound` without the broker; the adversary chooses the strategy in the growth
session by the whole history of the initial session. The bad outcome: in the initial session Bob
accepted a foreign output, whatever happens next, or the secrets of the parties coincided and Bob
in the growth session at least once accepted a key different from Alice's key, or a round that she
did not send. The share of such variants is at most
`2r · (1 / 2^(g+w) + 1 / 2^w) + 1 / 2^(g+w) + r₀ · share₀ / keys₀.length`: to the bound
`confirm_forgery_bound` is added only the forgery bound of the initial session, that is,
`r₀ / 2^w₀`. In all there are `roundCount^r₀ · coins.length^r · roundSize^r` variants. -/
theorem boot_confirm_forgery_bound (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share : Nat} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan (g + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete) :
    keys₀.length * (2^(g + w) * (keys.length * 2^(g + w))^r *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            forgeWC hash ρ (plan hist) k pad pad)) plan₀ +
          ((coins c m).length)^r * (roundSize (g + w) m)^r * PD.forgeW keys₀ hash₀ plan₀))) ≤
      (keys₀.length * (dkeys.length * (((coins c m).length)^r *
            (2^(g + w) * KeyGrowth.forgeSlack keys share g w m r +
              (keys.length * 2^(g + w))^r * (keys.length * (2^w * (roundSize (g + w) m)^r))))) +
        2^(g + w) * (keys.length * 2^(g + w))^r *
          ((2^g₀)^r₀ * (((coins c m).length)^r * (roundSize (g + w) m)^r * (r₀ * share₀)))) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_total keys₀ hash₀ lin plan₀ incomplete₀ xu₀ fair
    (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
      forgeWC hash ρ (plan hist) k pad pad))
    (2^(g + w) * (keys.length * 2^(g + w))^r) _
    (((coins c m).length)^r * (roundSize (g + w) m)^r)
    (fun hist => by
      have k1 : Boot.seedSum dkeys keys w (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            forgeWC hash ρ (plan hist) k pad pad)) =
          dkeys.length * forgeSumC keys hash (plan hist) :=
        (Boot.seedSum_const dkeys keys _).trans
          (congrArg (dkeys.length * ·) (swap_coins _ _ _ _))
      have b := confirm_forgery_bound xu (plan hist) (incomplete hist)
      show 2^(g + w) * (keys.length * 2^(g + w))^r * Boot.seedSum dkeys keys w
            (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
              forgeWC hash ρ (plan hist) k pad pad)) ≤
          dkeys.length * (((coins c m).length)^r *
            (2^(g + w) * KeyGrowth.forgeSlack keys share g w m r +
              (keys.length * 2^(g + w))^r * (keys.length * (2^w * (roundSize (g + w) m)^r))))
      rw [k1, Nat.mul_left_comm (2^(g + w) * (keys.length * 2^(g + w))^r) dkeys.length _]
      exact Nat.mul_le_mul_left _ b)

/-- The keys of the parties do not diverge in the whole work: the broker only at the start,
Bob's answer under the adversary's control. The model is the same as in
`boot_confirm_agreed_key_upper`. The share of variants in which the initial session went through,
the secrets of the parties coincided, and Alice has a key piece that Bob does not have in the same
place is at most `agreedSlack`, that is `6r · (1 / 2^(g+w) + 1 / 2^w)`: the same as for a ready
shared secret (`key_sync_bound`). The count stops if Alice continued after a rejection by Bob; the
share of such variants is at most `1 / 2^c` by `boot_false_ack_bound`. -/
theorem boot_key_sync_bound (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share : Nat} {hash : K → BitVec (g + w) → BitVec w}
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan (g + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete) :
    (keys.length * 2^(g + w))^r * (2^g)^r *
        ((2^g₀)^r₀ * Boot.bootW keys₀ hash₀ dec
          (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash (fun _ a b => !within a b) ρ (plan hist) [] [] [] k pad pad)) plan₀) ≤
      dkeys.length * (((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ := by
  have h := Boot.bootstrap_transfer keys₀ hash₀ lin plan₀ incomplete₀ fair
    (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
      pairWC hash (fun _ a b => !within a b) ρ (plan hist) [] [] [] k pad pad))
    (fun _ _ _ _ => 0) ((keys.length * 2^(g + w))^r * (2^g)^r) 0
    (dkeys.length * (((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r))
    (fun hist => by
      have k1 : Boot.seedSum dkeys keys w (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash (fun _ a b => !within a b) ρ (plan hist) [] [] [] k pad pad)) =
          dkeys.length * pairSumC keys hash (fun _ a b => !within a b) (plan hist) :=
        (Boot.seedSum_const dkeys keys _).trans
          (congrArg (dkeys.length * ·) (swap_coins _ _ _ _))
      have b := key_sync_bound xu (plan hist) (incomplete hist)
      show (keys.length * 2^(g + w))^r * (2^g)^r * Boot.seedSum dkeys keys w
            (fun _ k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC hash (fun _ a b => !within a b) ρ (plan hist) [] [] [] k pad pad)) ≤
          0 * Boot.seedSum dkeys keys w (fun _ _ _ => 0) +
            dkeys.length * (((coins c m).length)^r * KeyUse.agreedSlack keys share g w m r)
      rw [k1, Nat.zero_mul, Nat.zero_add,
        Nat.mul_left_comm ((keys.length * 2^(g + w))^r * (2^g)^r) dkeys.length _]
      exact Nat.mul_le_mul_left _ b)
  rw [Nat.zero_mul, Nat.zero_add] at h
  exact h

end Boot

/-! ## Limits of the assumptions, and examples -/

/-- An attack for the examples: one closed channel, output of 1 bit, tag of 1 bit. The tag is
spoiled, so Bob always rejects the round; the adversary gives Alice the guess `0`. -/
def demoGarble (c : Nat) : CAttack (1 + 1) c 0 1 :=
  ⟨.cons false .nil, fun _ _ t => (untouched (1 + 1) 1, untouched c 1, t ^^^ 1),
    fun _ _ _ _ => some 0⟩

/-- Without a confirmation string (`c = 0`) Bob's answer is not protected by anything: in all 32
variants Bob rejected the round and Alice continued. With one bit of confirmation (`c = 1`) the
guess passes in 32 variants out of 64: the bound `false_ack_bound` is attained. -/
theorem demoGarble_counts :
    mass (tapes (coins 0 0) 1) (fun ρ => mass (WC.matrixKeys 1 (1 + 1)) (fun k =>
      mass (words 1) (fun pad =>
        falseAckW bitHash ρ (CPlan.round (demoGarble 0) (fun _ => CPlan.done)) k pad pad))) = 32 ∧
    (coins 0 0).length * (WC.matrixKeys 1 (1 + 1)).length * 2^1 * roundSize (1 + 1) 0 = 32 ∧
    mass (tapes (coins 1 0) 1) (fun ρ => mass (WC.matrixKeys 1 (1 + 1)) (fun k =>
      mass (words 1) (fun pad =>
        falseAckW bitHash ρ (CPlan.round (demoGarble 1) (fun _ => CPlan.done)) k pad pad))) = 32 ∧
    (coins 1 0).length * (WC.matrixKeys 1 (1 + 1)).length * 2^1 * roundSize (1 + 1) 0 = 64 := by
  decide

/-- An attack for the example: the adversary reads the single channel, spoils the tag, and gives
Alice the confirmation string that it saw. -/
def demoRead : CAttack (1 + 1) 1 0 1 :=
  ⟨.cons true .nil, fun _ _ t => (untouched (1 + 1) 1, untouched 1 1, t ^^^ 1),
    fun _ cobs _ _ => match cobs with
      | .cons x .nil => x⟩

/-- The condition "the adversary reads not all channels" in `false_ack_bound` cannot be lifted. If
it reads the single channel, the confirmation string is known to it: Alice continues after a
rejection by Bob in all 64 variants, and the inequality `2 · 64 ≤ 64` is false. -/
theorem demoRead_counts :
    mass (tapes (coins 1 0) 1) (fun ρ => mass (WC.matrixKeys 1 (1 + 1)) (fun k =>
      mass (words 1) (fun pad =>
        falseAckW bitHash ρ (CPlan.round demoRead (fun _ => CPlan.done)) k pad pad))) = 64 ∧
    (coins 1 0).length * (WC.matrixKeys 1 (1 + 1)).length * 2^1 * roundSize (1 + 1) 0 = 64 := by
  decide

/-- An attack for the example: everything is delivered honestly, but Bob's answer does not reach
Alice. -/
def demoCut : CAttack (1 + 1) 1 0 1 :=
  ⟨.cons false .nil, fun _ _ t => (untouched (1 + 1) 1, untouched 1 1, t), fun _ _ _ _ => none⟩

/-- The adversary can always stop Alice, and no confirmation prevents this. With `demoCut` in all 64
variants Bob accepted the round and received an output, while Alice stopped without an output: Bob
has one more key piece. -/
theorem demoCut_counts :
    pairSumC (WC.matrixKeys 1 (1 + 1)) bitHash
      (fun _ a b => decide (a.length = 0) && decide (b.length = 1))
      (CPlan.round demoCut (fun _ => CPlan.done)) = 64 ∧
    (coins 1 0).length * (WC.matrixKeys 1 (1 + 1)).length * 2^1 * roundSize (1 + 1) 0 = 64 := by
  decide


end Confirm
