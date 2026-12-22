import BCRun.Final.Fits
import Fixture.NSim

set_option autoImplicit false

/-!
The fixed client stays inside the numbers of `Fits`.

`client_boot`: the pair of the fixed client is provisioned with numbers that Python accepts. `client_fits`: at each command that the
client issues, for every admissible number of epochs (`Adm n`), every seed of 2272 bytes and every tape, `Fits` holds. Its only premise
at a command is `Still`: no store waits under a staging name. Undisturbed histories give it; it is not proved here.

The proof reads the numbers off the snapshots of `Fixture` (`ES0` to `ES23`, `ESL21` to `ESL23`). `Calm` says what the numbers of a
snapshot are, each operation of the client keeps it (`Calm.started` to `Calm.offered`), and `Calm.fits` gives `Fits`. The change
count of a store grows by at most 17 in one epoch and starts at 1 or 2, so nothing has to be added up over the epochs.
`epoch_along` and `last_along` follow the 23 commands of one epoch as `epochR` and `epochL` do.
-/

namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Store Handle Command Process Bytes Shown Env Crypto Device)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
namespace Final

/-- The numbers of a store of the fixed client in the epoch `d`, with a change count of at most `μ`. -/
structure StoreAt (cap d μ : Nat) (s : Store) : Prop where
  label : s.dev.label = 24 + d
  depth : s.dev.depth = d
  starts : s.dev.startCap = 20
  cap : s.dev.sessionCap = cap
  checks : s.dev.checkCap = 24
  answers : s.dev.answerCap = 24
  mark : s.mark ≤ μ
  gen : s.generation ≤ 2
  old : ∀ o, s.dev.opening = some o → o.old ≤ 24 + d

/-- The numbers of an open endpoint of the fixed client. -/
structure HandleAt (cap d μ : Nat) (h : Handle) : Prop where
  label : h.label = 24 + d
  depth : h.depth = d
  starts : h.startCap = 20
  cap : h.sessionCap = cap
  mark : h.mark ≤ μ

/-- A snapshot of the epoch `e` with an open controller: the numbers of all its stores and handles. -/
structure Calm (cap e μ : Nat) (s : Host.Fix.Snap) : Prop where
  ctl : ∃ c, s.ctl = some c ∧ c.a = ⟨.alice, e⟩ ∧ c.b = ⟨.bob, e⟩ ∧ c.depth = e
  a : ∃ x, s.a = some x ∧ StoreAt cap e μ x
  b : ∃ x, s.b = some x ∧ StoreAt cap e μ x
  ha : HandleAt cap e μ s.ha
  hb : HandleAt cap e μ s.hb
  a' : ∀ x, s.a' = some x → StoreAt cap (e + 1) μ x
  b' : ∀ x, s.b' = some x → StoreAt cap (e + 1) μ x
  ga' : s.ga' = none
  gb' : s.gb' = none
  next : s.a' ≠ none ∨ s.b' ≠ none → e + 1 < cap

theorem StoreAt.mono {cap d μ ν : Nat} {s : Store} (h : StoreAt cap d μ s) (k : μ ≤ ν) : StoreAt cap d ν s :=
  { h with mark := Nat.le_trans h.mark k }
theorem HandleAt.mono {cap d μ ν : Nat} {s : Handle} (h : HandleAt cap d μ s) (k : μ ≤ ν) : HandleAt cap d ν s :=
  { h with mark := Nat.le_trans h.mark k }
theorem StoreAt.handle {cap d μ : Nat} {s : Store} (h : StoreAt cap d μ s) (l) : HandleAt cap d μ (handleOf s l) :=
  ⟨h.label, h.depth, h.starts, h.cap, h.mark⟩

theorem StoreAt.fits {cap d μ : Nat} {s : Store} (h : StoreAt cap d μ s) (k : d < cap) (l : 21 * cap + 2 < 2^63) (m : μ ≤ 80) :
    StoreFits s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨by rw [h1, h2, h3, h4]; unfold Host.Allot; omega, by omega, by omega, by omega, by omega, ?_⟩
  unfold Each
  split
  · have := h9 _ (by assumption); omega
  · trivial
theorem HandleAt.fits {cap d μ : Nat} {h : Handle} (k : HandleAt cap d μ h) (l : d < cap) (n : 21 * cap + 2 < 2^63) (m : μ ≤ 80) :
    HandleFits h := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := k
  exact ⟨by rw [h1, h2, h3, h4]; unfold Host.Allot; omega, by omega⟩

/-- At a snapshot with an open controller the numbers fit for every command but a new opening. -/
theorem Calm.fits {cap e μ : Nat} {s : Host.Fix.Snap} {p : Process} (h : Calm cap e μ s) (d : Desc e s p)
    (sa : p.world.staged ⟨.alice, e⟩ = none) (sb : p.world.staged ⟨.bob, e⟩ = none) (he : e < cap)
    (hn : 21 * cap + 2 < 2^63) (hm : μ ≤ 80)
    (c : Command) (nc : ∀ v, c ≠ .construct v) : Fits p c := by
  obtain ⟨dl, dp, ds, dc, da, db, daa, dab, dha, dhb, da', db', -, -, dga, dgb, -, -, -, -⟩ := d
  obtain ⟨k, hk, ka, kb, kd⟩ := h.ctl
  have hc := dc k hk
  obtain ⟨x, hx, xa⟩ := h.a
  obtain ⟨y, hy, yb⟩ := h.b
  have S1 : Steps p.world := by
    refine ⟨by rw [hc, kd]; omega, ?_, ?_⟩
    · rw [hc, ka, dha]; exact h.ha.fits he hn hm
    · rw [hc, kb, dhb]; exact h.hb.fits he hn hm
  have S2 : (PlaceFits p.world p.world.ctl.a ∧ PlaceFits p.world p.world.ctl.b) ∧
      PlaceFits p.world p.world.ctl.a.next ∧ PlaceFits p.world p.world.ctl.b.next := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hc, ka]; unfold PlaceFits; rw [da, hx, sa]; exact ⟨xa.fits he hn hm, trivial⟩
    · rw [hc, kb]; unfold PlaceFits; rw [db, hy, sb]; exact ⟨yb.fits he hn hm, trivial⟩
    · rw [hc, ka]; show PlaceFits p.world ⟨.alice, e + 1⟩
      unfold PlaceFits; rw [da', dga, h.ga']
      refine ⟨?_, trivial⟩
      cases ex : s.a' with
      | none => trivial
      | some z => exact (h.a' z ex).fits (h.next (.inl (by rw [ex]; exact nofun))) hn hm
    · rw [hc, kb]; show PlaceFits p.world ⟨.bob, e + 1⟩
      unfold PlaceFits; rw [db', dgb, h.gb']
      refine ⟨?_, trivial⟩
      cases ex : s.b' with
      | none => trivial
      | some z => exact (h.b' z ex).fits (h.next (.inr (by rw [ex]; exact nofun))) hn hm
  cases c with
  | construct v => exact absurd rfl (nc v)
  | close => trivial
  | revoke => trivial
  | offer _ => exact fun _ => ⟨S1, S2⟩
  | rotate _ _ => exact fun _ => ⟨S1, S2⟩
  | _ => exact fun _ => S1

/-! What each operation of the client does to the numbers. -/

variable {cap e μ : Nat} {s : Host.Fix.Snap}

theorem Calm.publish (h : Calm cap e μ s) (serial stamp : Nat) : Calm cap e μ (publish s serial stamp) := by
  obtain ⟨⟨c, h1, h2, h3, h4⟩, a, b, ha, hb, a', b', ga, gb, nx⟩ := h
  exact ⟨⟨{c with stamp := stamp}, by simp [Host.Fix.publish, h1], h2, h3, h4⟩, a, b, ha, hb, a', b', ga, gb, nx⟩

/-- A device whose numbers are the same. -/
def LikeDev (d d' : Device) : Prop :=
  d'.label = d.label ∧ d'.depth = d.depth ∧ d'.startCap = d.startCap ∧ d'.sessionCap = d.sessionCap ∧
    d'.checkCap = d.checkCap ∧ d'.answerCap = d.answerCap ∧ d'.opening = d.opening
theorem StoreAt.like {cap d μ : Nat} {x y : Store} (h : StoreAt cap d μ x) (k : LikeDev x.dev y.dev) {j : Nat}
    (m : y.mark = x.mark + j) (g : y.generation = x.generation) : StoreAt cap d (μ + j) y := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  exact ⟨by rw [k1]; exact h.label, by rw [k2]; exact h.depth, by rw [k3]; exact h.starts, by rw [k4]; exact h.cap,
    by rw [k5]; exact h.checks, by rw [k6]; exact h.answers, by have := h.mark; omega, by rw [g]; exact h.gen, by rw [k7]; exact h.old⟩

theorem Calm.mono {ν : Nat} (h : Calm cap e μ s) (k : μ ≤ ν) : Calm cap e ν s :=
  ⟨h.ctl, h.a.imp fun _ x => ⟨x.1, x.2.mono k⟩, h.b.imp fun _ x => ⟨x.1, x.2.mono k⟩, h.ha.mono k, h.hb.mono k,
    fun x r => (h.a' x r).mono k, fun x r => (h.b' x r).mono k, h.ga', h.gb', h.next⟩

theorem Calm.started (h : Calm cap e μ s) (i : Nat) (x : Bytes) (n t : Nat) : Calm cap e (μ + 1) (Host.Fix.started i x n t s) := by
  obtain ⟨z, hz, za⟩ := h.a
  have g := h.mono (Nat.le_add_right μ 1)
  unfold Host.Fix.started; rw [hz]
  have k : StoreAt cap e (μ + 1) (bump {z with dev := Host.Spec.start C6 z.dev i ((Host.Sql.value z.dev.masks i).getD []) x}) :=
    za.like (y := bump {z with dev := Host.Spec.start C6 z.dev i ((Host.Sql.value z.dev.masks i).getD []) x})
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (j := 1) rfl rfl
  refine Calm.publish ?_ n t
  exact ⟨g.ctl, ⟨_, rfl, k⟩, g.b, k.handle _, g.hb, g.a', g.b', g.ga', g.gb', g.next⟩

theorem receive_like (C : Crypto) (d : Device) (i : Nat) (raw t : Bytes) : LikeDev d (Host.Spec.receive C d i raw t).2 := by
  unfold Host.Spec.receive; dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem finish_like (d : Device) (m : Option Host.Material) (i : Nat) (t : Bytes) : LikeDev d (Host.Spec.finish d m i t).2 := by
  unfold Host.Spec.finish; dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Calm.received (h : Calm cap e μ s) (i : Nat) (x : Bytes) (n t : Nat) : Calm cap e (μ + 1) (Host.Fix.received i x n t s) := by
  obtain ⟨z, hz, za⟩ := h.b
  have g := h.mono (Nat.le_add_right μ 1)
  unfold Host.Fix.received; rw [hz]
  have k := za.like (y := bump {z with dev := (Host.Spec.receive C6 z.dev i (Host.slice x 0 1088) (C6.roundTag z.dev.roundKey
    ((Host.Sql.value z.dev.masks i).getD []) (Host.slice x 0 1088))).2}) (receive_like _ _ _ _ _) (j := 1) rfl rfl
  refine Calm.publish ?_ n t
  exact ⟨g.ctl, g.a, ⟨_, rfl, k⟩, g.ha, k.handle _, g.a', g.b', g.ga', g.gb', g.next⟩

theorem Calm.finished (h : Calm cap e μ s) (i : Nat) (x : Bytes) (n t : Nat) : Calm cap e (μ + 1) (Host.Fix.finished i x n t s) := by
  obtain ⟨z, hz, za⟩ := h.a
  have g := h.mono (Nat.le_add_right μ 1)
  unfold Host.Fix.finished; rw [hz]
  have k := za.like (y := bump {z with dev := (Host.Spec.finish z.dev (some (Host.Spec.cut (Host.slice x 0 1088))) i (Host.Spec.cut (Host.slice x 0 1088)).ack).2})
    (finish_like _ _ _ _) (j := 1) rfl rfl
  refine Calm.publish ?_ n t
  exact ⟨g.ctl, ⟨_, rfl, k⟩, g.b, k.handle _, g.hb, g.a', g.b', g.ga', g.gb', g.next⟩

theorem Calm.released (h : Calm cap e μ s) (n t : Nat) : Calm cap e (μ + 1) (Host.Fix.released e n t s) := by
  obtain ⟨z, hz, za⟩ := h.a
  obtain ⟨y, hy, yb⟩ := h.b
  have g := h.mono (Nat.le_add_right μ 1)
  unfold Host.Fix.released; rw [hz, hy]
  have k := za.like (y := bump {z with dev := Host.Spec.take z.dev [12, 13]}) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (j := 1) rfl rfl
  have l := yb.like (y := bump {y with dev := Host.Spec.take y.dev [12, 13]}) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (j := 1) rfl rfl
  refine Calm.publish ?_ n t
  exact ⟨g.ctl, ⟨_, rfl, k⟩, ⟨_, rfl, l⟩, k.handle _, l.handle _, g.a', g.b', g.ga', g.gb', g.next⟩

theorem Calm.offered (h : Calm cap e μ s) (room : e + 1 < cap) (n i t : Nat) : Calm cap e (μ + 2) (Host.Fix.offered e n i t s) := by
  obtain ⟨z, hz, za⟩ := h.a
  have g := h.mono (Nat.le_add_right μ 2)
  unfold Host.Fix.offered; rw [hz]
  have k := za.like (y := bump (bump {z with dev := (Host.Spec.closing z.dev true
    (Host.Spec.ticket C6 z.dev ((Host.Sql.value z.dev.chunks 11).getD [])) ⟨.alice, e + 1⟩)})) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (j := 2) rfl rfl
  refine Calm.publish ?_ n t
  refine ⟨g.ctl, ⟨_, rfl, k⟩, g.b, k.handle _, g.hb, ?_, g.b', g.ga', g.gb', fun _ => room⟩
  intro x hx
  cases hx
  obtain ⟨k1, k2, k3, k4, k5, k6, -, -, -⟩ := za
  refine ⟨?_, ?_, k3, k4, k5, k6, Nat.zero_le _, Nat.zero_le _, ?_⟩
  · show z.dev.label + 1 = _; omega
  · show z.dev.depth + 1 = _; omega
  · intro o ho
    cases ho
    show z.dev.label ≤ _; omega

theorem calm_opened (cap e : Nat) (seed : Bytes) (ia ib prior pend own m o t : Nat) (spent : List (Nat × Nat)) :
    Calm cap e (m + 1) (Host.Fix.opened e o t (boundG cap e seed ia ib prior pend own m spent)) := by
  have k : ∀ r i, StoreAt cap e (m + 1) ⟨r, ndN cap seed (24 + e) e r none, m + 1, 2, i, none⟩ := fun r i =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, nofun⟩
  refine Calm.publish ?_ _ t
  exact ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, k _ _⟩, ⟨_, rfl, k _ _⟩, (k .alice ia).handle _, (k .bob ib).handle _,
    nofun, nofun, rfl, rfl, fun h => absurd h (by rintro (h | h) <;> exact h rfl)⟩

/-- The numbers fit for the opening of the controller at the boundary of an epoch. -/
theorem construct_fits {cap e m : Nat} {seed : Bytes} {ia ib prior pend own : Nat} {spent : List (Nat × Nat)} {p : Process}
    (d : Desc e (boundG cap e seed ia ib prior pend own m spent) p)
    (sa : p.world.staged ⟨.alice, e⟩ = none) (sb : p.world.staged ⟨.bob, e⟩ = none) (he : e < cap)
    (hn : 21 * cap + 2 < 2^63) (hm : m ≤ 80) (v : Host.Loose Nat) : Fits p (.construct v) := by
  obtain ⟨-, dp, -, -, da, db, -⟩ := d
  have k : ∀ r i, StoreAt cap e m ⟨r, ndN cap seed (24 + e) e r none, m, 1, i, none⟩ := fun r i =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, (by decide : 1 ≤ 2), nofun⟩
  show Each p.world.policy _
  rw [dp]
  refine ⟨by show e < _; omega, by show 21 * e < _; omega, ?_, ?_⟩
  · show PlaceFits p.world ⟨.alice, e⟩
    unfold PlaceFits; rw [da, sa]; exact ⟨(k _ _).fits he hn hm, trivial⟩
  · show PlaceFits p.world ⟨.bob, e⟩
    unfold PlaceFits; rw [db, sb]; exact ⟨(k _ _).fits he hn hm, trivial⟩

/-! Along the run of the client. -/

/-- `P` holds for the process and the command at every command of a history. -/
def Along (C : Crypto) (P : Process → Command → Prop) : Process → List (Command × Env) → Prop
  | _, [] => True
  | p, (c, e) :: cs => P p c ∧ Along C P (p.next C c e).1 cs

theorem Along.split {C : Crypto} {P : Process → Command → Prop} {p : Process} {xs ys : List (Command × Env)} {c : Command} {e : Env}
    (h : Along C P p (xs ++ (c, e) :: ys)) : P (p.history C xs).1 c := by
  induction xs generalizing p with
  | nil => exact h.1
  | cons x xs ih => exact ih h.2

theorem along_append {P : Process → Command → Prop} (d : Host.Dispatch.Dispatcher) (xs ys : List (List Bytes)) (p : Process)
    (S : List (Option Shown)) (h : Along C6 P p ((Host.Dispatch.driver d).script C6 xs p S))
    (k : ∀ q, Host.Dispatch.advance d ⟨p, S, false⟩ xs = q → q.halted = false → Along C6 P q.proc ((Host.Dispatch.driver d).script C6 ys q.proc q.shown)) :
    Along C6 P p ((Host.Dispatch.driver d).script C6 (xs ++ ys) p S) := by
  induction xs generalizing p S with
  | nil => exact k ⟨p, S, false⟩ rfl rfl
  | cons x xs ih =>
    simp only [List.cons_append, Host.Peer.script, Host.Dispatch.advance, Bool.false_eq_true, ite_false] at h k ⊢
    cases e : (Host.Dispatch.driver d).act S with
    | none => trivial
    | some z =>
      obtain ⟨c, e'⟩ := z
      simp only [e] at h k ⊢
      exact ⟨h.1, ih _ _ h.2 k⟩

theorem along_step {P : Process → Command → Prop} {n k : Nat} {p : Process} {S : List (Option Shown)} {w : List Bytes}
    {ws : List (List Bytes)} {c : Command} {out : Option Shown}
    (hl : S.length = k) (hc : Host.Dispatch.Fixture.commandN n S = some c)
    (ho : (Process.next C6 p c (envAt (k+1) w)).2 = out) (hp : P p c)
    (h : Along C6 P (Process.next C6 p c (envAt (k+1) w)).1
      ((Host.Dispatch.driver (Host.Dispatch.Fixture.fixedN n)).script C6 ws (Process.next C6 p c (envAt (k+1) w)).1 (S ++ [out]))) :
    Along C6 P p ((Host.Dispatch.driver (Host.Dispatch.Fixture.fixedN n)).script C6 (w :: ws) p S) := by
  subst hl
  rw [← ho] at h
  simp only [Host.Peer.script, Host.Dispatch.driver, Host.Dispatch.Fixture.fixedN, hc, Option.map_some]
  exact ⟨hp, h⟩

/-- No store waits under a staging name. -/
def Still (p : Process) : Prop := ∀ r, p.world.staged r = none
/-- What the run of the client gives at every command. -/
def FitsStill (p : Process) (c : Command) : Prop := Still p → Fits p c

end Final
end BCRun

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
open BCRun.Final (Along FitsStill Calm calm_opened construct_fits along_step)

set_option maxHeartbeats 32000000 in
theorem epoch_along (n e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat))
    (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (pre : List (Option Shown)) (hl0 : pre.length = 23*e)
    (he : 21 * e + 23 < 2^63) (hn : 21 * n + 2 < 2^63) (hm : m ≤ 2) (hcap : e + 1 < n) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (hpend : pend < 32*(23*e+1)) (hsp : ∀ q ∈ spent, q.1 < e)
    (h : Desc e (ES0 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    Along C6 FitsStill p ((Dispatch.driver (Dispatch.Fixture.fixedN n)).script C6
      (Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] []) p pre) := by
  have dist : Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] [] =
      [[],[x0],[],[],[x1],[],[],[x2],[],[],[x3],[],[],[x4],[],[],[x5],[],[],[],[],[],[]] := rfl
  rw [dist]
  have hlt : e < n := by omega
  have nle : ¬ (n ≤ e) := by omega
  have ne1 : ¬ (e = n - 1) := by omega
  have lt1 : e < n - 1 := by omega
  -- command 0
  obtain ⟨⟨o0,d0⟩,a0,b0⟩ := gs0 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p he hia hib hi hpend h f2 fi
  refine along_step hl0 (by
      have hd : (23*e)/23 = e := by omega
      have hm : (23*e)%23 = 0 := by omega
      simp only [Dispatch.Fixture.commandN,hl0,hd,hm]
      simp [nle]) o0 (fun st => construct_fits h (st _) (st _) hlt hn (by omega) _) ?_
  generalize (Process.next C6 p (.construct (.val 1)) (envAt (23*e+1) [])).1 = p1 at d0 a0 b0 ⊢
  generalize hS1 : pre ++ [none] = S1
  have hl1 : S1.length = 23*e+1 := by
    rw [← hS1,List.length_append,hl0]; rfl
  have hg1 : S1.getLast? = some (none) := by rw [← hS1]; simp
  -- command 1
  obtain ⟨⟨o1,d1⟩,a1,b1⟩ := gs1 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p1 he hia hib hi d0 a0 b0
  have c1 : Calm n e _ (ES1 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := calm_opened n e seed ia ib prior pend own m _ _ spent
  refine along_step hl1 (by
      have hd : (23*e+1)/23 = e := by omega
      have hm : (23*e+1)%23 = 1 := by omega
      simp only [Dispatch.Fixture.commandN,hl1,hd,hm,hg1]
      simp [nle,req]) o1 (fun st => c1.fits d0 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p1 (.start (req e 1)) (envAt (23*e+1+1) [x0])).1 = p2 at d1 a1 b1 ⊢
  generalize hS2 : S1 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])] = S2
  have hl2 : S2.length = 23*e+2 := by
    rw [← hS2,List.length_append,hl1]; rfl
  have hg2 : S2.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) := by rw [← hS2]; simp
  -- command 2
  obtain ⟨⟨o2,d2⟩,a2,b2⟩ := gs2 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p2 he hia hib hi d1 a1 b1
  have c2 : Calm n e _ (ES2 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c1.started 8 x0 _ _
  refine along_step hl2 (by
      have hd : (23*e+2)/23 = e := by omega
      have hm : (23*e+2)%23 = 2 := by omega
      simp only [Dispatch.Fixture.commandN,hl2,hd,hm,hg2]
      simp [nle,req]) o2 (fun st => c2.fits d1 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p2 (.receive (req e 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) (envAt (23*e+2+1) [])).1 = p3 at d2 a2 b2 ⊢
  generalize hS3 : S2 ++ [some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack)))] = S3
  have hl3 : S3.length = 23*e+3 := by
    rw [← hS3,List.length_append,hl2]; rfl
  have hg3 : S3.getLast? = some (some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack)))) := by rw [← hS3]; simp
  -- command 3
  obtain ⟨⟨o3,d3⟩,a3,b3⟩ := gs3 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p3 he hia hib hi d2 a2 b2
  have c3 : Calm n e _ (ES3 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c2.received 8 x0 _ _
  refine along_step hl3 (by
      have hd : (23*e+3)/23 = e := by omega
      have hm : (23*e+3)%23 = 3 := by omega
      simp only [Dispatch.Fixture.commandN,hl3,hd,hm,hg3]
      simp [nle,req]) o3 (fun st => c3.fits d2 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p3 (.finish (req e 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) (envAt (23*e+3+1) [])).1 = p4 at d3 a3 b3 ⊢
  generalize hS4 : S3 ++ [some (.verdict true)] = S4
  have hl4 : S4.length = 23*e+4 := by
    rw [← hS4,List.length_append,hl3]; rfl
  have hg4 : S4.getLast? = some (some (.verdict true)) := by rw [← hS4]; simp
  -- command 4
  obtain ⟨⟨o4,d4⟩,a4,b4⟩ := gs4 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p4 he hia hib hi d3 a3 b3
  have c4 : Calm n e _ (ES4 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c3.finished 8 x0 _ _
  refine along_step hl4 (by
      have hd : (23*e+4)/23 = e := by omega
      have hm : (23*e+4)%23 = 4 := by omega
      simp only [Dispatch.Fixture.commandN,hl4,hd,hm,hg4]
      simp [nle,req]) o4 (fun st => c4.fits d3 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p4 (.start (req e 4)) (envAt (23*e+4+1) [x1])).1 = p5 at d4 a4 b4 ⊢
  generalize hS5 : S4 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])] = S5
  have hl5 : S5.length = 23*e+5 := by
    rw [← hS5,List.length_append,hl4]; rfl
  have hg5 : S5.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) := by rw [← hS5]; simp
  -- command 5
  obtain ⟨⟨o5,d5⟩,a5,b5⟩ := gs5 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p5 he hia hib hi d4 a4 b4
  have c5 : Calm n e _ (ES5 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c4.started 9 x1 _ _
  refine along_step hl5 (by
      have hd : (23*e+5)/23 = e := by omega
      have hm : (23*e+5)%23 = 5 := by omega
      simp only [Dispatch.Fixture.commandN,hl5,hd,hm,hg5]
      simp [nle,req]) o5 (fun st => c5.fits d4 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p5 (.receive (req e 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) (envAt (23*e+5+1) [])).1 = p6 at d5 a5 b5 ⊢
  generalize hS6 : S5 ++ [some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack)))] = S6
  have hl6 : S6.length = 23*e+6 := by
    rw [← hS6,List.length_append,hl5]; rfl
  have hg6 : S6.getLast? = some (some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack)))) := by rw [← hS6]; simp
  -- command 6
  obtain ⟨⟨o6,d6⟩,a6,b6⟩ := gs6 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p6 he hia hib hi d5 a5 b5
  have c6 : Calm n e _ (ES6 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c5.received 9 x1 _ _
  refine along_step hl6 (by
      have hd : (23*e+6)/23 = e := by omega
      have hm : (23*e+6)%23 = 6 := by omega
      simp only [Dispatch.Fixture.commandN,hl6,hd,hm,hg6]
      simp [nle,req]) o6 (fun st => c6.fits d5 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p6 (.finish (req e 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) (envAt (23*e+6+1) [])).1 = p7 at d6 a6 b6 ⊢
  generalize hS7 : S6 ++ [some (.verdict true)] = S7
  have hl7 : S7.length = 23*e+7 := by
    rw [← hS7,List.length_append,hl6]; rfl
  have hg7 : S7.getLast? = some (some (.verdict true)) := by rw [← hS7]; simp
  -- command 7
  obtain ⟨⟨o7,d7⟩,a7,b7⟩ := gs7 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p7 he hia hib hi d6 a6 b6
  have c7 : Calm n e _ (ES7 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c6.finished 9 x1 _ _
  refine along_step hl7 (by
      have hd : (23*e+7)/23 = e := by omega
      have hm : (23*e+7)%23 = 7 := by omega
      simp only [Dispatch.Fixture.commandN,hl7,hd,hm,hg7]
      simp [nle,req]) o7 (fun st => c7.fits d6 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p7 (.start (req e 7)) (envAt (23*e+7+1) [x2])).1 = p8 at d7 a7 b7 ⊢
  generalize hS8 : S7 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])] = S8
  have hl8 : S8.length = 23*e+8 := by
    rw [← hS8,List.length_append,hl7]; rfl
  have hg8 : S8.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) := by rw [← hS8]; simp
  -- command 8
  obtain ⟨⟨o8,d8⟩,a8,b8⟩ := gs8 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p8 he hia hib hi d7 a7 b7
  have c8 : Calm n e _ (ES8 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c7.started 10 x2 _ _
  refine along_step hl8 (by
      have hd : (23*e+8)/23 = e := by omega
      have hm : (23*e+8)%23 = 8 := by omega
      simp only [Dispatch.Fixture.commandN,hl8,hd,hm,hg8]
      simp [nle,req]) o8 (fun st => c8.fits d7 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p8 (.receive (req e 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) (envAt (23*e+8+1) [])).1 = p9 at d8 a8 b8 ⊢
  generalize hS9 : S8 ++ [some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack)))] = S9
  have hl9 : S9.length = 23*e+9 := by
    rw [← hS9,List.length_append,hl8]; rfl
  have hg9 : S9.getLast? = some (some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack)))) := by rw [← hS9]; simp
  -- command 9
  obtain ⟨⟨o9,d9⟩,a9,b9⟩ := gs9 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p9 he hia hib hi d8 a8 b8
  have c9 : Calm n e _ (ES9 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c8.received 10 x2 _ _
  refine along_step hl9 (by
      have hd : (23*e+9)/23 = e := by omega
      have hm : (23*e+9)%23 = 9 := by omega
      simp only [Dispatch.Fixture.commandN,hl9,hd,hm,hg9]
      simp [nle,req]) o9 (fun st => c9.fits d8 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p9 (.finish (req e 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) (envAt (23*e+9+1) [])).1 = p10 at d9 a9 b9 ⊢
  generalize hS10 : S9 ++ [some (.verdict true)] = S10
  have hl10 : S10.length = 23*e+10 := by
    rw [← hS10,List.length_append,hl9]; rfl
  have hg10 : S10.getLast? = some (some (.verdict true)) := by rw [← hS10]; simp
  -- command 10
  obtain ⟨⟨o10,d10⟩,a10,b10⟩ := gs10 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p10 he hia hib hi d9 a9 b9
  have c10 : Calm n e _ (ES10 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c9.finished 10 x2 _ _
  refine along_step hl10 (by
      have hd : (23*e+10)/23 = e := by omega
      have hm : (23*e+10)%23 = 10 := by omega
      simp only [Dispatch.Fixture.commandN,hl10,hd,hm,hg10]
      simp [nle,req]) o10 (fun st => c10.fits d9 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p10 (.start (req e 10)) (envAt (23*e+10+1) [x3])).1 = p11 at d10 a10 b10 ⊢
  generalize hS11 : S10 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])] = S11
  have hl11 : S11.length = 23*e+11 := by
    rw [← hS11,List.length_append,hl10]; rfl
  have hg11 : S11.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) := by rw [← hS11]; simp
  -- command 11
  obtain ⟨⟨o11,d11⟩,a11,b11⟩ := gs11 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p11 he hia hib hi d10 a10 b10
  have c11 : Calm n e _ (ES11 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c10.started 11 x3 _ _
  refine along_step hl11 (by
      have hd : (23*e+11)/23 = e := by omega
      have hm : (23*e+11)%23 = 11 := by omega
      simp only [Dispatch.Fixture.commandN,hl11,hd,hm,hg11]
      simp [nle,req]) o11 (fun st => c11.fits d10 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p11 (.receive (req e 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) (envAt (23*e+11+1) [])).1 = p12 at d11 a11 b11 ⊢
  generalize hS12 : S11 ++ [some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack)))] = S12
  have hl12 : S12.length = 23*e+12 := by
    rw [← hS12,List.length_append,hl11]; rfl
  have hg12 : S12.getLast? = some (some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack)))) := by rw [← hS12]; simp
  -- command 12
  obtain ⟨⟨o12,d12⟩,a12,b12⟩ := gs12 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p12 he hia hib hi d11 a11 b11
  have c12 : Calm n e _ (ES12 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c11.received 11 x3 _ _
  refine along_step hl12 (by
      have hd : (23*e+12)/23 = e := by omega
      have hm : (23*e+12)%23 = 12 := by omega
      simp only [Dispatch.Fixture.commandN,hl12,hd,hm,hg12]
      simp [nle,req]) o12 (fun st => c12.fits d11 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p12 (.finish (req e 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) (envAt (23*e+12+1) [])).1 = p13 at d12 a12 b12 ⊢
  generalize hS13 : S12 ++ [some (.verdict true)] = S13
  have hl13 : S13.length = 23*e+13 := by
    rw [← hS13,List.length_append,hl12]; rfl
  have hg13 : S13.getLast? = some (some (.verdict true)) := by rw [← hS13]; simp
  -- command 13
  obtain ⟨⟨o13,d13⟩,a13,b13⟩ := gs13 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p13 he hia hib hi d12 a12 b12
  have c13 : Calm n e _ (ES13 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c12.finished 11 x3 _ _
  refine along_step hl13 (by
      have hd : (23*e+13)/23 = e := by omega
      have hm : (23*e+13)%23 = 13 := by omega
      simp only [Dispatch.Fixture.commandN,hl13,hd,hm,hg13]
      simp [nle,req]) o13 (fun st => c13.fits d12 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p13 (.start (req e 13)) (envAt (23*e+13+1) [x4])).1 = p14 at d13 a13 b13 ⊢
  generalize hS14 : S13 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])] = S14
  have hl14 : S14.length = 23*e+14 := by
    rw [← hS14,List.length_append,hl13]; rfl
  have hg14 : S14.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) := by rw [← hS14]; simp
  -- command 14
  obtain ⟨⟨o14,d14⟩,a14,b14⟩ := gs14 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p14 he hia hib hi d13 a13 b13
  have c14 : Calm n e _ (ES14 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c13.started 12 x4 _ _
  refine along_step hl14 (by
      have hd : (23*e+14)/23 = e := by omega
      have hm : (23*e+14)%23 = 14 := by omega
      simp only [Dispatch.Fixture.commandN,hl14,hd,hm,hg14]
      simp [nle,req]) o14 (fun st => c14.fits d13 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p14 (.receive (req e 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) (envAt (23*e+14+1) [])).1 = p15 at d14 a14 b14 ⊢
  generalize hS15 : S14 ++ [some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack)))] = S15
  have hl15 : S15.length = 23*e+15 := by
    rw [← hS15,List.length_append,hl14]; rfl
  have hg15 : S15.getLast? = some (some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack)))) := by rw [← hS15]; simp
  -- command 15
  obtain ⟨⟨o15,d15⟩,a15,b15⟩ := gs15 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p15 he hia hib hi d14 a14 b14
  have c15 : Calm n e _ (ES15 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c14.received 12 x4 _ _
  refine along_step hl15 (by
      have hd : (23*e+15)/23 = e := by omega
      have hm : (23*e+15)%23 = 15 := by omega
      simp only [Dispatch.Fixture.commandN,hl15,hd,hm,hg15]
      simp [nle,req]) o15 (fun st => c15.fits d14 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p15 (.finish (req e 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) (envAt (23*e+15+1) [])).1 = p16 at d15 a15 b15 ⊢
  generalize hS16 : S15 ++ [some (.verdict true)] = S16
  have hl16 : S16.length = 23*e+16 := by
    rw [← hS16,List.length_append,hl15]; rfl
  have hg16 : S16.getLast? = some (some (.verdict true)) := by rw [← hS16]; simp
  -- command 16
  obtain ⟨⟨o16,d16⟩,a16,b16⟩ := gs16 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p16 he hia hib hi d15 a15 b15
  have c16 : Calm n e _ (ES16 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c15.finished 12 x4 _ _
  refine along_step hl16 (by
      have hd : (23*e+16)/23 = e := by omega
      have hm : (23*e+16)%23 = 16 := by omega
      simp only [Dispatch.Fixture.commandN,hl16,hd,hm,hg16]
      simp [nle,req]) o16 (fun st => c16.fits d15 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p16 (.start (req e 16)) (envAt (23*e+16+1) [x5])).1 = p17 at d16 a16 b16 ⊢
  generalize hS17 : S16 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])] = S17
  have hl17 : S17.length = 23*e+17 := by
    rw [← hS17,List.length_append,hl16]; rfl
  have hg17 : S17.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) := by rw [← hS17]; simp
  -- command 17
  obtain ⟨⟨o17,d17⟩,a17,b17⟩ := gs17 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p17 he hia hib hi d16 a16 b16
  have c17 : Calm n e _ (ES17 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c16.started 13 x5 _ _
  refine along_step hl17 (by
      have hd : (23*e+17)/23 = e := by omega
      have hm : (23*e+17)%23 = 17 := by omega
      simp only [Dispatch.Fixture.commandN,hl17,hd,hm,hg17]
      simp [nle,req]) o17 (fun st => c17.fits d16 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p17 (.receive (req e 17) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) (envAt (23*e+17+1) [])).1 = p18 at d17 a17 b17 ⊢
  generalize hS18 : S17 ++ [some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack)))] = S18
  have hl18 : S18.length = 23*e+18 := by
    rw [← hS18,List.length_append,hl17]; rfl
  have hg18 : S18.getLast? = some (some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack)))) := by rw [← hS18]; simp
  -- command 18
  obtain ⟨⟨o18,d18⟩,a18,b18⟩ := gs18 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p18 he hia hib hi d17 a17 b17
  have c18 : Calm n e _ (ES18 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c17.received 13 x5 _ _
  refine along_step hl18 (by
      have hd : (23*e+18)/23 = e := by omega
      have hm : (23*e+18)%23 = 18 := by omega
      simp only [Dispatch.Fixture.commandN,hl18,hd,hm,hg18]
      simp [nle,req]) o18 (fun st => c18.fits d17 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p18 (.finish (req e 18) (.val (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) (envAt (23*e+18+1) [])).1 = p19 at d18 a18 b18 ⊢
  generalize hS19 : S18 ++ [some (.verdict true)] = S19
  have hl19 : S19.length = 23*e+19 := by
    rw [← hS19,List.length_append,hl18]; rfl
  have hg19 : S19.getLast? = some (some (.verdict true)) := by rw [← hS19]; simp
  -- command 19
  obtain ⟨⟨o19,d19⟩,a19,b19⟩ := gs19 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p19 he hia hib hi hlt hsp d18 a18 b18
  have c19 : Calm n e _ (ES19 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c18.finished 13 x5 _ _
  refine along_step hl19 (by
      have hd : (23*e+19)/23 = e := by omega
      have hm : (23*e+19)%23 = 19 := by omega
      simp only [Dispatch.Fixture.commandN,hl19,hd,hm,hg19]
      simp [nle,req]) o19 (fun st => c19.fits d18 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p19 (.release (req e 19) (.val [.val 12,.val 13])) (envAt (23*e+19+1) [])).1 = p20 at d19 a19 b19 ⊢
  generalize hS20 : S19 ++ [some (.batch (batchAt e x4 x5))] = S20
  have hl20 : S20.length = 23*e+20 := by
    rw [← hS20,List.length_append,hl19]; rfl
  have hg20 : S20.getLast? = some (some (.batch (batchAt e x4 x5))) := by rw [← hS20]; simp
  -- command 20
  obtain ⟨⟨o20,d20⟩,a20,b20⟩ := gs20 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p20 he hcap hia hib hi d19 a19 b19
  have c20 : Calm n e _ (ES20 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c19.released _ _
  refine along_step hl20 (by
      have hd : (23*e+20)/23 = e := by omega
      have hm : (23*e+20)%23 = 20 := by omega
      simp only [Dispatch.Fixture.commandN,hl20,hd,hm,hg20]
      simp [nle,req,ne1]) o20 (fun st => c20.fits d19 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p20 (.offer (req e 20)) (envAt (23*e+20+1) [])).1 = p21 at d20 a20 b20 ⊢
  generalize hS21 : S20 ++ [some (.document (tick seed (24+e) (Spec.cut (slice x3 0 1088)).chunk))] = S21
  have hl21 : S21.length = 23*e+21 := by
    rw [← hS21,List.length_append,hl20]; rfl
  have hg21 : S21.getLast? = some (some (.document (tick seed (24+e) (Spec.cut (slice x3 0 1088)).chunk))) := by rw [← hS21]; simp
  -- command 21
  obtain ⟨⟨o21,d21⟩,a21,b21⟩ := gs21 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p21 he hcap hia hib hi d20 a20 b20
  have c21 : Calm n e _ (ES21 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c20.offered hcap _ _ _
  refine along_step hl21 (by
      have hd : (23*e+21)/23 = e := by omega
      have hm : (23*e+21)%23 = 21 := by omega
      simp only [Dispatch.Fixture.commandN,hl21,hd,hm,hg21]
      simp [nle,req,lt1]) o21 (fun st => c21.fits d20 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p21 (.rotate (req e 21) (.val (tick seed (24+e) (Spec.cut (slice x3 0 1088)).chunk))) (envAt (23*e+21+1) [])).1 = p22 at d21 a21 b21 ⊢
  generalize hS22 : S21 ++ [some (.epoch (e+1))] = S22
  have hl22 : S22.length = 23*e+22 := by
    rw [← hS22,List.length_append,hl21]; rfl
  have hg22 : S22.getLast? = some (some (.epoch (e+1))) := by rw [← hS22]; simp
  -- command 22
  obtain ⟨⟨o22,d22⟩,a22,b22⟩ := gs22 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p22 he hcap hia hib hi d21 a21 b21
  refine along_step hl22 (by
      have hd : (23*e+22)/23 = e := by omega
      have hm : (23*e+22)%23 = 22 := by omega
      simp only [Dispatch.Fixture.commandN,hl22,hd,hm,hg22]
      simp [nle]) o22 (fun _ => trivial) ?_
  generalize (Process.next C6 p22 (.close) (envAt (23*e+22+1) [])).1 = p23 at d22 a22 b22 ⊢
  generalize hS23 : S22 ++ [none] = S23
  have hl23 : S23.length = 23*e+23 := by
    rw [← hS23,List.length_append,hl22]; rfl
  have hg23 : S23.getLast? = some (none) := by rw [← hS23]; simp
  trivial

set_option maxHeartbeats 32000000 in
theorem last_along (n e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat))
    (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (pre : List (Option Shown)) (hl0 : pre.length = 23*e)
    (he : 21 * e + 23 < 2^63) (hn : 21 * n + 2 < 2^63) (hm : m ≤ 2) (hcap : e + 1 = n) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (hpend : pend < 32*(23*e+1)) (hsp : ∀ q ∈ spent, q.1 < e)
    (h : Desc e (ES0 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    Along C6 FitsStill p ((Dispatch.driver (Dispatch.Fixture.fixedN n)).script C6
      (Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] []) p pre) := by
  have dist : Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] [] =
      [[],[x0],[],[],[x1],[],[],[x2],[],[],[x3],[],[],[x4],[],[],[x5],[],[],[],[],[],[]] := rfl
  rw [dist]
  have hlt : e < n := by omega
  have nle : ¬ (n ≤ e) := by omega
  have eq1 : (e = n - 1) = True := eq_true (by omega)
  have nlt1 : ¬ (e < n - 1) := by omega
  -- command 0
  obtain ⟨⟨o0,d0⟩,a0,b0⟩ := gs0 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p he hia hib hi hpend h f2 fi
  refine along_step hl0 (by
      have hd : (23*e)/23 = e := by omega
      have hm : (23*e)%23 = 0 := by omega
      simp only [Dispatch.Fixture.commandN,hl0,hd,hm]
      simp [nle]) o0 (fun st => construct_fits h (st _) (st _) hlt hn (by omega) _) ?_
  generalize (Process.next C6 p (.construct (.val 1)) (envAt (23*e+1) [])).1 = p1 at d0 a0 b0 ⊢
  generalize hS1 : pre ++ [none] = S1
  have hl1 : S1.length = 23*e+1 := by
    rw [← hS1,List.length_append,hl0]; rfl
  have hg1 : S1.getLast? = some (none) := by rw [← hS1]; simp
  -- command 1
  obtain ⟨⟨o1,d1⟩,a1,b1⟩ := gs1 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p1 he hia hib hi d0 a0 b0
  have c1 : Calm n e _ (ES1 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := calm_opened n e seed ia ib prior pend own m _ _ spent
  refine along_step hl1 (by
      have hd : (23*e+1)/23 = e := by omega
      have hm : (23*e+1)%23 = 1 := by omega
      simp only [Dispatch.Fixture.commandN,hl1,hd,hm,hg1]
      simp [nle,req]) o1 (fun st => c1.fits d0 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p1 (.start (req e 1)) (envAt (23*e+1+1) [x0])).1 = p2 at d1 a1 b1 ⊢
  generalize hS2 : S1 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])] = S2
  have hl2 : S2.length = 23*e+2 := by
    rw [← hS2,List.length_append,hl1]; rfl
  have hg2 : S2.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) := by rw [← hS2]; simp
  -- command 2
  obtain ⟨⟨o2,d2⟩,a2,b2⟩ := gs2 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p2 he hia hib hi d1 a1 b1
  have c2 : Calm n e _ (ES2 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c1.started 8 x0 _ _
  refine along_step hl2 (by
      have hd : (23*e+2)/23 = e := by omega
      have hm : (23*e+2)%23 = 2 := by omega
      simp only [Dispatch.Fixture.commandN,hl2,hd,hm,hg2]
      simp [nle,req]) o2 (fun st => c2.fits d1 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p2 (.receive (req e 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) (envAt (23*e+2+1) [])).1 = p3 at d2 a2 b2 ⊢
  generalize hS3 : S2 ++ [some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack)))] = S3
  have hl3 : S3.length = 23*e+3 := by
    rw [← hS3,List.length_append,hl2]; rfl
  have hg3 : S3.getLast? = some (some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack)))) := by rw [← hS3]; simp
  -- command 3
  obtain ⟨⟨o3,d3⟩,a3,b3⟩ := gs3 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p3 he hia hib hi d2 a2 b2
  have c3 : Calm n e _ (ES3 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c2.received 8 x0 _ _
  refine along_step hl3 (by
      have hd : (23*e+3)/23 = e := by omega
      have hm : (23*e+3)%23 = 3 := by omega
      simp only [Dispatch.Fixture.commandN,hl3,hd,hm,hg3]
      simp [nle,req]) o3 (fun st => c3.fits d2 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p3 (.finish (req e 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) (envAt (23*e+3+1) [])).1 = p4 at d3 a3 b3 ⊢
  generalize hS4 : S3 ++ [some (.verdict true)] = S4
  have hl4 : S4.length = 23*e+4 := by
    rw [← hS4,List.length_append,hl3]; rfl
  have hg4 : S4.getLast? = some (some (.verdict true)) := by rw [← hS4]; simp
  -- command 4
  obtain ⟨⟨o4,d4⟩,a4,b4⟩ := gs4 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p4 he hia hib hi d3 a3 b3
  have c4 : Calm n e _ (ES4 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c3.finished 8 x0 _ _
  refine along_step hl4 (by
      have hd : (23*e+4)/23 = e := by omega
      have hm : (23*e+4)%23 = 4 := by omega
      simp only [Dispatch.Fixture.commandN,hl4,hd,hm,hg4]
      simp [nle,req]) o4 (fun st => c4.fits d3 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p4 (.start (req e 4)) (envAt (23*e+4+1) [x1])).1 = p5 at d4 a4 b4 ⊢
  generalize hS5 : S4 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])] = S5
  have hl5 : S5.length = 23*e+5 := by
    rw [← hS5,List.length_append,hl4]; rfl
  have hg5 : S5.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) := by rw [← hS5]; simp
  -- command 5
  obtain ⟨⟨o5,d5⟩,a5,b5⟩ := gs5 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p5 he hia hib hi d4 a4 b4
  have c5 : Calm n e _ (ES5 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c4.started 9 x1 _ _
  refine along_step hl5 (by
      have hd : (23*e+5)/23 = e := by omega
      have hm : (23*e+5)%23 = 5 := by omega
      simp only [Dispatch.Fixture.commandN,hl5,hd,hm,hg5]
      simp [nle,req]) o5 (fun st => c5.fits d4 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p5 (.receive (req e 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) (envAt (23*e+5+1) [])).1 = p6 at d5 a5 b5 ⊢
  generalize hS6 : S5 ++ [some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack)))] = S6
  have hl6 : S6.length = 23*e+6 := by
    rw [← hS6,List.length_append,hl5]; rfl
  have hg6 : S6.getLast? = some (some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack)))) := by rw [← hS6]; simp
  -- command 6
  obtain ⟨⟨o6,d6⟩,a6,b6⟩ := gs6 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p6 he hia hib hi d5 a5 b5
  have c6 : Calm n e _ (ES6 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c5.received 9 x1 _ _
  refine along_step hl6 (by
      have hd : (23*e+6)/23 = e := by omega
      have hm : (23*e+6)%23 = 6 := by omega
      simp only [Dispatch.Fixture.commandN,hl6,hd,hm,hg6]
      simp [nle,req]) o6 (fun st => c6.fits d5 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p6 (.finish (req e 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) (envAt (23*e+6+1) [])).1 = p7 at d6 a6 b6 ⊢
  generalize hS7 : S6 ++ [some (.verdict true)] = S7
  have hl7 : S7.length = 23*e+7 := by
    rw [← hS7,List.length_append,hl6]; rfl
  have hg7 : S7.getLast? = some (some (.verdict true)) := by rw [← hS7]; simp
  -- command 7
  obtain ⟨⟨o7,d7⟩,a7,b7⟩ := gs7 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p7 he hia hib hi d6 a6 b6
  have c7 : Calm n e _ (ES7 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c6.finished 9 x1 _ _
  refine along_step hl7 (by
      have hd : (23*e+7)/23 = e := by omega
      have hm : (23*e+7)%23 = 7 := by omega
      simp only [Dispatch.Fixture.commandN,hl7,hd,hm,hg7]
      simp [nle,req]) o7 (fun st => c7.fits d6 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p7 (.start (req e 7)) (envAt (23*e+7+1) [x2])).1 = p8 at d7 a7 b7 ⊢
  generalize hS8 : S7 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])] = S8
  have hl8 : S8.length = 23*e+8 := by
    rw [← hS8,List.length_append,hl7]; rfl
  have hg8 : S8.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) := by rw [← hS8]; simp
  -- command 8
  obtain ⟨⟨o8,d8⟩,a8,b8⟩ := gs8 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p8 he hia hib hi d7 a7 b7
  have c8 : Calm n e _ (ES8 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c7.started 10 x2 _ _
  refine along_step hl8 (by
      have hd : (23*e+8)/23 = e := by omega
      have hm : (23*e+8)%23 = 8 := by omega
      simp only [Dispatch.Fixture.commandN,hl8,hd,hm,hg8]
      simp [nle,req]) o8 (fun st => c8.fits d7 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p8 (.receive (req e 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) (envAt (23*e+8+1) [])).1 = p9 at d8 a8 b8 ⊢
  generalize hS9 : S8 ++ [some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack)))] = S9
  have hl9 : S9.length = 23*e+9 := by
    rw [← hS9,List.length_append,hl8]; rfl
  have hg9 : S9.getLast? = some (some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack)))) := by rw [← hS9]; simp
  -- command 9
  obtain ⟨⟨o9,d9⟩,a9,b9⟩ := gs9 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p9 he hia hib hi d8 a8 b8
  have c9 : Calm n e _ (ES9 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c8.received 10 x2 _ _
  refine along_step hl9 (by
      have hd : (23*e+9)/23 = e := by omega
      have hm : (23*e+9)%23 = 9 := by omega
      simp only [Dispatch.Fixture.commandN,hl9,hd,hm,hg9]
      simp [nle,req]) o9 (fun st => c9.fits d8 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p9 (.finish (req e 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) (envAt (23*e+9+1) [])).1 = p10 at d9 a9 b9 ⊢
  generalize hS10 : S9 ++ [some (.verdict true)] = S10
  have hl10 : S10.length = 23*e+10 := by
    rw [← hS10,List.length_append,hl9]; rfl
  have hg10 : S10.getLast? = some (some (.verdict true)) := by rw [← hS10]; simp
  -- command 10
  obtain ⟨⟨o10,d10⟩,a10,b10⟩ := gs10 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p10 he hia hib hi d9 a9 b9
  have c10 : Calm n e _ (ES10 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c9.finished 10 x2 _ _
  refine along_step hl10 (by
      have hd : (23*e+10)/23 = e := by omega
      have hm : (23*e+10)%23 = 10 := by omega
      simp only [Dispatch.Fixture.commandN,hl10,hd,hm,hg10]
      simp [nle,req]) o10 (fun st => c10.fits d9 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p10 (.start (req e 10)) (envAt (23*e+10+1) [x3])).1 = p11 at d10 a10 b10 ⊢
  generalize hS11 : S10 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])] = S11
  have hl11 : S11.length = 23*e+11 := by
    rw [← hS11,List.length_append,hl10]; rfl
  have hg11 : S11.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) := by rw [← hS11]; simp
  -- command 11
  obtain ⟨⟨o11,d11⟩,a11,b11⟩ := gs11 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p11 he hia hib hi d10 a10 b10
  have c11 : Calm n e _ (ES11 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c10.started 11 x3 _ _
  refine along_step hl11 (by
      have hd : (23*e+11)/23 = e := by omega
      have hm : (23*e+11)%23 = 11 := by omega
      simp only [Dispatch.Fixture.commandN,hl11,hd,hm,hg11]
      simp [nle,req]) o11 (fun st => c11.fits d10 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p11 (.receive (req e 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) (envAt (23*e+11+1) [])).1 = p12 at d11 a11 b11 ⊢
  generalize hS12 : S11 ++ [some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack)))] = S12
  have hl12 : S12.length = 23*e+12 := by
    rw [← hS12,List.length_append,hl11]; rfl
  have hg12 : S12.getLast? = some (some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack)))) := by rw [← hS12]; simp
  -- command 12
  obtain ⟨⟨o12,d12⟩,a12,b12⟩ := gs12 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p12 he hia hib hi d11 a11 b11
  have c12 : Calm n e _ (ES12 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c11.received 11 x3 _ _
  refine along_step hl12 (by
      have hd : (23*e+12)/23 = e := by omega
      have hm : (23*e+12)%23 = 12 := by omega
      simp only [Dispatch.Fixture.commandN,hl12,hd,hm,hg12]
      simp [nle,req]) o12 (fun st => c12.fits d11 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p12 (.finish (req e 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) (envAt (23*e+12+1) [])).1 = p13 at d12 a12 b12 ⊢
  generalize hS13 : S12 ++ [some (.verdict true)] = S13
  have hl13 : S13.length = 23*e+13 := by
    rw [← hS13,List.length_append,hl12]; rfl
  have hg13 : S13.getLast? = some (some (.verdict true)) := by rw [← hS13]; simp
  -- command 13
  obtain ⟨⟨o13,d13⟩,a13,b13⟩ := gs13 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p13 he hia hib hi d12 a12 b12
  have c13 : Calm n e _ (ES13 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c12.finished 11 x3 _ _
  refine along_step hl13 (by
      have hd : (23*e+13)/23 = e := by omega
      have hm : (23*e+13)%23 = 13 := by omega
      simp only [Dispatch.Fixture.commandN,hl13,hd,hm,hg13]
      simp [nle,req]) o13 (fun st => c13.fits d12 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p13 (.start (req e 13)) (envAt (23*e+13+1) [x4])).1 = p14 at d13 a13 b13 ⊢
  generalize hS14 : S13 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])] = S14
  have hl14 : S14.length = 23*e+14 := by
    rw [← hS14,List.length_append,hl13]; rfl
  have hg14 : S14.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) := by rw [← hS14]; simp
  -- command 14
  obtain ⟨⟨o14,d14⟩,a14,b14⟩ := gs14 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p14 he hia hib hi d13 a13 b13
  have c14 : Calm n e _ (ES14 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c13.started 12 x4 _ _
  refine along_step hl14 (by
      have hd : (23*e+14)/23 = e := by omega
      have hm : (23*e+14)%23 = 14 := by omega
      simp only [Dispatch.Fixture.commandN,hl14,hd,hm,hg14]
      simp [nle,req]) o14 (fun st => c14.fits d13 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p14 (.receive (req e 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) (envAt (23*e+14+1) [])).1 = p15 at d14 a14 b14 ⊢
  generalize hS15 : S14 ++ [some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack)))] = S15
  have hl15 : S15.length = 23*e+15 := by
    rw [← hS15,List.length_append,hl14]; rfl
  have hg15 : S15.getLast? = some (some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack)))) := by rw [← hS15]; simp
  -- command 15
  obtain ⟨⟨o15,d15⟩,a15,b15⟩ := gs15 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p15 he hia hib hi d14 a14 b14
  have c15 : Calm n e _ (ES15 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c14.received 12 x4 _ _
  refine along_step hl15 (by
      have hd : (23*e+15)/23 = e := by omega
      have hm : (23*e+15)%23 = 15 := by omega
      simp only [Dispatch.Fixture.commandN,hl15,hd,hm,hg15]
      simp [nle,req]) o15 (fun st => c15.fits d14 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p15 (.finish (req e 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) (envAt (23*e+15+1) [])).1 = p16 at d15 a15 b15 ⊢
  generalize hS16 : S15 ++ [some (.verdict true)] = S16
  have hl16 : S16.length = 23*e+16 := by
    rw [← hS16,List.length_append,hl15]; rfl
  have hg16 : S16.getLast? = some (some (.verdict true)) := by rw [← hS16]; simp
  -- command 16
  obtain ⟨⟨o16,d16⟩,a16,b16⟩ := gs16 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p16 he hia hib hi d15 a15 b15
  have c16 : Calm n e _ (ES16 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c15.finished 12 x4 _ _
  refine along_step hl16 (by
      have hd : (23*e+16)/23 = e := by omega
      have hm : (23*e+16)%23 = 16 := by omega
      simp only [Dispatch.Fixture.commandN,hl16,hd,hm,hg16]
      simp [nle,req]) o16 (fun st => c16.fits d15 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p16 (.start (req e 16)) (envAt (23*e+16+1) [x5])).1 = p17 at d16 a16 b16 ⊢
  generalize hS17 : S16 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])] = S17
  have hl17 : S17.length = 23*e+17 := by
    rw [← hS17,List.length_append,hl16]; rfl
  have hg17 : S17.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) := by rw [← hS17]; simp
  -- command 17
  obtain ⟨⟨o17,d17⟩,a17,b17⟩ := gs17 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p17 he hia hib hi d16 a16 b16
  have c17 : Calm n e _ (ES17 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c16.started 13 x5 _ _
  refine along_step hl17 (by
      have hd : (23*e+17)/23 = e := by omega
      have hm : (23*e+17)%23 = 17 := by omega
      simp only [Dispatch.Fixture.commandN,hl17,hd,hm,hg17]
      simp [nle,req]) o17 (fun st => c17.fits d16 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p17 (.receive (req e 17) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) (envAt (23*e+17+1) [])).1 = p18 at d17 a17 b17 ⊢
  generalize hS18 : S17 ++ [some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack)))] = S18
  have hl18 : S18.length = 23*e+18 := by
    rw [← hS18,List.length_append,hl17]; rfl
  have hg18 : S18.getLast? = some (some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack)))) := by rw [← hS18]; simp
  -- command 18
  obtain ⟨⟨o18,d18⟩,a18,b18⟩ := gs18 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p18 he hia hib hi d17 a17 b17
  have c18 : Calm n e _ (ES18 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c17.received 13 x5 _ _
  refine along_step hl18 (by
      have hd : (23*e+18)/23 = e := by omega
      have hm : (23*e+18)%23 = 18 := by omega
      simp only [Dispatch.Fixture.commandN,hl18,hd,hm,hg18]
      simp [nle,req]) o18 (fun st => c18.fits d17 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p18 (.finish (req e 18) (.val (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) (envAt (23*e+18+1) [])).1 = p19 at d18 a18 b18 ⊢
  generalize hS19 : S18 ++ [some (.verdict true)] = S19
  have hl19 : S19.length = 23*e+19 := by
    rw [← hS19,List.length_append,hl18]; rfl
  have hg19 : S19.getLast? = some (some (.verdict true)) := by rw [← hS19]; simp
  -- command 19
  obtain ⟨⟨o19,d19⟩,a19,b19⟩ := gs19 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p19 he hia hib hi hlt hsp d18 a18 b18
  have c19 : Calm n e _ (ES19 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c18.finished 13 x5 _ _
  refine along_step hl19 (by
      have hd : (23*e+19)/23 = e := by omega
      have hm : (23*e+19)%23 = 19 := by omega
      simp only [Dispatch.Fixture.commandN,hl19,hd,hm,hg19]
      simp [nle,req]) o19 (fun st => c19.fits d18 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p19 (.release (req e 19) (.val [.val 12,.val 13])) (envAt (23*e+19+1) [])).1 = p20 at d19 a19 b19 ⊢
  generalize hS20 : S19 ++ [some (.batch (batchAt e x4 x5))] = S20
  have hl20 : S20.length = 23*e+20 := by
    rw [← hS20,List.length_append,hl19]; rfl
  have hg20 : S20.getLast? = some (some (.batch (batchAt e x4 x5))) := by rw [← hS20]; simp
  -- command 20
  obtain ⟨⟨o20,d20⟩,a20,b20⟩ := gl20 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p20 he hcap hia hib hi d19 a19 b19
  have c20 : Calm n e _ (ES20 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) := c19.released _ _
  refine along_step hl20 (by
      have hd : (23*e+20)/23 = e := by omega
      have hm : (23*e+20)%23 = 20 := by omega
      simp only [Dispatch.Fixture.commandN,hl20,hd,hm,hg20]
      simp [nle,eq1]) o20 (fun st => c20.fits d19 (st _) (st _) hlt hn (by omega) _ nofun) ?_
  generalize (Process.next C6 p20 (.revoke) (envAt (23*e+20+1) [])).1 = p21 at d20 a20 b20 ⊢
  generalize hS21 : S20 ++ [none] = S21
  have hl21 : S21.length = 23*e+21 := by
    rw [← hS21,List.length_append,hl20]; rfl
  have hg21 : S21.getLast? = some (none) := by rw [← hS21]; simp
  -- command 21
  obtain ⟨⟨o21,d21⟩,a21,b21⟩ := gl21 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p21 he hcap hia hib hi d20 a20 b20
  refine along_step hl21 (by
      have hd : (23*e+21)/23 = e := by omega
      have hm : (23*e+21)%23 = 21 := by omega
      simp only [Dispatch.Fixture.commandN,hl21,hd,hm,hg21]
      simp [nle,nlt1]) o21 (fun _ => trivial) ?_
  generalize (Process.next C6 p21 (.close) (envAt (23*e+21+1) [])).1 = p22 at d21 a21 b21 ⊢
  generalize hS22 : S21 ++ [none] = S22
  have hl22 : S22.length = 23*e+22 := by
    rw [← hS22,List.length_append,hl21]; rfl
  have hg22 : S22.getLast? = some (none) := by rw [← hS22]; simp
  -- command 22
  obtain ⟨⟨o22,d22⟩,a22,b22⟩ := gl22 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p22 he hcap hia hib hi d21 a21 b21
  refine along_step hl22 (by
      have hd : (23*e+22)/23 = e := by omega
      have hm : (23*e+22)%23 = 22 := by omega
      simp only [Dispatch.Fixture.commandN,hl22,hd,hm,hg22]
      simp [nle]) o22 (fun _ => trivial) ?_
  generalize (Process.next C6 p22 (.close) (envAt (23*e+22+1) [])).1 = p23 at d22 a22 b22 ⊢
  generalize hS23 : S22 ++ [none] = S23
  have hl23 : S23.length = 23*e+23 := by
    rw [← hS23,List.length_append,hl22]; rfl
  have hg23 : S23.getLast? = some (none) := by rw [← hS23]; simp
  trivial

open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch Host.HashBridge

theorem next_length (v0 v1 v2 : Draw) :
    (nextSeed (bytes 2192 v0) (bytes 2192 v1) (bytes 2192 v2)).length = 2272 := by
  rw [next_seed]; exact pack_length _ (unpack_good _) (heir_roots _ _ _)

/-- From the boundary of the epoch `e`, or from the end of the last epoch, whatever is sampled. -/
theorem epochs_along (n : Nat) (adm : Adm n) {j : Nat} (cs : WC.Tape (Coins 6 0) j) : ∀ (e : Nat) (p : Process)
    (pre : List (Option Shown)) (seed : Bytes), e ≤ n → pre.length = 23*e →
    (e < n → seed.length = 2272 ∧ Desc e (startN n e seed) p ∧ FarN e p) →
    Along C6 FitsStill p ((Dispatch.driver (Dispatch.Fixture.fixedN n)).script C6
      (Dispatch.supply Dispatch.Fixture.slots cs) p pre) := by
  induction cs with
  | nil => intros; trivial
  | cons c cs ih =>
    intro e p pre seed hen hl h
    rw [Dispatch.supply]
    by_cases hlt : e < n
    · obtain ⟨len, d, f⟩ := h hlt
      have hn : 21 * n + 2 < 2^63 := adm.2
      have he : 21 * e + 23 < 2^63 := by omega
      have hm : markAt e ≤ 2 := by cases e <;> simp [markAt]
      have f2 := f (e+2) (Nat.le_refl _)
      obtain ⟨v0,v1,v2,v3,v4,v5,zs,rfl⟩ := coins_six c
      rw [words_six, words_nil]
      refine BCRun.Final.along_append _ _ _ _ _ ?_ ?_
      · by_cases hr : e + 1 < n
        · exact epoch_along n e (e+2) (iaOf e) (ibOf e) (priorOf e) (pendOf e) (ownOf e) (markAt e) (spentN e) seed
            _ _ _ _ _ _ len (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _)
            p pre hl he hn hm hr (ia_ne e) (ib_ne e) (Nat.le_refl _) (pend_lt e) (spent_lt e) d f2 f2
        · exact last_along n e (e+2) (iaOf e) (ibOf e) (priorOf e) (pendOf e) (ownOf e) (markAt e) (spentN e) seed
            _ _ _ _ _ _ len (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _)
            p pre hl he hn hm (by omega) (ia_ne e) (ib_ne e) (Nat.le_refl _) (pend_lt e) (spent_lt e) d f2 f2
      · intro q hq _
        obtain ⟨p',adv,nxt⟩ := hostRunN n e adm hlt seed _ _ _ _ _ _ len (bytes_len 2192 v0) (bytes_len 2192 v1)
          (bytes_len 2192 v2) (bytes_len 2192 v3) (bytes_len 2192 v4) (bytes_len 2192 v5) p pre hl d f
        rw [adv] at hq
        subst hq
        exact ih (e+1) p' _ _ hlt (by rw [List.length_append, hl, outs_lengthN]; omega)
          fun h => ⟨next_length v0 v1 v2, nxt h⟩
    · have hs := stoppedN n pre (by omega)
      have k : ∀ ws : List (List Bytes), (Dispatch.driver (Dispatch.Fixture.fixedN n)).script C6 ws p pre = [] := fun ws => by
        cases ws with
        | nil => rfl
        | cons w ws => simp only [Peer.script, hs]
      rw [k]; trivial

/-- The numbers with which the pair of the fixed client is provisioned are accepted, for every admissible number of epochs and
every seed. -/
theorem _root_.BCRun.Final.client_boot (n : Nat) (adm : Adm n) (seed : Bytes) :
    BCRun.Final.BootFits (withSeed (Dispatch.Fixture.bootN n) seed) := by
  have h := adm.1
  have k := adm.2
  refine ⟨⟨Nat.one_ne_zero, (by decide : 2 ≠ 0)⟩, ?_, (by decide : 5 ≤ 20), (by decide : 5 ≤ 24), (by decide : 24 < 9223372036854775808)⟩
  show Host.Allot 24 0 20 n
  unfold Host.Allot; omega

/-- **The run of the fixed client stays inside the numbers.** For every admissible number `n` of epochs, every seed of 2272 bytes, over
which `score` counts, and every tape: `Fits` holds for the process and the command at each command that the client issues, provided
that no store waits under a staging name there (`Still`; undisturbed histories give it). -/
theorem _root_.BCRun.Final.client_fits (n : Nat) (adm : Adm n) (seed : Bytes) (len : seed.length = 2272) {j : Nat}
    (cs : WC.Tape (Coins 6 0) j) :
    let p := Execution.Boot.process (withSeed (Fixture.bootN n) seed)
    Along C6 FitsStill p ((driver (Fixture.fixedN n)).script C6 (supply Fixture.slots cs) p []) := by
  have h2 : n < 2^63 := by have := adm.2; omega
  exact epochs_along n adm cs 0 _ [] seed (Nat.zero_le _) rfl fun _ =>
    ⟨len, (boot_okN n seed len adm.1 h2 2 (Nat.le_refl _)).1, fun i hi => (boot_okN n seed len adm.1 h2 i hi).2⟩

/-- The keys of the game are such seeds. -/
theorem _root_.BCRun.Final.key_length {k : Full} (hk : k ∈ fullKeys) : (Host.Transfer.pack k).length = 2272 :=
  pack_length k (support_full k hk) (root_support k hk)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
