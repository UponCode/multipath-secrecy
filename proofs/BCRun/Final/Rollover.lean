import BCRun.Final.Commands
import BCRun.Loads
import BCRun.AsideOpen
import BCRun.Raw.offer
import BCRun.Raw.rotate
import BCRun.Raw.handOver
import BCRun.Raw.takeOver
import BCRun.Raw.openWithReceipt
import BCRun.Raw.ctlNew
import BCRun.Raw.epOpen
import BCRun.Raw.provisionPair
import BCRun.Marks

set_option autoImplicit false

/-!
The commands that make or open stores: `offer`, `rotate`, the constructor, provisioning.

What Python tests in undisturbed surroundings at a later stage of a command is collected in `Rolls` and `TurnFits`; Exact.lean proves them
from `Fits`, `Free` and `Shapes`. Without `q` nothing of that is needed.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Bytes Crypto Shown Command Loose Request Lv Tight Zero Wild Nil)
namespace Final

/-- What Python tests in a store that it opens, all together, with room for 8 transactions. -/
def Opens8 (w : World) (r : Ref) : Prop := ∀ z, w.store r = some z → Loads z ∧ Openable 8 z
/-- `raw_epOpen`, from these premises. -/
theorem opens_at {q : Prop} {C : Crypto} {d : Nat} {r : Ref} {m : Nat} {w : World} (h : q → Opens8 w r) : OpensStore q C d 3 r m w :=
  epOpen_opens q C d r m w (fun x z e => Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) (h x z e).2.1) fun x z e => (h x z e).1

/-- The rollover of `r` to the place `p` in the world `w`: the premises of `raw_handOver` and `raw_takeOver` under `q`. -/
structure Rolls (w : World) (r p : Ref) : Prop where
  again : ∀ x o, w.store r = some x → x.dev.record = some o → OneFile w o.place
  first : ∀ x, w.store r = some x → x.dev.record = none → (w.handle r).depth + 1 < (w.handle r).sessionCap → RollFits r p w x

theorem read_back {w w1 : World} {r : Ref} (k : OnlyRead r w w1) {y : Store} (h : w1.store r = some y) :
    ∃ x, w.store r = some x ∧ y.dev = x.dev := by
  obtain ⟨x, hx, _⟩ := k.side.caps y h
  obtain ⟨m, hm⟩ := k.store x hx
  rw [hm] at h; cases h
  exact ⟨x, hx, rfl⟩
theorem _root_.BCRun.OnlyRead.one {w w1 : World} {r p : Ref} (k : OnlyRead r w w1) (hp : p ≠ r) (h : OneFile w p) : OneFile w1 p :=
  ⟨by rw [k.side.stagedAnchor, k.side.anchor p hp]; exact h.anchor, by rw [k.side.staged, k.side.store p hp]; exact h.store⟩
theorem Rolls.keep {w w1 : World} {r p : Ref} (h : Rolls w r p) (f : ∀ x o, w.store r = some x → x.dev.record = some o → o.place ≠ r)
    (k : OnlyRead r w w1) : Rolls w1 r p := by
  constructor
  · intro y o hy ho
    obtain ⟨x, hx, e⟩ := read_back k hy
    rw [e] at ho
    exact k.one (f x o hx ho) (h.again x o hx ho)
  · intro y hy ho l
    obtain ⟨x, hx, e⟩ := read_back k hy
    rw [e] at ho
    have c := k.conf
    obtain ⟨z, hz, g⟩ := (h.first x hx ho (by rw [← config_depth c, ← config_sessionCap c]; exact l)).keep hx k
    rw [hy] at hz; cases hz; exact g

section
variable {q : Prop} {C : Crypto} {d : Nat} {w : World} {r p : Ref} {a : Adr}

theorem hands (f : ∀ x o, w.store r = some x → x.dev.record = some o → o.place ≠ r) (l : q → a.loaded = 0) (h : q → Rolls w r p) :
    HandsOver q C (d + 1) 7 r a p w := by
  intro y s1 w1 m m1 hq f1 e ht hj hm k
  exact raw_handOver q C d y s1 w1 r a m m1 hq f1 e p ht hj l hm
    (fun y o hy ho => by obtain ⟨x, hx, e⟩ := read_back k hy; exact f x o hx (e ▸ ho))
    (fun x => ((h x).keep f k).again) fun x => ((h x).keep f k).first
theorem takes (S : q → Host.Shapes C) (f : ∀ x o, w.store r = some x → x.dev.record = some o → o.place ≠ r) (l : q → a.loaded = 0)
    (h : q → Rolls w r p) (t : Bytes) : TakesOver q C (d + 1) 6 r a t p w := by
  intro y s1 w1 m m1 hq f1 e ht hj hm k
  exact raw_takeOver q C d y s1 w1 r a m m1 hq f1 e t p ht hj l hm S
    (fun y o hy ho => by obtain ⟨x, hx, e⟩ := read_back k hy; exact f x o hx (e ▸ ho))
    (fun x => ((h x).keep f k).again) fun x => ((h x).keep f k).first
theorem unlocks {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} (T : Tight κ θ w)
    (h : q → ∀ x o, w.store r = some x → x.dev.opening = some o → ReceiptFits (w.handle r).label x.dev o) (t : Bytes) (n : Nat) :
    Unlocks q C (d + 1) 1 r a t n w := by
  intro y s1 w1 m m1 hq f1 e ht hj hm k
  refine raw_openWithReceipt q C (d + 2) y s1 w1 r a m m1 hq f1 e ht hm t n (fun y o hy ho => ?_) fun g y o hy ho => ?_
  · obtain ⟨x, hx, e⟩ := read_back k hy
    rw [e] at ho
    exact left_of T r x o hx ho
  · obtain ⟨x, hx, e⟩ := read_back k hy
    rw [e] at ho ⊢
    rw [config_label k.conf]
    exact h g x o hx ho
end

/-- `Core.__init__` leaves the stores of all other endpoints alone. -/
theorem opened_other {q : Prop} {w w1 : World} {r p : Ref} {n : Nat} (g : Gave q (Host.Core.open r n) () w w1) (h : p ≠ r) :
    w1.store p = w.store p := by
  have k := Host.Own.coreOpen r n
  unfold Host.Aside at k
  exact (Gave.sat g (k w)).store p h
/-- What the bytecode tests in undisturbed surroundings at the stages of `rotate`, which begins at `w`. -/
structure TurnFits (q : Prop) (C : Crypto) (req : Loose Request) (D : Nat) (w : World) : Prop where
  hand : ∀ t w1, Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w (.read t) w1 → Rolls w1 ⟨.alice, D⟩ ⟨.alice, D + 1⟩
  take : ∀ t w1, Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w (.ready t) w1 → Rolls w1 ⟨.bob, D⟩ ⟨.bob, D + 1⟩
  opens : ∀ w1, Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w .taken w1 →
    Opens8 w1 ⟨.alice, D + 1⟩ ∧ Opens8 w1 ⟨.bob, D + 1⟩
  receipt : ∀ w1 w2 w3, Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w .taken w1 →
    Gave q (Host.Core.open ⟨.alice, D + 1⟩ 0) () w1 w2 → Gave q (Host.Core.open ⟨.bob, D + 1⟩ 0) () w2 w3 →
    ∀ x o, w3.store ⟨.alice, D + 1⟩ = some x → x.dev.opening = some o → ReceiptFits (w3.handle ⟨.alice, D + 1⟩).label x.dev o

section
variable {q : Prop} {C : Crypto} {d : Nat}

theorem ok_offer (req : Loose Request)
    (F : q → ∀ w, Reached C ⟨w, true⟩ → Fine ⟨w, true⟩ (.offer req) → ∀ w1, Gave q (Host.Controller.authorize req) () w w1 →
      Rolls w1 ⟨.alice, w.ctl.depth⟩ ⟨.alice, w.ctl.depth + 1⟩) :
    Ok q C (call C (d + 9)) Fine (.offer req) := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  have k := raw_offer q C (d + 2) 7 s w m hq f a na nb ct (ready_of t la lb r (fun x => ((hf x).fits rfl).1) (by decide) (by decide)) req
    fun w1 g => by
      have T := (Gave.tight (ρ := Nil) g (Host.Solid.authorize _) r.tight (fun _ => nofun)).1
      rw [ct.wa]
      exact hands (d := d + 1) (apart_of T _) (fun _ => la) fun x => F x w r (hf x) w1 g
  rw [t] at k
  exact shows k (fun x v s' w' e => ⟨by rw [e.1]; simp only [shownOf, bytesV, bytesOf, decB_encB, Option.map_some], e.2.kept t⟩)
    fun _ _ e => e.kept t

theorem ok_rotate (S : q → Host.Shapes C) (req : Loose Request) (ticket : Loose Bytes)
    (F : q → ∀ w, Reached C ⟨w, true⟩ → Fine ⟨w, true⟩ (.rotate req ticket) → TurnFits q C req w.ctl.depth w) :
    Ok q C (call C (d + 9)) Fine (.rotate req ticket) := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  have up : ∀ r : Ref, Host.Solid.Up (Zero (Host.sold w)) r := fun _ h => h.elim
  have k := raw_rotate q C (d + 3) 7 6 1 3 noYield s w m hq f a na nb ct
    (ready_of t la lb r (fun x => ((hf x).fits rfl).1) (by decide) (by decide)) (fun x => ((hf x).fits rfl).1.1) req ticket
    (by
      rw [ct.wa, ct.wb]
      exact fun t w1 g => hands (d := d + 2) (apart_of (Turn.tight (up _) (up _) g r.tight) _) (fun _ => la) fun x => (F x w r (hf x)).hand t w1 g)
    (by
      rw [ct.wa, ct.wb]
      exact fun t w1 g => takes (d := d + 2) S (apart_of (Turn.tight (up _) (up _) g r.tight) _) (fun _ => lb) (fun x => (F x w r (hf x)).take t w1 g) t)
    (by
      rw [ct.wa, ct.wb]
      intro w1 g
      have T1 := Turn.tight (up _) (up _) g r.tight
      have o := fun x => (F x w r (hf x)).opens w1 g
      have o2 : ∀ w2, Gave q (Host.Core.open ⟨.alice, w.ctl.depth + 1⟩ 0) () w1 w2 → q → Opens8 w2 ⟨.bob, w.ctl.depth + 1⟩ := by
        intro w2 g2 x z e
        exact (o x).2 z (((opened_other g2 (by simp)).symm.trans e))
      exact ⟨opens_at fun x => (o x).1, fun x z e => ((o x).1 z e).2, fun w2 g2 => opens_at (o2 w2 g2), fun x w2 g2 z e => (o2 w2 g2 x z e).2,
        fun w2 w3 a t n g2 g3 => by
          have T2 := (Gave.opens (ρ := Nil) g2 (.inl rfl) T1 (fun _ => nofun)).1
          have T3 := (Gave.opens (ρ := Nil) g3 (.inl rfl) T2 (fun _ => nofun)).1
          exact unlocks (d := d + 2) T3 (fun x => (F x w r (hf x)).receipt w1 w2 w3 g g2 g3) t n⟩)
  rw [t] at k
  exact shows k (fun x v s' w' e => ⟨by rw [e.1]; rfl, ⟨e.2.ct, e.2.files, e.2.grow.txns.trans t⟩⟩)
    fun _ _ e => ⟨e.ct, e.files, e.grow.txns.trans t⟩
end

section
variable {q : Prop} {C : Crypto} {d : Nat}

theorem allotted_of {label depth starts cap : Nat} (h : Host.Allot label depth starts cap) : Allotted label depth starts cap := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h; exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
/-- Every test of `Endpoint.__init__`: widths from `Sized`, names, positions and phases from `Tight`, and four numbers. -/
theorem loads_of {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {w : World} {r : Ref} {z : Store} (S : Host.Sized C w) (T : Tight κ θ w)
    (e : w.store r = some z) (al : Host.Allot z.dev.label z.dev.depth z.dev.startCap z.dev.sessionCap) (st : z.dev.starts ≤ z.dev.startCap)
    (gen : z.generation + 1 < 9223372036854775808) : Loads z := by
  have a := S.store r z e
  have b := (T.store r z e).dev
  refine ⟨a.dev.roundKey, a.dev.dataKey, allotted_of al, st, b.floor, ?_, ?_, ?_, gen, fun x m => (b.names x m).2⟩
  · rw [a.role]; exact b.phase
  · rw [a.role]; exact b.out
  · intro h x m
    have := a.dev.recovery x m
    rwa [← a.role, h] at this
/-- A reached store whose numbers fit. -/
theorem Reached.loads {p : Host.Process} (h : Reached C p) {r : Ref} {z : Store} (e : p.world.store r = some z) (f : StoreFits z) :
    Loads z ∧ Openable 8 z := by
  obtain ⟨al, c1, c2, m, g, _⟩ := f
  exact ⟨loads_of h.sized h.tight e al (h.bounded.1 r z e).1 g,
    by omega, ⟨al.2.1, al.1⟩, ⟨c1.1, Nat.le_of_lt_succ c1.2⟩, c2.1, Nat.le_of_lt_succ c2.2⟩

theorem opens_controller (n : Loose Nat) : Opens q C (call C (d + 9)) Fine n := by
  intro p w0 e f0 r hq hf
  have fl : Files (((fresh w0 .live).setEnv e)).world p.world.lost := ⟨f0.store, f0.anchor, f0.staged, f0.stagedAnchor, f0.policy, f0.site⟩
  have so : Sound p.world.lost := r.sound
  have k := raw_newController q C (d + 3) 3 ((fresh w0 .live).setEnv e) p.world.lost rfl hq fl nofun n (fun _ => so)
    (fun x y hy => by
      have := Each.at_ (hf x).fits (show p.world.policy = some y from hy)
      exact ⟨this.1, this.2.1⟩)
    fun x hx w1 hw => by
      have st : ∀ r, w1.store r = p.world.store r := fun r => by rw [hw]; rfl
      have o : q → Opens8 w1 ⟨.alice, x.epoch⟩ ∧ Opens8 w1 ⟨.bob, x.epoch⟩ := fun g => by
        have := Each.at_ (hf g).fits (show p.world.policy = some x from hx)
        exact ⟨fun z hz => r.loads ((st _).symm.trans hz) (this.2.2.1.1.at_ ((st _).symm.trans hz)),
          fun z hz => r.loads ((st _).symm.trans hz) (this.2.2.2.1.at_ ((st _).symm.trans hz))⟩
      have o2 : ∀ w2 w3 : World, Gave q (Host.Core.open ⟨.alice, x.epoch⟩ x.sender) () w1 w2 → w3 = {w2 with ctl := w3.ctl} →
          q → Opens8 w3 ⟨.bob, x.epoch⟩ := fun w2 w3 g e x' z hz => by
        refine (o x').2 z ?_
        rw [← opened_other g (p := ⟨.bob, x.epoch⟩) (by simp), ← hz, e]
      exact ⟨opens_at fun g => (o g).1, fun g z hz => ((o g).1 z hz).2.mono (by decide), fun w2 w3 g e => opens_at (o2 w2 w3 g e),
        fun g w2 w3 g2 e z hz => (o2 w2 w3 g2 e g z hz).2.mono (by decide)⟩
  exact k.imp (fun _ v s' w' ⟨c, na, nb, hv, ct, la, lb, f, t, _⟩ => ⟨c, hv, ⟨⟨na, nb, ct⟩, f, t⟩, la, lb⟩) fun s' w' e => e

theorem boots_pair (b : Host.Execution.Boot) (hq : q → Quiet b.env) (hf : q → BootFits b) :
    Ends q [] (Host.provisionPair b.client b.purpose b.label b.limit b.starts b.sessions) .empty (supply b.env)
      (fun x v s' w' => v = siteV x ∧ Files s'.world w' ∧ s'.txns = []) (fun s' w' => Files s'.world w' ∧ s'.txns = [])
      (callV C (call C (d + 9)) (.obj (.fn .provisionPair)) [rootV, namedV b.client, namedV b.purpose, labelV b.label]
        [(n!"limit", nat b.limit), (n!"starts", nat b.starts), (n!"sessions", nat b.sessions), (n!"registry", registryV)]
        ((fresh noFiles .live).setEnv b.env)) := by
  have k := raw_provisionPair q C (d + 2) 3 noYield ((fresh noFiles .live).setEnv b.env) .empty rfl hq ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    (fun _ => rfl) nofun b.client b.purpose b.label b.limit b.starts b.sessions (fun x => (hf x).bootable) (fun _ => by decide)
    fun r w1 u => opens_at fun x z e => ⟨by
      obtain ⟨role, seed, i, k, l⟩ := u
      rw [k] at e; cases e
      exact Loads.made l (hf x).bootable.numbers, fresh_rows (fun x => (hf x).bootable) (fun _ => by decide) u x z e⟩
  exact k
end
end Final
end BCRun
