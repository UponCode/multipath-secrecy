import BCRun.Final.Known
import BCRun.Final.Show
import BCRun.Final.Fits
import BCRun.Final.History
import BCRun.Raw.ctlStart
import BCRun.Raw.ctlReceive
import BCRun.Raw.ctlFinish
import BCRun.Raw.ctlSettle
import BCRun.Raw.ctlRecover
import BCRun.Raw.release
import BCRun.Raw.revoke
import BCRun.Raw.start
import BCRun.Raw.receiveRound

set_option autoImplicit false

/-!
The raw theorems of the commands that stay in one epoch, in the shape `Ok`. Without `q` every premise is a fact about reached
processes (Known.lean); under `q` the numbers come from `Fits`.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Bytes Crypto Shown Command Loose Request)
namespace Final

/-- The condition of the exact theorems on one command: its numbers fit, the places of the stores that it makes are free, and a `settle`
fences a block that Bob has not accepted. -/
structure Fine (p : Host.Process) (c : Command) : Prop where
  fits : Fits p c
  free : Free p c
  settles : Settles p c

section
variable {α β B : Type} {q : Prop} {txns : List (Nat × Host.Part × World)} {t : HM α} {g : α → β} {w : World} {u : Supply}
  {K : α → B → St → World → Prop} {K' : β → B → St → World → Prop} {E E' : St → World → Prop} {out : Except V B × St}

/-- The result of a program is shown. -/
theorem shows (h : Ends q txns t w u K E out) (hk : ∀ x b s w', K x b s w' → K' (g x) b s w') (he : ∀ s w', E s w' → E' s w') :
    Ends q txns (t >>= fun x => pure (g x)) w u K' E' out := by
  rcases out with ⟨v | b, s⟩
  · rcases h with ⟨m, qu, x, w', r, e⟩ | ⟨m, w', r, e⟩
    · exact .inl ⟨m, qu, x, w', r.bind_raised, he _ _ e⟩
    · exact .inr ⟨m, w', r.bind_died, e⟩
  · obtain ⟨m, qu, x, w', r, e⟩ := h
    exact ⟨m, qu, g x, w', r.bind (.pure _), hk _ _ _ _ e⟩
end

section
variable {q : Prop} {C : Crypto} {s s' : St} {w w' : World} {a : CAdr} {na nb ma mb : Nat}

theorem _root_.BCRun.PostC.kept (h : PostC ma mb a s w s' w') (t : s.txns = []) : Kept a s' w' := ⟨h.ct, h.files, h.grow.txns.trans t⟩

/-- `Ready`, from the numbers of the controller. -/
theorem ready_of (t : s.txns = []) (la : a.a.loaded = 0) (lb : a.b.loaded = 0) (r : Reached C ⟨w, true⟩) (f : q → Steps w)
    (ha : ma ≤ 100) (hb : mb ≤ 100) : Ready q a s w ma mb :=
  ⟨by rw [t]; nofun, by rw [t]; rfl, by rw [t]; rfl, by rw [t]; rfl, fun _ => r.sound, fun x => Nat.lt_of_succ_lt (f x).1,
    fun x => ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left ha _) (f x).2.1.2, Nat.lt_of_le_of_lt (Nat.add_le_add_left hb _) (f x).2.2.2⟩,
    fun _ => la, fun _ => lb⟩

variable {d : Nat}

theorem ok_start (req : Loose Request) : Ok q C (call C (d + 9)) Fine (.start req) := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  have fs : q → Steps w := fun x => (hf x).fits rfl
  have k := raw_ctlStart q C (d + 2) s w m hq f a na nb ct (ready_of t la lb r fs (by decide) (by decide)) req
    (fun x => (fs x).2.1.1.2.2.2.2.2.2.1) (fun p => r.capFits p) (r.answers _) (raw_start q C)
  rw [t] at k
  exact shows k (fun x v s' w' e => ⟨by rw [e.1]; simp only [shownOf, frames_shown, Option.map_some], e.2.kept t⟩) fun _ _ e => e.kept t
theorem ok_receive (req : Loose Request) (fr : Loose (List (Loose Bytes))) : Ok q C (call C (d + 9)) Fine (.receive req fr) := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  have k := raw_ctlReceive q C (d + 2) s w m hq f a na nb ct (ready_of t la lb r (fun x => (hf x).fits rfl) (by decide) (by decide)) req fr
    (raw_receiveRound q C)
  rw [t] at k
  refine shows k (fun x v s' w' e => ⟨?_, e.2.kept t⟩) fun _ _ e => e.kept t
  rw [e.1]
  cases x <;> simp only [shownOf, optB, noneV, bytesV, bytesOf, decB_encB, Option.map_some]
theorem ok_finish (req : Loose Request) (ack : Loose Bytes) : Ok q C (call C (d + 9)) Fine (.finish req ack) := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  have k := raw_ctlFinish q C (d + 2) s w m hq f a na nb ct (ready_of t la lb r (fun x => (hf x).fits rfl) (by decide) (by decide)) req ack
  rw [t] at k
  exact shows k (fun x v s' w' e => ⟨by rw [e.1]; rfl, e.2.kept t⟩) fun _ _ e => e.kept t
theorem ok_settle (req : Loose Request) (p : Loose Host.Position) (z : Loose Bool) : Ok q C (call C (d + 9)) Fine (.settle req p z) := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  have k := raw_ctlSettle q C (d + 3) s w m hq f a na nb ct (ready_of t la lb r (fun x => (hf x).fits rfl) (by decide) (by decide)) req p z
    (r.floor _) (r.out _) fun x za zb ea eb => (((hf x).settles rfl).at_ ea).at_ eb
  rw [t] at k
  refine shows k (fun x v s' w' e => ⟨?_, e.2.kept t⟩) fun _ _ e => e.kept t
  rw [e.1]
  cases x
  · rfl
  · simp only [shownOf, settledV, ite_true]
theorem ok_recover (req : Loose Request) : Ok q C (call C (d + 9)) Fine (.recoverPrefix req) := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  have k := raw_ctlRecover q C (d + 2) s w m hq f a na nb ct (ready_of t la lb r (fun x => (hf x).fits rfl) (by decide) (by decide)) req
  rw [t] at k
  refine shows k (fun x v s' w' e => ⟨?_, e.2.kept t⟩) fun _ _ e => e.kept t
  rw [e.1]
  cases x <;> simp only [shownOf, recoveredV, bytesV, bytesOf, decB_encB, Option.map_some, Option.bind_some]

/-- A batch that `release` returns in a reached process: its identifiers name its label and its blocks, the numbers have their widths. -/
theorem batch_of {req : Loose Request} {ns : Loose (List (Loose Int))} {b : Host.Batch} (r : Reached C ⟨w, true⟩)
    (h : Gave q (Host.Controller.release req ns) b w w') : batchOf (localV b) = some b := by
  have k1 : Host.Sat (Host.Controller.release req ns) w (fun b _ => b.identifiers = Host.keyIds b.label b.names ∧ b.label < 18446744073709551616)
      (fun _ => True) := by
    intro e
    obtain ⟨st, k⟩ := r.bounds
    have := @Host.Bounds.batch C _ _ k (.release req ns) e
    simp only [Host.Process.next, ite_true, Command.run, Bind.bind] at this
    rcases hr : Host.Controller.release req ns e w with ⟨x | _ | _, e', v⟩
    · rw [hr] at this
      exact this rfl
    · trivial
    · trivial
  have k2 := Gave.sat h k1
  have k3 := Gave.sat h ((Host.Solid.release req ns).at_ r.tight fun _ => nofun)
  exact batch_shown b k2.1 k2.2 k3.2.2
theorem ok_release (req : Loose Request) (ns : Loose (List (Loose Int))) : Ok q C (call C (d + 9)) Fine (.release req ns) := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  have k := (raw_release q C (d + 2) s w m hq f a na nb ct (ready_of t la lb r (fun x => (hf x).fits rfl) (by decide) (by decide)) req ns
    (r.room _) (r.room _)).gave
  rw [t] at k
  refine shows k (fun x v s' w' e => ⟨?_, e.1.2.kept t⟩) fun _ _ e => e.kept t
  rw [e.1.1]
  simp only [shownOf, batch_of r e.2, Option.map_some]
theorem ok_revoke : Ok q C (call C (d + 9)) Fine .revoke := by
  rintro _ _ _ ⟨⟩ s w a na nb m hq f ct t la lb r hf
  obtain ⟨n, pc⟩ := ct.pc
  have k := raw_revoke q C (d + 6) noYield s w m hq f (by rw [t]; nofun) a n pc (by rw [t]; rfl) fun _ => r.sound
  rw [t] at k
  exact shows k (fun x v s' w' e => ⟨by rw [e.1]; rfl, ⟨⟨na, nb, ct.paper e.2⟩, e.2.files, e.2.grow.txns.trans t⟩⟩)
    fun _ _ e => ⟨⟨na, nb, ct.paper e⟩, e.files, e.grow.txns.trans t⟩
end
end Final
end BCRun
