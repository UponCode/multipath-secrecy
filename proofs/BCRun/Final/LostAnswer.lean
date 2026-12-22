import BCRun.Final.Counted
import BCRun.Fast

set_option autoImplicit false

/-!
**A concrete history with the `settle` that Counted.lean is about**, computed on both sides.

A pair is provisioned, the controller is opened, and four rounds deliver the first four blocks. Then Alice starts the block 12, Bob receives it, and
his answer does not reach Alice. She calls `settle`. Bob has accepted the block, so `Settles` fails here. After it one more round follows.

The primitives are a toy: they return byte strings of the right widths and hide nothing. The history is about counts, not about secrecy.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Bytes Crypto Shown Command Loose Request Undisturbed Env Process)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)
namespace Final.LostAnswer

/-- Byte strings of the right widths, without any secret. -/
def toy : Crypto where
  roundTag _ _ _ := List.replicate 16 7
  ticket _ _ _ _ _ _ _ := List.replicate 1044 1
  secret x := x.take 2272
  receiptKey x := (x.drop 2272).take 736
  receiptMasks x := x.drop 3008
  receipt _ _ _ _ _ _ := List.replicate 64 3
theorem toy_shapes : Host.Shapes toy where
  ticket := by intros; exact List.length_replicate
  receiptKey := by intro p h; simp only [toy, List.length_take, List.length_drop, h]; rfl
  receiptMasks := by intro p h; simp only [toy, List.length_drop, h]
  receipt := by intros; exact List.length_replicate

/-- Undisturbed surroundings with one sample and with tokens that nobody else gets. -/
def calm (n width : Nat) : Env := ⟨[], [List.replicate width 9], (List.range 32).map (32 * n + ·), []⟩
theorem calm_undisturbed (n width : Nat) : Undisturbed (calm n width) := ⟨nofun, nofun⟩
def pair : Boot := ⟨1, 2, 24, 24, 20, 4, calm 0 2272⟩
/-- The request with the serial number `n`. -/
def ask (n : Nat) : Loose Request := .val ⟨.val 1, .val 1, .val 2, .val 0, .val (n : Int)⟩

/-- What a client does next: `n` is the serial number of its request, and it has the last shown result. -/
abbrev Move := Nat → Option Shown → Command
def start : Move := fun n _ => .start (ask n)
def receive : Move := fun n x => .receive (ask n) (match x with | some (.frames f) => .val (f.map .val) | _ => .other)
def finish : Move := fun n x => .finish (ask n) (match x with | some (.reply (some b)) => .val b | _ => .other)
/-- The block 12 of the session with the label 24. -/
def settle : Move := fun n _ => .settle (ask n) (.val ⟨.val 24, .val 0, .val 12⟩) (.val false)
/-- The commands of a client that starts at the process and with the result `x`. -/
def play : List Move → Nat → Process × Option Shown → List Call
  | [], _, _ => []
  | m :: ms, n, x => (m n x.2, calm n 2192) :: play ms (n + 1) (x.1.next toy (m n x.2) (calm n 2192))

def rounds : Nat → List Move
  | 0 => []
  | k + 1 => start :: receive :: finish :: rounds k
/-- Up to the answer that is lost. -/
def before : List Call := play ((fun _ _ => .construct (.val 1)) :: (rounds 4 ++ [start, receive])) 0 (pair.process, none)
/-- The process of the translation in which `settle` is called, and the command. -/
def now : Process := (Host.Execution.trace toy pair.process before).1
def again : Command := settle 15 none
/-- `settle`, and one more round. -/
def whole : List Call := before ++ play (settle :: rounds 1) 15 (now, none)

/-- The change counts of Alice and Bob. -/
def marks (w : World) : Option Nat × Option Nat := ((w.store ⟨.alice, 0⟩).map (·.mark), (w.store ⟨.bob, 0⟩).map (·.mark))
theorem marks_of {a w : World} (f : Files a w) : marks a = marks w := by unfold marks; rw [f.store]
/-- The name of the block that Alice waits for, and Bob's floor. -/
def names (w : World) : Option Nat × Option Nat :=
  ((w.store ⟨.alice, 0⟩).map (·.dev.outstanding), (w.store ⟨.bob, 0⟩).map (·.dev.floor))

theorem now_reached : Reached toy now := ⟨pair, before, rfl⟩
/-- Computed by the kernel, in one go. -/
private theorem now_computed : (Fits now again ∧ Free now again ∧ ¬ Settles now again ∧ now.live = true ∧ names now.world = (some 12, some 12)) ∧
    marks now.world = (some 11, some 7) ∧
    marks (now.next toy again (counted now again (calm 15 2192))).1.world = (some 12, some 8) ∧
    marks (now.next toy again (calm 15 2192)).1.world = (some 12, some 7) := by decide +kernel
/-- **All conditions of `step_counted` hold here, and `Settles` does not.** -/
theorem now_open : Fits now again ∧ Free now again ∧ ¬ Settles now again ∧ now.live = true ∧ names now.world = (some 12, some 12) :=
  now_computed.1
/-- The translation: before `settle`, after it in the counted surroundings, and after it in the undisturbed ones. There Bob's count is one too
small. -/
theorem now_marks : marks now.world = (some 11, some 7) ∧
    marks (now.next toy again (counted now again (calm 15 2192))).1.world = (some 12, some 8) ∧
    marks (now.next toy again (calm 15 2192)).1.world = (some 12, some 7) := now_computed.2

/-- **The bytecode raises Bob's count**: from every process of the bytecode that `now` represents, `settle` ends with Alice's count 12 and
Bob's count 8. -/
theorem now_bytecode (d : Nat) {z : Proc} (h : Same z now) :
    marks (step toy (call toy (d + deep)) rootV registryV z (calm 15 2192) again).1.st.world = (some 12, some 8) := by
  refine Eq.trans (marks_of ?_) now_marks.2.1
  exact (step_counted toy toy_shapes d h now_reached _ (calm_undisturbed 15 2192) again now_open.1 now_open.2.1).2.2.files

instance decAlong {C : Crypto} {P : Process → Command → Prop} [∀ p c, Decidable (P p c)] : ∀ (p : Process) (cs : List Call), Decidable (Along C P p cs)
  | _, [] => isTrue trivial
  | p, (c, e) :: cs => have := decAlong (C := C) (P := P) (p.next C c e).1 cs; inferInstanceAs (Decidable (P p c ∧ Along C P (p.next C c e).1 cs))

theorem whole_calm : ∀ x ∈ whole, Undisturbed x.2 := by
  have go : ∀ (ms : List Move) (n : Nat) (x : Process × Option Shown), ∀ y ∈ play ms n x, Undisturbed y.2 := by
    intro ms
    induction ms with
    | nil => exact fun _ _ _ h => nomatch h
    | cons m ms ih =>
      intro n x y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact calm_undisturbed ..
      · exact ih _ _ y hy
  intro x hx
  rcases List.mem_append.mp hx with k | k
  · exact go _ _ _ x k
  · exact go _ _ _ x k
private theorem whole_computed : (BootFits pair ∧ Along toy Fits pair.process (countedAll toy pair.process whole)) ∧
    marks (Host.Execution.trace toy pair.process (countedAll toy pair.process whole)).1.world = (some 14, some 9) ∧
    marks (Host.Execution.trace toy pair.process whole).1.world = (some 14, some 8) := by decide +kernel
/-- The numbers fit at every process of the history. -/
theorem whole_fits : BootFits pair ∧ Along toy Fits pair.process (countedAll toy pair.process whole) := whole_computed.1
/-- The marks at the end, in the counted surroundings and in the undisturbed ones: the difference stays. -/
theorem whole_marks : marks (Host.Execution.trace toy pair.process (countedAll toy pair.process whole)).1.world = (some 14, some 9) ∧
    marks (Host.Execution.trace toy pair.process whole).1.world = (some 14, some 8) := whole_computed.2
/-- **The whole history in the bytecode**: provisioning, 19 commands with this `settle` in the middle. It ends with the marks of the counted
surroundings. In the surroundings of the bytecode itself the translation has another mark (`whole_marks`): here the condition `Settles` of
`history_exact` fails, and so does its conclusion. -/
theorem whole_bytecode (d : Nat) : marks (outcome toy (call toy (d + deep)) pair whole).1.st.world = (some 14, some 9) := by
  have f : ∀ cs, Along toy Fits pair.process cs → Along toy FitsStill pair.process cs := fun cs =>
    along_mono (P := Fits) (Q := FitsStill) (fun _ _ h _ => h) cs
  refine Eq.trans (marks_of ?_) whole_marks.1
  exact (history_counted toy toy_shapes d pair whole whole_fits.1 (calm_undisturbed 0 2272) whole_calm (f _ whole_fits.2)).2.2.2.files

/-! The same without a theorem: the machine runs the bytecode of the 19 commands, and the marks and the block names are compared with the translation. -/

/-- The world after the bytecode of the whole history, by the fast evaluator that also runs the scripts for the comparison with CPython. -/
def ran : World := (outcome toy (BCRun.fast toy 100000000 14) pair whole).1.st.world
def counting : World := (Host.Execution.trace toy pair.process (countedAll toy pair.process whole)).1.world
#guard marks ran = (some 14, some 9) ∧ marks counting = marks ran ∧ names counting = names ran

/-! ### A block that Bob has only fenced

`Settles` fails in a second way: Bob has not received the block, but an earlier `settle` has fenced its name, and its process was lost before Alice's
part. A new controller calls `settle` again. -/

/-- The block 12 is started and does not reach Bob. -/
def sent : List Call := play ((fun _ _ => .construct (.val 1)) :: (rounds 4 ++ [start])) 0 (pair.process, none)
/-- `settle` loses its process at the operation 80, between the two parts, and the controller is opened again. -/
def fenced : Process :=
  let e : Env := {calm 14 2192 with faults := List.replicate 80 .none ++ [.die]}
  (((Host.Execution.trace toy pair.process sent).1.next toy (settle 14 none) e).1.next toy (.construct (.val 1)) (calm 15 2192)).1
#guard Settles (Host.Execution.trace toy pair.process sent).1 (settle 14 none)
#guard fenced.live ∧ names fenced.world = (some 12, some 12) ∧ Fits fenced again ∧ Free fenced again ∧ ¬Settles fenced again

/-! ### The conditions of `online_counted` on the bytes of profile 6 -/

/-- A peer that makes the moves of `whole`: it reads the last result only. -/
def peer6 : BCRun.Peer :=
  let ms : List Move := (fun _ _ => .construct (.val 1)) :: (rounds 4 ++ [start, receive, settle] ++ rounds 1)
  ⟨fun seen => (ms[seen.length]?).map fun m => (m seen.length seen.getLast?.join, calm seen.length 2192)⟩
def words6 : List (List Bytes) :=
  (List.range 30).map fun i => [(List.range 2192).map fun j => UInt8.ofNat (31 * i + 7 * j + i * j)]
def calls6 : List Call := countedScript _root_.profile6 peer6 words6 pair.process []
/-- With the numbers of this run, which the next line computes, all conditions of `online_counted` hold. -/
theorem peer6_same (d : Nat) (f : Along _root_.profile6 Fits pair.process calls6) :
    (online (d + deep) rootV registryV peer6 pair words6).2 = (Host.Execution.trace _root_.profile6 pair.process calls6).2 := by
  refine (online_counted d peer6 pair words6 whole_fits.1 (calm_undisturbed 0 2272) ?_
    (along_mono (P := Fits) (Q := FitsStill) (fun _ _ h _ => h) _ f)).1
  intro s c e h
  simp only [peer6, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨m, _, _, rfl⟩ := h
  exact calm_undisturbed _ _
#guard @decide (Along _root_.profile6 Fits pair.process calls6) (decAlong _ _) ∧ calls6.length = 19 ∧
  (calls6.filter fun x => x.2.choices ≠ []).length = 1

end Final.LostAnswer
end BCRun
