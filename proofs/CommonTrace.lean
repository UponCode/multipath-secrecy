import OnwardWire

set_option autoImplicit false

/-!
# The common domain of the two byte machines

The path check is computed from the old run alone. Before exhaustion it checks
that the current name is held once, was not probed earlier and is fresh on a send.
In a mixed trace the earlier machine records a synthetic tag even for a probe.
The projection here retains the visible tag, all decisions and both payouts.
-/

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Bridge

/-- Use the same moves and continuations in the earlier network. -/
def earlier : {b : Cache d w} → {n : Nat} → Net d w m label b n → Live.Net d w m label b n
  | _, _, .done => .done
  | _, _, .step i a next => .step i a fun u z => earlier (next u z)

/-- Live writes a dummy tag into the book at a probe. Its continuation sees zero. -/
def visible : {b : Cache d w} → {n : Nat} → Net d w m label b n → Book d w → Book d w
  | _, _, .done, ys => ys
  | _, _, .step _ _ _, [] => []
  | _, _, .step _ a next, (u,z)::ys =>
    (publicTag a.own u,z)::visible (next (publicTag a.own u) z) ys

theorem visible_log (P : Net d w m label start r) (book : Book d w) :
    logOf P (visible P book) = Live.logOf (earlier P) book := by
  induction P generalizing book with
  | done => rfl
  | step i a next ih =>
    cases book with
    | nil => rfl
    | cons q ys =>
      obtain ⟨u,z⟩ := q
      obtain ⟨o,ba,fix,ans⟩ := a
      cases o <;> simp [visible,logOf,Live.logOf,earlier,stamp,publicTag,ih]

theorem visible_pay (P : Net d w m label start r) (book : Book d w)
    (v : Post.Ballot w) : remotePay (visible P book) v = remotePay book v := by
  induction P generalizing book v with
  | done => rfl
  | step i a next ih =>
    cases book with
    | nil => rfl
    | cons q ys =>
      obtain ⟨u,z⟩ := q
      simp only [visible,remotePay,ih]

theorem visible_local (P : Net d w m label start r) (book : Book d w)
    (v : Post.Ballot w) (xs : Tape (Raw d w) r) :
    localPay xs (visible P book) v = localPay xs book v := by
  induction P generalizing book v with
  | done => rfl
  | step i a next ih =>
    cases xs with
    | cons x xs =>
      cases book with
      | nil => rfl
      | cons q ys =>
        obtain ⟨u,z⟩ := q
        simp only [visible,localPay,ih]

def project (P : Net d w m label start r) (v : PairView d w) : PairView d w :=
  (visible P v.1,v.2)

theorem same_error (P : Net d w m label start r) (v : PairView d w) :
    broken P (project P v) = Live.broken (earlier P) v := by
  apply Bool.eq_iff_iff.mpr
  simp [broken,Live.broken,project,honestSlots,Live.honestSlots,ballot,Live.ballot,
    visible_log,visible_pay]
  exact or_congr Iff.rfl (Iff.symm decide_eq_false_iff_not)

/-- A path condition evaluated on the old byte machine. All requested names before
the cap occur once at Bob and are absent from the list of prior probe names.
The sender cannot start twice under a single name. No outcome equality is assumed. -/
def common (H : Hash d w) (cfg : Config) :
    {b : Cache d w} → {n : Nat} → Net d w m label b n → List (Slot w) →
    Cache d w → Pool w → State w → List Nat → Tape (Raw d w) n → Bool
  | _, _, .done, _, _, _, _, _, .nil => true
  | _, _, .step j a next, prev, buf, store, s, seen, .cons x xs =>
    if atLimit cfg s.checks then true else
    decide ((names s.masks).count j = 1 ∧ j ∉ seen ∧ (a.own = true → fresh j prev = true)) &&
    (if valid (wire cfg) s.checks (names s.masks) (Post.gate j a.own prev) then
      let u := tag H ((maskOf store j).getD 0) x
      let z := window m H cfg label buf s (Post.feed (Post.chosen a u) x)
      match z.outcome with
      | .incomplete => true
      | .complete _ dec =>
        let e := record dec
        common H cfg (next (publicTag a.own u) e) (prev ++ [privateRow a u (reply e) x])
          z.buffer (Post.stage store j x a.own) z.state (if a.own then seen else j::seen) xs
    else true)

theorem same_send (cfg : Config) (s : State w) (extra : Pool w) (prev : List (Slot w))
    (j : Nat) (one : (names s.masks).count j = 1) (new : j ∉ names extra)
    (once : fresh j prev = true) :
    sendable cfg s.checks (names s.masks) (names extra) (ogate j prev) =
      valid (wire cfg) s.checks (names s.masks) (Post.gate j true prev) := by
  simp only [sendable,valid,wire,ogate,Post.gate,once,Bool.true_and,Bool.not_true,
    Bool.false_or]
  split <;> simp [List.count_append,one,List.count_eq_zero_of_not_mem new]

theorem same_probe (cfg : Config) (s : State w) (extra : Pool w) (prev : List (Slot w))
    (j : Nat) (one : (names s.masks).count j = 1) (new : j ∉ names extra) :
    probable cfg s.checks (names s.masks) (names extra) j =
      valid (wire cfg) s.checks (names s.masks) (Post.gate j false prev) := by
  simp [probable,valid,wire,Post.gate,List.count_append,one,List.count_eq_zero_of_not_mem new]

variable (H : Hash d w) (cfg : Config)

/-- Equality through every checked window, including rejected live checks and cap stops. -/
theorem run_common (P : Net d w m label start r) (prev : List (Slot w)) (buf : Cache d w)
    (store : Pool w) (s : State w) (extra : Pool w) (xs : Tape (Raw d w) r)
    (path : common H cfg P prev buf store s (names extra) xs) :
    run H cfg P prev buf store s extra xs =
      let z := Live.run H cfg (earlier P) prev buf store s xs
      (visible P z.1,z.2) := by
  induction P generalizing prev buf store s extra with
  | done => cases xs; rfl
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      cases cap : atLimit cfg s.checks with
      | true =>
        cases own : a.own <;>
          simp [run,earlier,Live.run,own,sendable,probable,valid,wire,cap,visible]
      | false =>
        simp only [common,cap,Bool.false_eq_true,ite_false] at path
        obtain ⟨conditions,path⟩ := Bool.and_eq_true_iff.mp path
        obtain ⟨one,new,once⟩ := of_decide_eq_true conditions
        have live : held s j = true := (held_iff s j).mpr
          (List.count_pos_iff.mp (by rw [one]; decide))
        let u := tag H ((maskOf store j).getD 0) x
        obtain ⟨o,ba,fix,ans⟩ := a
        cases o with
        | true =>
          have eq := same_send cfg s extra prev j one new (once rfl)
          simp only [run,earlier,Live.run,ite_true,eq,Post.chosen,publicTag,live] at path ⊢
          split
          · rename_i ok
            simp only [ok,ite_true] at path
            split
            · rename_i win; rw [win]; rfl
            · rename_i i dec win
              simp only [win] at path
              rw [win]
              exact congrArg (fun z => ((u,record dec)::z.1,z.2))
                (ih u (record dec) _ _ _ _ extra xs path)
          · rfl
        | false =>
          have eq := same_probe cfg s extra prev j one new
          simp only [run,earlier,Live.run,Bool.false_eq_true,ite_false,eq,Post.chosen,
            publicTag,live,ite_true] at path ⊢
          split
          · rename_i ok
            simp only [ok,ite_true] at path
            split
            · rename_i win; rw [win]; rfl
            · rename_i i dec win
              simp only [win,Post.stage,Bool.false_eq_true,ite_false] at path
              let ext := (j,(maskOf s.masks j).getD 0)::extra
              rw [win]
              exact congrArg (fun z => ((0,record dec)::z.1,z.2))
                (ih 0 (record dec) _ _ _ _ ext xs path)
          · rfl

def shared (P : Net d w m label start r) (s : State w) (xs : Tape (Raw d w) r) :=
  common H cfg P [] start s.masks s [] xs

/-- On a shared path both endpoints agree with the earlier execution, including
late first candidates, sender credits and the final receiver reserve. -/
theorem real_common (P : Net d w m label start r) (s : State w) (xs : Tape (Raw d w) r)
    (path : shared H cfg P s xs) :
    real H cfg P s xs = project P (Live.real H cfg (earlier P) s xs) := by
  unfold real Live.real project
  rw [run_common H cfg P [] start s.masks s [] xs path]
  simp only [ballot,Live.ballot,visible_log,visible_local]

theorem verdict_common (P : Net d w m label start r) (s : State w) (xs : Tape (Raw d w) r)
    (path : shared H cfg P s xs) :
    broken P (real H cfg P s xs) =
    Live.broken (earlier P) (Live.real H cfg (earlier P) s xs) := by
  rw [real_common H cfg P s xs path,same_error]

/-- No synthetic tag is present on a path with only sender slots. -/
theorem visible_id (P : Net d w m label start r) (book : Book d w)
    (own : (Live.logOf (earlier P) book).all (·.sent) = true) : visible P book = book := by
  induction P generalizing book with
  | done => rfl
  | step i a next ih =>
    cases book with
    | nil => rfl
    | cons q ys =>
      obtain ⟨u,z⟩ := q
      simp only [earlier,Live.logOf,List.all_cons,stamp,Bool.and_eq_true] at own
      rw [visible,ih _ _ _ own.2]
      simp [publicTag,own.1]

theorem sends_equal (P : Net d w m label start r) (s : State w) (xs : Tape (Raw d w) r)
    (path : shared H cfg P s xs)
    (own : (Live.logOf (earlier P) (Live.real H cfg (earlier P) s xs).1).all (·.sent) = true) :
    real H cfg P s xs = Live.real H cfg (earlier P) s xs := by
  rw [real_common H cfg P s xs path,project,visible_id _ _ own]

open Ledger.Demo

def pair : Net 1 1 1 testLabel [] 2 :=
  Net.step (b := []) 8 (Post.unsolicited (d := 1) rfl 8 (by decide) (by decide) 1) fun _ _ => by
    change Net 1 1 1 testLabel [] 1
    exact Net.step (b := []) 9 (Post.outbound rfl 9 (by decide) (by decide) (3,4) 0
      (Post.echoAt 9)) fun _ _ => .done

def two : Tape (Raw 1 1) 2 := .cons (assemble 23 17 18) (.cons (assemble 44 11 12) .nil)

theorem mixed_path : shared tinyHash ⟨none,true⟩ pair testStock two := by
  decide +kernel

theorem mixed_example :
    let v := real tinyHash ⟨none,true⟩ pair testStock two
    v.2.1.map Option.isSome = [false,true] ∧
      v = project pair (Live.real tinyHash ⟨none,true⟩ (earlier pair) testStock two) :=
  ⟨by decide +kernel, real_common _ _ _ _ _ mixed_path⟩

/-- A probe's internal tag can actually differ, even when both machines continue. -/
theorem projection_needed :
    let hash : Hash 1 1 := fun _ => 2
    let cfg' : Config := ⟨none,true⟩
    shared hash cfg' pair testStock two = true ∧
    (Live.real hash cfg' (earlier pair) testStock two).1.map Prod.fst = [2,2] ∧
    (real hash cfg' pair testStock two).1.map Prod.fst = [0,2] := by
  decide +kernel

/-- A path that consumes a name and then sends it is outside the common domain. -/
theorem excludes_stale :
    shared tinyHash ⟨none,true⟩ (resumeDemo 1) testStock demoTape = false ∧
    (Live.real tinyHash ⟨none,true⟩ (earlier (resumeDemo 1)) testStock demoTape).1.length = 1 ∧
    (real tinyHash ⟨none,true⟩ (resumeDemo 1) testStock demoTape).1.length = 3 := by
  decide +kernel

end Bridge
end Retry.Renewal.Onward
