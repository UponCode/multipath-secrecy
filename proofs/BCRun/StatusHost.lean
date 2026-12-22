import BCRun.StatusVals

set_option autoImplicit false

/-! `Core.status` in the translation: its block only reads, and what it returns. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Store Device Handle Spot Status Word)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The result of the block in the translation. -/
def statusX (h : Handle) (z : Store) : Option Spot × Nat × Nat × Bool × Nat :=
  (outOf h z.dev, z.dev.phase, if h.role = .alice then h.startCap - z.dev.starts else 0, lackOf h z.dev,
    z.dev.answerCap - z.dev.answers)

/-- `status()` of the translation, with the block as it is. -/
def statusBlock (r : Ref) : HM (Option Spot × Nat × Nat × Bool × Nat) := do
  let _ ← Host.Sql.ask r fun d => d.chunks.length
  let options ← Host.Sql.ask r id
  let phase := options.phase
  let label ← Host.attr r Handle.label
  let depth ← Host.attr r Handle.depth
  let pending := if options.outstanding = 0 then none else some (Spot.mk label depth options.outstanding)
  let _ ← Host.Sql.ask r fun d => ((Host.Sql.names d.chunks).filter (12 ≤ ·)).length
  let starts_left := 0
  let missing := false
  let t2 ← Host.attr r Handle.role
  let (starts_left, missing) ← (if (decide (t2 = Role.alice)) then do
      let starts ← Host.Sql.ask r Device.starts
      let t4 ← Host.attr r Handle.startCap
      let starts_left := (t4 - starts)
      let width := 4
      let reserved ← Host.Sql.ask r fun d => ((Host.Sql.names d.chunks).filter fun i => 8 ≤ i && i ≤ 7 + width).length
      let t6 ← (if (decide (reserved < (min width starts))) then
        do
            let t5 ← Host.attr r fun h => !h.pending.isEmpty
            pure (!t5)
        else pure false)
      let t8 ← (if (t6 && !pending.isSome) then
        do
            let t7 ← Host.attr r Handle.closed
            pure (!t7)
        else pure false)
      let missing := t8
      pure (starts_left, missing)
    else do
      pure (starts_left, missing))
  let answers ← Host.Sql.ask r fun d => d.answerCap - d.answers
  pure (pending, phase, starts_left, missing, answers)

/-- The report of the translation. -/
def statusOf (h : Handle) (d : Device) : Status :=
  ⟨stateOf h d.phase (outOf h d), outOf h d, if h.role = .alice then h.startCap - d.starts else 0, d.answerCap - d.answers, lackOf h d⟩

theorem status_eq (r : Ref) : Host.Core.status r = (do
    let x ← Host.Endpoint.step r (statusBlock r)
    let t9 ← Host.attr r Handle.abandoned
    let t10 ← Host.attr r Handle.closed
    let t11 ← Host.attr r Handle.locked
    let t12 ← Host.attr r fun h => !h.pending.isEmpty
    pure ⟨if t9 then .retired else if t10 then .closed else if t11 then .waitingReceipt else if x.2.1 = 2 then .waitingActivation
      else if x.2.1 = 1 then .frozen else if t12 || x.1.isSome then .pending else .open, x.1, x.2.2.1, x.2.2.2.2, x.2.2.2.1⟩) := by
  unfold Host.Core.status statusBlock
  have go : ∀ {α β : Type} (t : HM α) (f g : α → HM β), (∀ x, f x = g x) → (t >>= f) = (t >>= g) :=
    fun t f g h => by rw [funext h]
  refine go _ _ _ fun ⟨p, ph, sl, m, an⟩ => ?_
  funext e w
  simp only [Bind.bind, Pure.pure, Host.attr, Host.memory]
  rcases ha : (w.handle r).abandoned with _ | _ <;> rcases hc : (w.handle r).closed with _ | _ <;>
    rcases hl : (w.handle r).locked with _ | _ <;> by_cases h2 : ph = 2 <;> by_cases h1 : ph = 1 <;>
    simp [h1, h2, hc, hl]

theorem statusBlock_reads (q : Prop) (r : Ref) (w : World) (u : Supply) :
    Reads q (statusBlock r) r w u (statusX (w.handle r)) := by
  unfold statusBlock
  simp only [tr]
  refine ⟨fun x hx => ?_, fun hx => .bind_raised (.fails (by rw [hx]; rfl)), fun nq => .bind_raised (.refused nq),
    fun nq => .bind_died (.lost nq)⟩
  have ho : (fun w : World => Option.map (fun x => (x, w)) (w.store r)) w = some (x, w) := by simp only [hx, Option.map_some]
  have last : ∀ {a b : Option Spot × Nat × Nat × Bool × Nat}, a = b → Runs q (pure a) w u (.ok b) w u := fun e => e ▸ .pure _
  refine .bind (.done ho) (.bind (.done ho) (.bind .attr (.bind .attr (.bind (.done ho) (.bind .attr ?_)))))
  by_cases ha : (w.handle r).role = .alice
  · rw [ite_eq_left ha]
    refine .bind (.done ho) (.bind .attr (.bind (.done ho) ?_))
    by_cases h1 : ((Host.Sql.names x.dev.chunks).filter fun i => decide (8 ≤ i) && decide (i ≤ 7 + 4)).length <
        min 4 x.dev.starts
    · rw [ite_eq_left h1]
      refine .bind .attr ?_
      by_cases h0 : x.dev.outstanding = 0 <;> rcases hp : (w.handle r).pending.isEmpty with _ | _ <;>
        simp only [id, h0, ite_true, ite_false, Option.isSome_none, Option.isSome_some, Bool.not_true, Bool.not_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true]
      · refine .bind (.done ho) ?_
        exact last (by simp [statusX, lackOf, outOf, ha, h0, hp])
      · refine .bind .attr ?_
        refine .bind (.done ho) ?_
        exact last (by simp [statusX, lackOf, outOf, ha, h0, hp]; intro _; simpa using h1)
      · refine .bind (.done ho) ?_
        exact last (by simp [statusX, lackOf, outOf, ha, h0, hp])
      · refine .bind (.done ho) ?_
        exact last (by simp [statusX, lackOf, outOf, ha, h0, hp])
    · rw [ite_eq_right h1]
      refine .bind (.done ho) ?_
      exact last (by simp [statusX, lackOf, outOf, ha]; intro h; exact absurd (by simpa using h) h1)
  · rw [ite_eq_right ha]
    refine .bind (.done ho) ?_
    refine last ?_
    simp [statusX, lackOf, outOf, ha]

end BCRun
