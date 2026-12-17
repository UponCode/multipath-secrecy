import HostIssue

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-! The site function is the proved ledger transaction, and the policy steps. -/

variable {C : Crypto} {w : World} {st : State}

theorem publish_rule {a b c d e : Nat} (h : ¬ rule Dispatch.publishDecision a b c d e = 0) :
    a = 0 ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e := by
  unfold rule at h
  rw [Dispatch.compile_correct] at h
  simp only [Dispatch.publishDecision,Dispatch.run,Dispatch.Term.read] at h
  by_cases h1 : 0 < a <;> by_cases h2 : 0 < b <;> by_cases h3 : 0 < c <;> by_cases h4 : 0 < d <;>
    by_cases h5 : 0 < e <;> simp [h1,h2,h3,h4,h5] at h ⊢ <;> omega

theorem toNat_pos {b : Bool} (h : 0 < b.toNat) : b = true := by cases b <;> simp_all

/-- What a successful call of the site function asked for. -/
def asked (epoch serial : Nat) (marks : Nat × Nat) (publish revoke : Bool) (owner : Nat) (claim : Bool)
    (expected : List Nat) (successor : Nat) (names : List Nat) : Commit.Request :=
  ⟨if revoke then 3 else if claim then 1 else if publish then 2 else 0,owner,
    ⟨epoch,serial,marks.1,marks.2⟩,expected,successor,names⟩

section Apply
variable {row : SiteRow} {q : Commit.Request}

theorem apply_read (kind : q.kind = 0) (mem : row.stamp ∈ q.expected)
    (acc : Publication.accepts (ledgerOf row).site q.owner q.point false = true) :
    siteApply row q = some row := by
  have : Commit.transaction (ledgerOf row) q = some (ledgerOf row) := by
    simp only [ledgerOf] at acc
    simp [Commit.transaction,kind,ledgerOf,mem,guard,acc]
  rw [siteApply,this]; rfl

theorem apply_claim (kind : q.kind = 1) (mem : row.stamp ∈ q.expected)
    (acc : Publication.accepts (ledgerOf row).site q.owner q.point true = true) (own : q.owner ≠ 0) :
    siteApply row q = some {row with owner := q.owner} := by
  have : Commit.transaction (ledgerOf row) q =
      some {ledgerOf row with site := {(ledgerOf row).site with owner := q.owner}} := by
    simp only [ledgerOf] at acc
    simp [Commit.transaction,kind,ledgerOf,mem,guard,acc,own]
  rw [siteApply,this]; rfl

theorem apply_publish (kind : q.kind = 2) (mem : row.stamp ∈ q.expected)
    (acc : Publication.accepts (ledgerOf row).site q.owner q.point false = true)
    (s0 : q.successor ≠ 0) (s1 : q.successor ≠ row.stamp) {rows : List Commit.Block}
    (ins : Commit.insertAll row.spent (Commit.blocks q) = some rows) :
    siteApply row q = some {row with
      epoch := q.point.epoch, serial := q.point.serial, sender := q.point.sender,
      receiver := q.point.receiver, stamp := q.successor, spent := rows} := by
  have : Commit.transaction (ledgerOf row) q =
      some ⟨{(ledgerOf row).site with point := q.point},q.successor,rows⟩ := by
    simp only [ledgerOf] at acc
    simp [Commit.transaction,kind,ledgerOf,mem,guard,acc,s0,s1,ins]
  rw [siteApply,this]; rfl

theorem apply_revoke (kind : q.kind = 3) : siteApply row q = some {row with revoked := true} := by
  have : Commit.transaction (ledgerOf row) q =
      some {ledgerOf row with site := {(ledgerOf row).site with revoked := true}} := by
    simp [Commit.transaction,kind]
  rw [siteApply,this]; rfl
end Apply

/-- A successful call is one ledger transaction. An exception or a lost process
leaves the row as it was or as that transaction made it. -/
theorem witness_sat {Q : Option Nat → World → Prop} {E : World → Prop}
    (pair epoch serial : Nat) (marks : Nat × Nat) (publish revoke : Bool) (owner : Nat) (claim : Bool)
    (expected : List Nat) (successor : Nat) (names : List Nat) (label : Option Nat)
    (plain : publish = false → names = [])
    (x : E w)
    (k : ∀ row next, w.site = some row → row.pair = pair →
      siteApply row (asked epoch serial marks publish revoke owner claim expected successor names) =
        some next →
      (revoke = false → names ≠ [] → label = some (row.low + epoch) ∧ row.low + epoch ≤ row.high) →
      (revoke = false → row.stamp ∈ expected) →
      E {w with site := some next} ∧
      Q (if revoke then none else some row.stamp) {w with site := some next}) :
    Sat (witness pair epoch serial marks publish revoke owner claim expected successor names label)
      w Q E := by
  unfold witness connection
  refine sat_bind (sat_mayRefuse ?_ x)
  have base : ∀ y, E ((Part.site).restore w {w with site := y}) := fun y => x
  refine sat_transaction _ _ ?_ x
  have E0 : E ((Part.site).restore w w) := x
  refine sat_bind (sat_look _ ?_ E0)
  cases hs : w.site with
  | none => exact sat_raise E0
  | some row =>
    by_cases hp : row.pair = pair
    case neg => simp only [Option.filter_some,hp,decide_false,Bool.false_eq_true,ite_false]; exact sat_raise E0
    subst hp
    simp only [Option.filter_some,decide_true,ite_true]
    have edit (f : SiteRow → SiteRow) {R : Unit → World → Prop} (row' : SiteRow)
        (hr : row'.pair = row.pair)
        (h : R () {w with site := some (f row')}) :
        Sat (Site.edit row.pair f) {w with site := some row'} R (fun v => E ((Part.site).restore w v)) := by
      refine sat_access _ ?_ (base _)
      intro a v e
      simp only [Option.map_some,hr,ite_true,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨_,rfl⟩ := e
      exact h
    have self_ : ({w with site := some row} : World) = w := by rw [← hs]
    cases revoke with
    | true =>
      simp only [ite_true]
      refine sat_bind ?_
      have e1 := edit (fun s => {s with revoked := true}) (R := fun _ v => Sat (pure none) v
        (fun a v => Q a v ∧ E v ∧ E ((Part.site).restore w v)) (fun v => E ((Part.site).restore w v)))
        row rfl ?_
      · rw [self_] at e1; exact e1
      · have := k row {row with revoked := true} hs rfl (apply_revoke rfl) (by simp) (by simp)
        exact sat_pure _ ⟨this.2,this.1,base _⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      refine sat_ite (fun _ => sat_raise E0) fun mem => ?_
      have mem : row.stamp ∈ expected := by simpa using mem
      refine sat_ite (fun _ => sat_raise E0) fun el => ?_
      have el := publish_rule (by simpa using el)
      obtain ⟨live,mine,later_,next_,marks_⟩ := el
      have live : row.revoked = false := by cases h : row.revoked <;> simp_all
      have mine := toNat_pos mine
      have later_ : row.epoch ≤ epoch := by simpa using toNat_pos later_
      have next_ : row.serial ≤ serial := by simpa using toNat_pos next_
      have marks_ : row.epoch = epoch → row.sender ≤ marks.1 ∧ row.receiver ≤ marks.2 := by
        intro e
        have := toNat_pos marks_
        simpa [e] using this
      have acc : Publication.accepts (ledgerOf row).site owner ⟨epoch,serial,marks.1,marks.2⟩ claim =
          true := by
        refine (Publication.authorization _ _ _ _).mpr ⟨live,?_,later_,next_,marks_⟩
        simpa [ledgerOf] using mine
      have fin (next : SiteRow)
          (ap : siteApply row (asked epoch serial marks publish false owner claim expected successor
            names) = some next)
          (lab : names ≠ [] → label = some (row.low + epoch) ∧ row.low + epoch ≤ row.high) :
          Sat (pure (some row.stamp)) {w with site := some next}
            (fun a v => Q a v ∧ E v ∧ E ((Part.site).restore w v))
            (fun v => E ((Part.site).restore w v)) := by
        have := k row next hs rfl ap (fun _ => lab) (fun _ => mem)
        exact sat_pure _ ⟨by simpa using this.2,this.1,base _⟩
      cases claim with
      | true =>
        refine sat_bind (sat_ite (fun _ => ?_) fun c => absurd rfl c)
        refine sat_ite (fun _ => sat_raise E0) fun c => ?_
        have c : owner ≠ 0 ∧ publish = false := by simpa using c
        refine sat_bind ?_
        have e1 := edit (fun s => {s with owner := owner}) (row' := row)
          (R := fun _ v => Sat (pure ()) v (fun _ v => Sat (do
            let () ← (if publish = true then raise else pure () : M Unit)
            pure (some row.stamp)) v (fun a v => Q a v ∧ E v ∧ E ((Part.site).restore w v))
            (fun v => E ((Part.site).restore w v))) (fun v => E ((Part.site).restore w v))) rfl ?_
        · rw [self_] at e1
          refine e1.mono ?_ fun _ h => h
          intro _ v h
          refine h.mono ?_ fun _ h => h
          intro _ v h
          simp only [c.2,Bool.false_eq_true,ite_false] at h ⊢
          exact h
        · refine sat_pure _ (sat_bind (sat_ite (fun d => absurd (c.2 ▸ d) (by simp)) fun _ =>
            sat_pure _ (fin _ ?_ ?_)))
          · exact apply_claim (by simp [asked]) mem acc c.1
          · rw [plain c.2]; simp
      | false =>
        refine sat_bind (sat_ite (fun c => by cases c) fun _ => sat_pure _ ?_)
        cases publish with
        | false =>
          refine sat_bind (sat_ite (fun c => by cases c) fun _ => sat_pure _ ?_)
          have := fin row (apply_read (by simp [asked]) mem acc) (by rw [plain rfl]; simp)
          rw [self_] at this; exact this
        | true =>
          refine sat_bind (sat_ite (fun _ => ?_) fun c => absurd rfl c)
          refine sat_ite (fun _ => sat_raise E0) fun c => ?_
          have c : successor ≠ 0 ∧ successor ≠ row.stamp := by simpa using c
          refine sat_bind (Sat.mono (P := fun _ v => v = w ∧
            (names ≠ [] → label = some (row.low + epoch) ∧ row.low + epoch ≤ row.high))
            (F := fun v => E ((Part.site).restore w v)) ?_ ?_ fun _ h => h)
          · refine sat_ite (fun _ => ?_) fun e => sat_pure _ ⟨rfl,fun n => absurd (by simpa using e) n⟩
            refine sat_ite (fun _ => sat_raise E0) fun l => sat_pure _ ⟨rfl,fun _ => ?_⟩
            have l := not_or.mp l
            exact ⟨Decidable.not_not.mp l.1,Nat.le_of_not_lt l.2⟩
          rintro _ v ⟨rfl,lab⟩
          refine sat_bind (sat_access _ ?_ E0)
          intro _ v1 e
          simp only [hs,Option.bind_some,ite_true,Option.map_eq_some_iff,Prod.mk.injEq] at e
          obtain ⟨rows,ins,_,rfl⟩ := e
          refine sat_bind (edit _ {row with spent := rows} rfl ?_)
          refine sat_pure _ (fin _ ?_ lab)
          exact apply_publish (by simp [asked]) mem acc c.1 c.2 ins

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
