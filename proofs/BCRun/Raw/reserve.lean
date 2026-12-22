import BCRun.Raw.witness
import BCRun.Args

set_option autoImplicit false

/-! `site_ledger.reserve`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref SiteRow)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def reserve_sc : Scope :=
  ⟨[n!"path", n!"pair", n!"label", n!"count", n!"last", n!"high", n!"db"], [], [], reserve_around.imports⟩

/-- What `reserve` tests first and the translation replaces by a refusal. -/
def Allots (label count : Nat) : Prop :=
  label ≠ 0 ∧ label < 18446744073709551616 ∧ 0 < count ∧ count < 9223372036854775808

theorem zero_label (n : Nat) : labelBytes n = List.replicate 8 0 ↔ n = 0 := by
  have z : labelBytes 0 = List.replicate 8 0 := by decide
  constructor
  · intro h
    rw [← (labelBytes_spec n).1, h, ← z, (labelBytes_spec 0).1]
  · intro h; rw [h, z]

/-- The rows of the test for an overlapping range. -/
def overlap (x : Option SiteRow) (a b : Nat) : List V :=
  match x with
  | none => []
  | some s => if s.low ≤ a ∧ b ≤ s.high then [.tup [nat 1]] else []
@[bc] theorem overlap_none (a b : Nat) : overlap none a b = [] := rfl
@[bc] theorem overlap_some (s : SiteRow) (a b : Nat) :
    overlap (some s) a b = if s.low ≤ a ∧ b ≤ s.high then [.tup [nat 1]] else [] := rfl

/-- The test for an overlapping range. -/
@[bc high] theorem site_overlap (x : Option SiteRow) (a b : Nat) (w : World) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    siteOp x n!"SELECT 1 FROM ranges WHERE low<=? AND high>=?" [.lit (.bytes (encB (labelBytes a))), .lit (.bytes (encB (labelBytes b)))] w =
      .rows (overlap x a b) := by
  have e := labelOf_bytes a
  have e' := labelOf_bytes b
  rw [ite_eq_left ha] at e
  rw [ite_eq_left hb] at e'
  refine Eq.trans (b := (Ans.label (.lit (.bytes (encB (labelBytes a)))) fun h => Ans.label (.lit (.bytes (encB (labelBytes b)))) fun l =>
    Ans.opt ((x.filter fun s => decide (s.low ≤ h) && decide (l ≤ s.high)).map fun _ => [nat 1])).did fun y => {w with site := y}) rfl ?_
  unfold Ans.label
  rw [e, e']
  dsimp only
  cases x with
  | none => rfl
  | some s => by_cases k : s.low ≤ a <;> by_cases k' : b ≤ s.high <;> simp [Ans.opt, Ans.did, overlap, Option.filter, k, k']
/-- The row of a new pair. -/
@[bc high] theorem site_insert (x : Option SiteRow) (v a b t : Nat) (b1 b2 : Bool) (w : World) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    siteOp x n!"INSERT INTO ranges VALUES (?,?,?,0,0,0,0,0,NULL,?)"
      [.obj (.named b1 v), .lit (.bytes (encB (labelBytes a))), .lit (.bytes (encB (labelBytes b))), .obj (.named b2 t)] w =
      match x with
      | none => .done 1 {w with site := some ⟨v, a, b, 0, 0, 0, 0, false, 0, t, []⟩}
      | some _ => .fail .SqlIntegrity := by
  have e := labelOf_bytes a
  have e' := labelOf_bytes b
  rw [ite_eq_left ha] at e
  rw [ite_eq_left hb] at e'
  refine Eq.trans (b := (Ans.label (.lit (.bytes (encB (labelBytes a)))) fun l => Ans.label (.lit (.bytes (encB (labelBytes b)))) fun h =>
    match x with
    | none => .done 1 (some ⟨v, l, h, 0, 0, 0, 0, false, 0, t, []⟩)
    | some _ => .fail .SqlIntegrity : Ans (Option SiteRow)).did fun y => {w with site := y}) rfl ?_
  unfold Ans.label
  rw [e, e']
  cases x <;> rfl

/-- The range of a new pair goes into the registry. -/
theorem raw_reserve (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (pair label count : Nat) (ha : q → Allots label count) :
    Ends q s.txns (Host.reserve pair label count) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ PostS s w s' w') (fun s' w' => PostS s w s' w')
      (call C (d + 1) .reserve none y [.obj (.path .site), siteV pair, labelV label, nat count] [] s) := by
  refine of_tree reserve_same C d .reserve none rfl y _ _ s reserve_sc
    [n!"path", n!"pair", n!"label", n!"count"] false 0 rfl rfl rfl rfl rfl rfl ?_
  ev [reserve_src, Src.eval, reserve_body, h]
  simp only [Host.reserve, tr]
  have no : ∀ {t : HM Unit}, (¬ Allots label count) → Runs q (Host.access (fun w => some ((), w)) >>= fun _ => t) w (supply s.env)
      .raised w (supply s.env) := fun k => .bind_raised (.refused fun x => k (ha x))
  have go1 : ∀ w u, Runs q (Host.access (fun w => some ((), w)) : HM Unit) w u (.ok ()) w u := fun _ _ => .done rfl
  by_cases a1 : label < 18446744073709551616
  rotate_left
  · go
    exact .exc rfl h hq (isExc _ _) (no fun k => a1 k.2.1) (.refl f)
  by_cases a2 : labelBytes label = List.replicate 8 0
  · go
    exact .exc rfl h hq (isExc _ _) (no fun k => k.1 ((zero_label _).mp a2)) (.refl f)
  by_cases a3 : 0 < count
  rotate_left
  · go
    exact .exc rfl h hq (isExc _ _) (no fun k => a3 k.2.2.1) (.refl f)
  by_cases a4 : count < 9223372036854775808
  rotate_left
  · go
    exact .exc rfl h hq (isExc _ _) (no fun k => a4 k.2.2.2) (.refl f)
  clear no
  refine Done.step (go1 _ _) ?_
  have last : intV (((label + count : Nat) : Int) - ((1 : Nat) : Int)) = .lit (.int (label + count - 1)) := by
    rw [show (((label + count : Nat) : Int) - ((1 : Nat) : Int)) = ((label + count - 1 : Nat) : Int) by omega]; rfl
  by_cases a5 : 18446744073709551616 ≤ label + count - 1
  · have a6 : label + count - 1 ≥ 18446744073709551616 := a5
    go
    exact .exc rfl h hq (isExc _ _) .raise (.refl f)
  have a6 : ¬ label + count - 1 ≥ 18446744073709551616 := a5
  have a7 : label + count - 1 < 18446744073709551616 := by omega
  have word := wordBytes_label _ a7
  go
  piece site_with (R := fun _ fl _ => fl = .go) h hq f rfl (no_txn hl (Nat.le_refl _)) ?hop ?htr ?hb
  case hop =>
    intro r hr hv
    unfold openSiteOp at hr
    ev [h]
    rw [hr]
    rcases r with ⟨v | v, s1⟩
    · rfl
    · ev [hv v s1 rfl]
  case htr => intro s1 h1; ev [h1]
  case hb =>
    intro s1 h1 q1 u1 fw c1 gn g1
    have ft : Files s1.world w := by rw [fw]; exact f
    have fs := ft.site
    clear g1 hq h f hl fw u1
    ev [h1, c1]
    have g3 : s.next ≠ s1.next := Nat.ne_of_lt gn
    have g6 : s.next ≠ s1.next + 1 := by omega
    clear ha a2 a3 a4 a5 a6 last word go1
    dop e1 with insite ft
    refine Done.stepL (.done (by rfl)) ?_
    rcases hs : s1.world.site with _ | r
    · go
      dop e2 with insite ft
      exact Ends.ret (by left) h1 (by calm) (.bind (.done (by simp only [fs, hs, Option.isNone_none, ite_true]; rfl)) (.pure _))
        ⟨by insite ft.setSite _ with (fun _ z e => by cases e; exact a7), rfl⟩
    · have taken : ∀ {t : HM Unit} (u), Runs q (Host.Site.addRange ⟨pair, label, label + count - 1, 0, 0, 0, 0, false, 0, pair, []⟩ >>=
          fun _ => t) w u .raised w u := fun _ => .bind_raised (.fails (by simp [fs, hs]))
      by_cases o : r.low ≤ label + count - 1 ∧ label ≤ r.high
      · go
        exact Ends.exc (by left) h1 (by calm) (isExc _ _) (taken _) (by insite ft)
      · go
        dop e2 with insite ft
        exact Ends.exc (by left) h1 (by calm) (isExc _ _) (taken _) (by insite ft)
  rintro _ fl L1 s1 w1 h1 q1 ⟨p1, hf⟩
  subst hf
  ev []
  exact .ret rfl h1 q1 (.pure _) ⟨rfl, p1⟩

end BCRun
