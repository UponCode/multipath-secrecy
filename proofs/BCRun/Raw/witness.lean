import BCRun.Controller

set_option autoImplicit false

/-! `site_ledger.witness`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref SiteRow)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `None` or a string that is known by its number; the number 0 stands for `None`. -/
def ownerV (n : Nat) : V := if n = 0 then noneV else namedV n
/-- `None` or a label. -/
def optLabel : Option Nat → V
  | none => noneV
  | some l => labelV l
/-- `None` or a stamp. -/
def optNamed : Option Nat → V
  | none => noneV
  | some n => namedV n

/-- The row of a pair as the query of `witness` gives it. -/
def rangeRow (s : SiteRow) : List V :=
  [nat s.epoch, nat s.serial, nat s.sender, nat s.receiver, bit s.revoked, ownerV s.owner, namedV s.stamp,
    labelV s.low, labelV s.high]
/-- The answer of the query. -/
def rangeRows : Option SiteRow → Did
  | none => .rows []
  | some s => .rows [.tup (rangeRow s)]
@[bc] theorem rangeRows_none : rangeRows none = .rows [] := rfl
@[bc] theorem rangeRows_some (s : SiteRow) : rangeRows (some s) = .rows [.tup (rangeRow s)] := rfl

@[bc high] theorem site_select (x : Option SiteRow) (b : Bool) (p : Nat) (w : World) :
    siteOp x n!"SELECT epoch,serial,sender,receiver,revoked,owner,stamp,low,high FROM ranges WHERE pair=?"
      [.obj (.named b p)] w = rangeRows (x.filter (·.pair = p)) := by
  show ((Ans.opt (σ := Option SiteRow) ((x.filter (·.pair = p)).map _)).did fun y => {w with site := y}) = _
  cases x.filter (·.pair = p) <;> rfl

/-! ### The statements on the row of the pair -/

section
variable (r : SiteRow) (b : Bool) (w : World)

@[bc high] theorem site_revoke :
    siteOp (some r) n!"UPDATE ranges SET revoked=1 WHERE pair=?" [.obj (.named b r.pair)] w =
      .done 1 {w with site := some {r with revoked := true}} := by
  refine Eq.trans (b := (siteTable.edit r.pair (some r) fun s => {s with revoked := true}).did fun y =>
    {w with site := y}) rfl ?_
  simp [siteTable.edit, Ans.did, Option.filter]
@[bc high] theorem site_owner (b2 : Bool) (o : Nat) :
    siteOp (some r) n!"UPDATE ranges SET owner=? WHERE pair=?" [.obj (.named b2 o), .obj (.named b r.pair)] w =
      .done 1 {w with site := some {r with owner := o}} := by
  refine Eq.trans (b := (siteTable.edit r.pair (some r) fun s => {s with owner := o}).did fun y =>
    {w with site := y}) rfl ?_
  simp [siteTable.edit, Ans.did, Option.filter]

/-- All four numbers fit into a column of SQLite. -/
def RowFits (e n a b : Nat) : Prop :=
  e < 9223372036854775808 ∧ n < 9223372036854775808 ∧ a < 9223372036854775808 ∧ b < 9223372036854775808
instance (e n a b : Nat) : Decidable (RowFits e n a b) := by unfold RowFits; infer_instance

@[bc high] theorem site_publish (e n x y : Nat) (b2 : Bool) (t : Nat) :
    siteOp (some r) n!"UPDATE ranges SET epoch=?, serial=?, sender=?, receiver=?, stamp=? WHERE pair=?"
      [.lit (.int e), .lit (.int n), .lit (.int x), .lit (.int y), .obj (.named b2 t), .obj (.named b r.pair)] w =
    if RowFits e n x y then
      .done 1 {w with site := some {r with epoch := e, serial := n, sender := x, receiver := y, stamp := t}}
    else .fail .OverflowError := by
  show (if e < 9223372036854775808 then if n < 9223372036854775808 then if x < 9223372036854775808 then
    if y < 9223372036854775808 then siteTable.edit r.pair (some r) _ else .fail .OverflowError
    else .fail .OverflowError else .fail .OverflowError else .fail .OverflowError : Ans _).did _ = _
  unfold RowFits
  by_cases h1 : e < 9223372036854775808 <;> by_cases h2 : n < 9223372036854775808 <;>
    by_cases h3 : x < 9223372036854775808 <;> by_cases h4 : y < 9223372036854775808 <;>
    simp [siteTable.edit, Ans.did, Option.filter, h1, h2, h3, h4]
end

/-- All numbers of the rows fit into their columns. -/
def Rows63 (e : Nat) (names : List Nat) : Prop := ∀ n ∈ names, e < 9223372036854775808 ∧ n < 9223372036854775808

theorem spentRows_ok (p : Nat) (b : Bool) (e : Nat) (t : List (Nat × Nat)) : ∀ (names : List Nat), Rows63 e names →
    spentRows p (names.map fun n => [.obj (.named b p), .lit (.int e), .lit (.int n)]) t =
      match Commit.insertAll t (names.map (e, ·)) with
      | some rows => .done names.length rows
      | none => .fail .SqlIntegrity
  | [], _ => rfl
  | n :: names, h => by
    have ih := spentRows_ok p b e t names fun n h' => h n (List.mem_cons_of_mem _ h')
    obtain ⟨h1, h2⟩ := h n List.mem_cons_self
    simp only [List.map_cons, spentRows, Ans.named, Ans.int, h1, h2, ite_true, ne_eq, not_true_eq_false, ite_false, ih,
      Commit.insertAll]
    rcases Commit.insertAll t (names.map (e, ·)) with _ | rows
    · rfl
    · by_cases k : (e, n) ∈ rows <;> simp [k]
theorem spentRows_wide (p : Nat) (b : Bool) (e : Nat) (t : List (Nat × Nat)) : ∀ (names : List Nat), ¬ Rows63 e names →
    spentRows p (names.map fun n => [.obj (.named b p), .lit (.int e), .lit (.int n)]) t = .fail .OverflowError
  | [], h => absurd (fun _ h => by cases h) h
  | n :: names, h => by
    simp only [List.map_cons, spentRows, Ans.named, Ans.int]
    by_cases h1 : e < 9223372036854775808 <;> by_cases h2 : n < 9223372036854775808 <;>
      simp only [h1, h2, ite_true, ite_false]
    have ih := spentRows_wide p b e t names fun k => h fun m hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨h1, h2⟩
      · exact k m hm
    simp [ih]

/-- `INSERT INTO spent` for the names of one release. -/
theorem site_spend (r : SiteRow) (b : Bool) (e : Nat) (names : List Nat) (w : World) (hs : w.site = some r) :
    ∃ x, runMany .site n!"INSERT INTO spent VALUES (?,?,?)"
        (names.map fun n => [.obj (.named b r.pair), .lit (.int e), .lit (.int n)]) w = x ∧
      ((∃ rows, Commit.insertAll r.spent (names.map (e, ·)) = some rows ∧
          x = .done names.length {w with site := some {r with spent := rows}}) ∨
       (Commit.insertAll r.spent (names.map (e, ·)) = none ∧ x = .fail .SqlIntegrity) ∨
       (¬ Rows63 e names ∧ x = .fail .OverflowError)) := by
  refine ⟨_, rfl, ?_⟩
  have h : runMany .site n!"INSERT INTO spent VALUES (?,?,?)"
      (names.map fun n => [.obj (.named b r.pair), .lit (.int e), .lit (.int n)]) w =
      (match spentRows r.pair (names.map fun n => [.obj (.named b r.pair), .lit (.int e), .lit (.int n)]) r.spent with
        | .done n t => .done n (some {r with spent := t})
        | .fail c => .fail c
        | _ => .odd : Ans (Option SiteRow)).did fun y => {w with site := y} := by
    unfold runMany; rw [hs]; rfl
  rw [h]
  by_cases k : Rows63 e names
  · rw [spentRows_ok _ _ _ _ _ k]
    rcases Commit.insertAll r.spent (names.map (e, ·)) with _ | rows
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inl ⟨rows, rfl, rfl⟩
  · rw [spentRows_wide _ _ _ _ _ k]
    exact .inr (.inr ⟨k, rfl⟩)

/-- The generator `((pair, epoch, n) for n in names)`. -/
def spent_gen (C : Crypto) (k ie ip pair epoch : Nat) (names : List Nat) (s : St) (ne : ie ≠ k) (np : ip ≠ k)
    (he : s.cell ie = some (.var (some (nat epoch)))) (hp : s.cell ip = some (.var (some (siteV pair)))) :
    GenOf C .witness 0 [.obj (.ref ie), .obj (.ref ip)] k s (names.map nat) (fun v => .tup [siteV pair, nat epoch, v]) where
  tgt := .name n!"n"
  itr := .name n!"names"
  elt := witness_0_elt
  cx := witness_0_around
  c := witness_0_code
  same := witness_0_same
  code := rfl
  sc := ⟨[dot0, n!"n"], [], [n!"path", n!"serial", n!"marks", n!"publish", n!"revoke", n!"owner", n!"claim", n!"expected",
    n!"successor", n!"names", n!"label", n!"db", n!"row", n!"same", n!"eligible", n!"low", n!"exc", n!"pair", n!"epoch"],
    witness_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0, n!"epoch", n!"pair"]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"n" (some v), ha.set _, by simp only [bc], ?_⟩
    have l1 : L n!"epoch" = some (.obj (.ref ie)) := (ha _ (by decide)).trans rfl
    have l2 : L n!"pair" = some (.obj (.ref ip)) := (ha _ (by decide)).trans rfl
    have c1 := (hj ie ne).trans he
    have c2 := (hj ip np).trans hp
    simp only [bc, witness_0_elt, l1, l2, c1, c2]

theorem rowsOf_names (a b : V) : ∀ names : List Nat, rowsOf ((names.map nat).map fun v => .tup [a, b, v]) =
    some (names.map fun n => [a, b, .lit (.int n)])
  | [] => rfl
  | n :: names => by
    simp only [List.map_cons, rowsOf, rowsOf_names a b names, Option.map_some]; rfl

section
variable {q : Prop} {w : World} {u : Supply} {r : SiteRow}
theorem Runs.siteEdit (h : w.site = some r) (g : SiteRow → SiteRow) :
    Runs q (Host.Site.edit r.pair g) w u (.ok ()) {w with site := some (g r)} u :=
  .done (by simp [h])
theorem Runs.siteEditAt {p : Nat} (r : SiteRow) (h : w.site = some r) (hp : r.pair = p) (g : SiteRow → SiteRow) :
    Runs q (Host.Site.edit p g) w u (.ok ()) {w with site := some (g r)} u := by subst hp; exact siteEdit h g
theorem Runs.siteSpend (h : w.site = some r) {e : Nat} {names : List Nat} {rows : List (Nat × Nat)}
    (k : Commit.insertAll r.spent (names.map (e, ·)) = some rows) :
    Runs q (Host.Site.spend r.pair e names) w u (.ok ()) {w with site := some {r with spent := rows}} u :=
  .done (by simp [h, k])
theorem Runs.siteSpent (h : w.site = some r) {e : Nat} {names : List Nat}
    (k : Commit.insertAll r.spent (names.map (e, ·)) = none) :
    Runs q (Host.Site.spend r.pair e names) w u .raised w u := .fails (by simp [h, k])
end

attribute [bc] rangeRow List.isEmpty_map

def witness_sc : Scope :=
  ⟨[n!"path", n!"serial", n!"marks", n!"publish", n!"revoke", n!"owner", n!"claim", n!"expected", n!"successor",
    n!"names", n!"label", n!"db", n!"row", n!"same", n!"eligible", n!"low", n!"exc"], [n!"pair", n!"epoch"], [],
    witness_around.imports⟩

@[bc] theorem ownerV_zero : ownerV 0 = .lit .none := rfl
@[bc] theorem ownerV_ne {n : Nat} (h : ¬ n = 0) : ownerV n = .obj (.named false n) := by
  unfold ownerV; exact ite_eq_right h

/-- `may_publish` is the rule of the translation. -/
theorem mayPublish_rule (a b c d e : Nat) :
    mayPublish a b c d e = Host.rule Dispatch.publishDecision a b c d e := by
  unfold Host.rule mayPublish
  rw [Dispatch.compile_correct]
  simp only [Dispatch.publishDecision, Dispatch.run, Dispatch.Term.read]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp <;> omega

/-- The arguments of the rule in `witness`. -/
def allowed (r : SiteRow) (claim : Bool) (owner epoch serial m1 m2 : Nat) : Nat :=
  Host.rule Dispatch.publishDecision r.revoked.toNat (claim || decide (r.owner = owner)).toNat
    (decide (epoch ≥ r.epoch)).toNat (decide (serial ≥ r.serial)).toNat
    (!decide (epoch = r.epoch) || decide (m1 ≥ r.sender) && decide (m2 ≥ r.receiver)).toNat

@[bc] theorem eqTop_owner (s : St) (a b : Nat) : eqTop s (ownerV a) (ownerV b) = some (decide (a = b)) := by
  unfold ownerV
  split <;> split <;> simp_all [eqTop, eqV, noneV, namedV, constEq] <;> omega

/-- The variable `x`. A name of its own: the simplifier cannot use a hypothesis `L x = ..` of a rule, because the
type of `L` is a definition. -/
def valueOf (L : PyBC.Env Obj) (x : Name) : Option V := L x
@[bc] theorem valueOf_eq (L : PyBC.Env Obj) (x : Name) : valueOf L x = L x := rfl

/-- The expression `may_publish(..)`. It gets a name, so that the evaluation stops before it. -/
def ruleCall : Expr :=
  (.call (.name n!"may_publish") (.cons (.call (.name n!"int") (.cons (.call (.name n!"bool") (.cons (.subscript (.name n!"row") (.const (.int 4))) .nil) [] .nil) .nil) [] .nil) (.cons (.call (.name n!"int") (.cons (.boolop true (.cons (.name n!"claim") (.cons (.compare (.subscript (.name n!"row") (.const (.int 5))) [.eq] (.cons (.name n!"owner") .nil)) .nil))) .nil) [] .nil) (.cons (.call (.name n!"int") (.cons (.compare (.name n!"epoch") [.ge] (.cons (.subscript (.name n!"row") (.const (.int 0))) .nil)) .nil) [] .nil) (.cons (.call (.name n!"int") (.cons (.compare (.name n!"serial") [.ge] (.cons (.subscript (.name n!"row") (.const (.int 1))) .nil)) .nil) [] .nil) (.cons (.call (.name n!"int") (.cons (.boolop true (.cons (.not (.name n!"same")) (.cons (.boolop false (.cons (.compare (.subscript (.name n!"marks") (.const (.int 0))) [.ge] (.cons (.subscript (.name n!"row") (.const (.int 2))) .nil)) (.cons (.compare (.subscript (.name n!"marks") (.const (.int 1))) [.ge] (.cons (.subscript (.name n!"row") (.const (.int 3))) .nil)) .nil))) .nil))) .nil) [] .nil) .nil))))) [] .nil)
theorem ruleCall_eq : (.call (.name n!"may_publish") (.cons (.call (.name n!"int") (.cons (.call (.name n!"bool") (.cons (.subscript (.name n!"row") (.const (.int 4))) .nil) [] .nil) .nil) [] .nil) (.cons (.call (.name n!"int") (.cons (.boolop true (.cons (.name n!"claim") (.cons (.compare (.subscript (.name n!"row") (.const (.int 5))) [.eq] (.cons (.name n!"owner") .nil)) .nil))) .nil) [] .nil) (.cons (.call (.name n!"int") (.cons (.compare (.name n!"epoch") [.ge] (.cons (.subscript (.name n!"row") (.const (.int 0))) .nil)) .nil) [] .nil) (.cons (.call (.name n!"int") (.cons (.compare (.name n!"serial") [.ge] (.cons (.subscript (.name n!"row") (.const (.int 1))) .nil)) .nil) [] .nil) (.cons (.call (.name n!"int") (.cons (.boolop true (.cons (.not (.name n!"same")) (.cons (.boolop false (.cons (.compare (.subscript (.name n!"marks") (.const (.int 0))) [.ge] (.cons (.subscript (.name n!"row") (.const (.int 2))) .nil)) (.cons (.compare (.subscript (.name n!"marks") (.const (.int 1))) [.ge] (.cons (.subscript (.name n!"row") (.const (.int 3))) .nil)) .nil))) .nil))) .nil) [] .nil) .nil))))) [] .nil) = ruleCall := rfl

/-- The value of the expression `may_publish(..)`. -/
theorem witness_allowed (C : Crypto) (run : Runner) (y : Yield) (r : SiteRow) (claim : Bool)
    (owner epoch serial m1 m2 i : Nat) (L : PyBC.Env Obj) (s : St) (h : s.mode = .live)
    (h1 : valueOf L n!"row" = some (.tup (rangeRow r))) (h2 : valueOf L n!"claim" = some (boolV claim))
    (h3 : valueOf L n!"owner" = some (ownerV owner)) (h4 : valueOf L n!"serial" = some (nat serial))
    (h5 : valueOf L n!"marks" = some (.tup [nat m1, nat m2])) (h6 : valueOf L n!"same" = some (boolV (decide (epoch = r.epoch))))
    (h7 : valueOf L n!"epoch" = some (.obj (.ref i))) (h8 : s.cell i = some (.var (some (nat epoch)))) :
    (evalE (prims C run .witness y) 0 witness_sc ruleCall).val L none s =
      some (.ok (nat (allowed r claim owner epoch serial m1 m2)), s) := by
  simp only [boolV, nat, valueOf] at h1 h2 h3 h4 h5 h6 h7 h8
  unfold ruleCall
  cases claim <;> by_cases e1 : epoch = r.epoch <;> by_cases e2 : r.sender ≤ m1 <;>
    ev [witness_sc, h, h1, h2, h3, h4, h5, h6, h7, h8, bit, e1, e2]
  all_goals
    rw [mayPublish_rule]
    unfold allowed
    cases r.revoked <;> simp [e1, e2]

set_option hygiene false in
/-- The end of the block with `publish`: the names are spent, then the row is replaced. It uses the names of the
context of `raw_witness`. -/
local macro "insert_names" : tactic => `(tactic| (
    rw [collect_gen (spent_gen C _ (s.next + 1) s.next r.pair epoch names _ ?a ?b ?c ?d) d ?e ?f]
    case a => exact g4
    case b => exact g5
    case c => ev [v2, g1, g4]
    case d => ev [v1, g2, g5]
    case e => exact h1
    case f => ev []
    ev [rowsOf_names, h1, c1, g3, g6]
    obtain ⟨x, hx, hc⟩ := site_spend r true epoch names s1.world hs
    dop e2 with insite ft
    rcases hc with ⟨rows, k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine Done.stepL (.siteSpend ws k) ?_
      go
      have ft2 := ft.setSite (some {r with spent := rows})
      dop e3 with insite ft2 with (same_high rfl)
      by_cases hf : RowFits epoch serial m1 m2
      · go
        exact Ends.ret (by left) h1 (by calm) (.bind (.siteEditAt {r with spent := rows} rfl rfl _) (.pure _)) ⟨by insite ft2.setSite _ with (same_high rfl), rfl⟩
      · go
        exact Ends.exc (by left) h1 (by calm) (isExc _ _) (.bind_raised (.refused fun x => hf (hb x ‹publish = true›).1))
          (by insite ft2 with (same_high rfl))
    · go
      exact Ends.exc (by left) h1 (by calm) (isExc _ _) (.bind_raised (.siteSpent ws k)) (by insite ft)
    · go
      exact Ends.exc (by left) h1 (by calm) (isExc _ _) (.bind_raised (.refused fun x => k fun n hn =>
        ⟨(hb x ‹publish = true›).1.1, (hb x ‹publish = true›).2 n hn⟩)) (by insite ft)))

theorem raw_witness (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (pair epoch serial m1 m2 owner succ : Nat) (publish revoke claim : Bool) (expected : List Nat) (exs : List V)
    (hex : ∀ x, memV (.obj (.named false x)) exs = some (expected.contains x)) (names : List Nat) (label : Option Nat)
    (hb : q → publish = true → RowFits epoch serial m1 m2 ∧ ∀ n ∈ names, n < 9223372036854775808)
    (hh : q → SiteOk w) :
    Ends q s.txns (Host.witness pair epoch serial (m1, m2) publish revoke owner claim expected succ names label) w
      (supply s.env) (fun x v s' w' => v = optNamed x ∧ PostS s w s' w') (fun s' w' => PostS s w s' w')
      (call C (d + 2) .witness none y [.obj (.path .site), siteV pair, nat epoch, nat serial, .tup [nat m1, nat m2],
        boolV publish, boolV revoke, ownerV owner, boolV claim, .tup exs, ownerV succ, .tup (names.map nat),
        optLabel label] [] s) := by
  refine of_tree_shared witness_same C (d + 1) .witness none rfl y _ _ s witness_sc
    [n!"path", n!"pair", n!"epoch", n!"serial", n!"marks", n!"publish", n!"revoke", n!"owner", n!"claim", n!"expected",
      n!"successor", n!"names", n!"label"] false 0 rfl rfl rfl rfl rfl ?_
  have sc1 : witness_sc.cell = [n!"pair", n!"epoch"] := rfl
  ev [witness_src, Src.eval, witness_body, ruleCall_eq]
  ev [sc1, h]
  simp only [Host.witness]
  have gr : Grow [] s ((s.alloc (.var (some (siteV pair)))).alloc (.var (some (nat epoch)))) := by grows
  have up : ∀ {s2 : St} {w2 : World}, PostS ((s.alloc (.var (some (siteV pair)))).alloc (.var (some (nat epoch)))) w s2 w2 →
      PostS s w s2 w2 := fun p => ⟨p.files, gr.trans p.grow, p.only, p.ok⟩
  piece Done.weaken (K' := fun x fl _ s2 w2 => PostS s w s2 w2 ∧ fl = .ret (optNamed x)) (E' := fun _ => PostS s w)
    (site_with (R := fun x fl _ => fl = .ret (optNamed x)) h hq f rfl (no_txn hl (Nat.le_add_right _ 2)) ?hop ?htr ?hb)
    (fun _ _ _ _ _ x => ⟨up x.1, x.2⟩) (fun _ _ _ x => up x)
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
    have v1 := g1 s.next (Nat.lt_add_right 1 (Nat.lt_succ_self _))
    have v2 := g1 (s.next + 1) (Nat.lt_succ_self _)
    have ft : Files s1.world w := by rw [fw]; exact f
    clear g1 gr up hq h f hl fw u1
    simp only [bc] at c1 v1 v2 gn
    simp only [tr]
    ev [h1, c1, v1, v2, witness_0_gens]
    dop e1 with insite ft
    have fs := ft.site
    refine Done.stepL (.done (by rfl)) ?_
    rw [fs]
    rcases hr : s1.world.site.filter (·.pair = pair) with _ | r
    · go
      exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
    obtain ⟨hs, rfl⟩ : s1.world.site = some r ∧ r.pair = pair := by simpa [Option.filter_eq_some_iff] using hr
    have ws : w.site = some r := fs.trans hs
    have same_high : ∀ {x : SiteRow}, x.high = r.high → SiteOk w → SiteOk {w with site := some x} := fun k h z e => by
      cases e; rw [k]; exact h r ws
    have we := fun (L : PyBC.Env Obj) (t : St) => witness_allowed C (call C (d + 1)) y r claim owner epoch serial m1 m2
      (s.next + 1) L t
    simp only [boolV, nat] at we
    have g1 : s.next + 1 ≠ s1.next := by omega
    have g2 : s.next ≠ s1.next := by omega
    have g3 : s.next + 1 + 1 ≠ s1.next := by omega
    have g4 : s.next + 1 ≠ s1.next + 1 := by omega
    have g5 : s.next ≠ s1.next + 1 := by omega
    have g6 : s.next + 1 + 1 ≠ s1.next + 1 := by omega
    have g7 : s.next + 1 ≠ s1.next + 1 + 1 := by omega
    have g8 : s.next ≠ s1.next + 1 + 1 := by omega
    have g9 : s.next + 1 + 1 ≠ s1.next + 1 + 1 := by omega
    clear hr
    have hr : (some r).filter (·.pair = r.pair) = some r := by simp [Option.filter]
    rw [hs, hr]
    cases revoke
    rotate_left
    · clear we
      go
      dop e2 with insite ft
      exact Ends.ret (by left) h1 (by calm) (.bind (.siteEdit ws _) (.pure _)) ⟨by insite ft.setSite _ with (same_high rfl), rfl⟩
    go
    with_reducible refine Done.ite (fun _ => ?_) (fun _ => ?_)
    · go
      exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
    go
    rw [we]
    clear we
    all_goals try rfl
    rotate_left
    · exact h1
    · ev [v2, g1]
    unfold allowed
    go
    splits
    · exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
    rotate_left 2
    · exact Ends.ret (by left) h1 (by calm) (.pure _) ⟨by insite ft, rfl⟩
    · -- `claim`
      by_cases ho : owner = 0
      · go
        exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
      cases publish
      rotate_left
      · go
        exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
      go
      dop e2 with insite ft
      exact Ends.ret (by left) h1 (by calm) (.bind (.siteEdit ws _) (.pure _)) ⟨by insite ft.setSite _ with (same_high rfl), rfl⟩
    · -- `publish`
      by_cases h0 : succ = 0
      · go
        exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
      by_cases h2 : succ = r.stamp
      · subst h2
        go
        exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
      have hh1 := fun x => hh x _ ws
      by_cases hn : names.isEmpty = false
      · rcases label with _ | l
        · unfold optLabel
          go
          exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
        unfold optLabel
        by_cases hl : l = r.low + epoch
        rotate_left
        · -- another label
          have nl : ¬ some l = some (r.low + epoch) := fun x => hl (Option.some.inj x)
          go
          splits
          all_goals exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
        subst hl
        by_cases h8 : r.low + epoch < 18446744073709551616
        rotate_left
        · -- the label is no string of eight bytes
          go
          by_cases h9 : r.low + epoch > r.high
          · go
            exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
          · go
            exact Ends.exc (by left) h1 (by calm) (isExc _ _)
              (.bind_raised (.refused fun x => by have := hh1 x; omega)) (by insite ft)
        by_cases h9 : r.high < 18446744073709551616
        rotate_left
        · -- the end of the range is no string of eight bytes
          have h10 : ¬ r.low + epoch > r.high := by omega
          go
          splits
          · exact Ends.exc (by left) h1 (by calm) (isExc _ _) (.bind_raised (.refused fun x => h9 (hh1 x))) (by insite ft)
          insert_names
        have h11 := lexLess_label h9 h8
        by_cases h10 : r.high < r.low + epoch
        · go
          exact Ends.exc (by left) h1 (by calm) (isExc _ _) .raise (by insite ft)
        go
        insert_names
      · go
        insert_names
  intro x fl L1 s1 w1 h1 q1 ⟨p1, hf⟩
  subst hf
  ev []
  exact .ret rfl h1 q1 (.pure _) ⟨rfl, p1⟩

end BCRun
