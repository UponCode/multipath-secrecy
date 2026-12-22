import BCRun.Raw.ctlOpenParts
import BCRun.Raw.close

set_option autoImplicit false

/-! `controller.Controller.__init__`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Role Loose Part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

@[bc] theorem runSql_pragma (p : Part) (q : Name) (w : World) (hq : isPragma q = true) : runSql p q [] w = .rows [] := by
  unfold runSql; simp [hq]

/-- `__init__` after the row of the policy has been read. -/
def openRow (pair : Loose Nat) (p : Host.Policy) : HM Unit := do
  let pair ← pair.need
  if pair ≠ p.pair then Host.raise
  Host.mayRefuse
  Host.mayRefuse
  let marks ← Host.Controller.floor
  if p.revoked then do
    let _ ← Host.witness pair p.epoch p.serial marks false true 0 false [] 0 [] none
    Host.raise
  else openClaim pair {p with sender := marks.1, receiver := marks.2}

/-- The translated body of `__init__`, without the handler. -/
def openBody (pair : Loose Nat) : HM Unit := do
  Host.mayRefuse
  let p ← Host.Policy.read
  openRow pair p

/-- The names of `__init__` after the row of the policy has been read. -/
structure RowNames (o : Nat) (pair : V) (x : Host.Policy) (L : PyBC.Env Obj) : Prop where
  self : L n!"self" = some (.obj (.ref o))
  pair : L n!"pair" = some pair
  registry : L n!"registry" = some (.obj (.path .site))
  saved : L n!"saved" = some (.obj (.named true x.pair))
  depth : L n!"depth" = some (.lit (.int x.epoch))
  serial : L n!"serial" = some (.lit (.int x.serial))
  revoked : L n!"revoked" = some (bit x.revoked)
  label : L n!"label" = some (.lit (.bytes (encB (labelBytes x.label))))
  left : L n!"left" = some (.obj (.named false x.left))
  right : L n!"right" = some (.obj (.named false x.right))

section
variable {s0 s : St} {w : World} {o p : Nat} {fs : List (Name × V)}

theorem Rough.torn00 (B : Rough s0 o p fs s w) (ha : fs.lookup n!"_a" = some noneV) (hb : fs.lookup n!"_b" = some noneV) :
    Unfinished o s0.txns s w :=
  B.torn0 ha hb .none .none (by have := B.old; have := B.new; simp; omega)

theorem open_row (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (h : s.mode = .live) (hq : q → Quiet s.env)
    (pair : Loose Nat) (x : Host.Policy) (B : Rough s0 o p (fields0 p noneV noneV) s w) (hs : q → Sound w) (wz : w.policy = some x)
    (small : q → x.epoch < 9223372036854775808 ∧ x.serial < 9223372036854775808)
    (boots : ∀ w1 : World, w1 = {w with site := w1.site, ctl := w1.ctl} → Boots q C d k x w1)
    (L : PyBC.Env Obj) (l : RowNames o (looseV siteV pair) x L) :
    Done (EndsL q s0.txns (openRow pair x) w (supply s.env)
      (fun _ fl _ s' w' => fl = .go ∧ Made q o s0 s' w')
      (fun L' s' w' => L' n!"self" = some (.obj (.ref o)) ∧ Unfinished o s0.txns s' w'))
      (evalSs (prims C (call C (d + 5)) .Controller_open y) 0 ctlOpen_sc (dropS 3 (tryBody (dropS 3 Controller_open_body))) none L s) := by
  have l0 := l
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := l
  obtain ⟨n, D⟩ := B.desk
  have h1 := D.obj
  have t0 := B.grow.txns
  have ff := B.files
  unfold openRow
  simp only [Controller_open_body, dropS, tryBody, tr]
  rcases pair with pr | _
  case other =>
    go
    exact Ends.exc (by left) h hq (isExc _ _) (.bind_raised .raise) ⟨l1, B.torn00 rfl rfl⟩
  simp only [Host.Loose.need, tr]
  go
  by_cases e : pr = x.pair
  case neg =>
    go
    exact Ends.exc (by left) h hq (isExc _ _) .raise ⟨l1, B.torn00 rfl rfl⟩
  subst e
  go
  refine Done.stepL (.done rfl) (Done.stepL (.done rfl) ?_)
  have fe : setField n!"_registry" (.obj (.path .site)) (fields0 p (.lit .none) (.lit .none)) = fields1 p noneV noneV := rfl
  rw [fe]
  have B1 := B.set (gs := fields1 p noneV noneV) rfl B.files
  have m1 : (s.setCell o (.inst .Controller (fields1 p noneV noneV))).mode = .live := h
  have q1 : q → Quiet (s.setCell o (.inst .Controller (fields1 p noneV noneV))).env := hq
  have u1 : supply s.env = supply (s.setCell o (.inst .Controller (fields1 p noneV noneV))).env := rfl
  rw [u1]
  generalize s.setCell o (.inst .Controller (fields1 p noneV noneV)) = s1 at B1 m1 q1 ⊢
  clear B h1 t0 ff h hq u1 fe D
  obtain ⟨n1, D1⟩ := B1.desk
  have t1 := B1.grow.txns
  lcall raw_floor q C (d + 3) noYield s1 w m1 q1 B1.files o p n1 _ D1 (fun k y e => (hs k).1 y e |>.1) =>
    fun e => ⟨l1, (B1.step e.grow (by rw [e.files, e.world]; exact B1.files)).torn00 rfl rfl⟩
  rintro _ s2 _ w2 m2 q2 ⟨rfl, ⟨z, hz, rfl⟩, me⟩
  obtain rfl := me.world
  obtain rfl : x = z := by rw [wz] at hz; exact Option.some.inj hz
  have B2 := B1.step me.grow (w1 := w2) (by rw [me.files]; exact B1.files)
  clear B1 D1 t1 m1 q1 me hz
  obtain ⟨n2, D2⟩ := B2.desk
  have h2 := D2.obj
  have t2 := B2.grow.txns
  hold T hT
  go
  rw [← hT]
  clear hT
  obtain ⟨L1, hL⟩ : ∃ L1, L1 = L.set n!"marks" (some (.tup [.lit (.int x.sender), .lit (.int x.receiver)])) := ⟨_, rfl⟩
  have l' : OpenNames o x.pair x L1 := by rw [hL]; exact ⟨l1, l2, l5, l6, l8, l9, l10, rfl⟩
  have r1 : L1 n!"revoked" = some (bit x.revoked) := by rw [hL]; exact l7
  rw [← hL]
  clear hL l1 l2 l3 l4 l5 l6 l7 l8 l9 l10
  rcases hr : x.revoked with _ | _
  · have key := open_claim q C d k y m2 q2 x.pair B2 wz hs small boots L1 l'
    simp only [Controller_open_body, dropS, tryBody] at key
    rw [hr, show bit false = .lit (.int 0) from rfl] at r1
    beta_target
    rw [ss_cons]
    hold T hT
    go
    rw [← hT]
    exact key
  · rw [hr, show bit true = .lit (.int 1) from rfl] at r1
    have l1 := l'.self
    have l2 := l'.pair
    have l3 := l'.depth
    have l4 := l'.serial
    have l5 := l'.marks
    go
    have wit := raw_witness q C (d + 3) noYield s2 w2 m2 q2 B2.files B2.under x.pair x.epoch x.serial x.sender x.receiver 0 0 false true
      false [] [] (fun y => memV_names false y []) [] none (fun _ e => by cases e) (fun k => (hs k).2)
    simp only [ownerV_zero, List.map_nil, optLabel, nat, siteV, boolV, noneV] at wit
    generalize hr : call C (d + 3 + 2) .witness none noYield _ _ _ = r at wit
    rcases r with ⟨v | v, s3⟩
    · rcases wit with ⟨m3, q3, hv, w3, r, e⟩ | ⟨m3, w3, r, e⟩
      · obtain ⟨c, args, rfl, hc⟩ := hv
        have t3 := (B2.step e.grow e.files).torn00 rfl rfl
        go
        cases c.under .OSError || (c.under .SqlError || c.under .PermissionError)
        · go
          exact Ends.raises m3 q3 ⟨c, args, rfl, hc⟩ (.bind_raised r) ⟨l1, t3⟩
        · go
          exact Ends.raises m3 q3 (isExc _ _) (.bind_raised r) ⟨l1, t3⟩
      · go
        exact Ends.gone m3 (.bind_died r) (by rw [← t2]; exact e)
    · obtain ⟨m3, q3, a, w3, r, e⟩ := wit
      go
      exact Ends.raises m3 q3 (isExc _ _) (.bind r .raise) ⟨l1, (B2.step e.2.grow e.2.files).torn00 rfl rfl⟩

theorem open_tests (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (h : s.mode = .live) (hq : q → Quiet s.env)
    (pair : Loose Nat) (B : Rough s0 o p (fields0 p noneV noneV) s w) (hs : q → Sound w)
    (small : q → ∀ x, w.policy = some x → x.epoch < 9223372036854775808 ∧ x.serial < 9223372036854775808)
    (boots : ∀ x, w.policy = some x → ∀ w1 : World, w1 = {w with site := w1.site, ctl := w1.ctl} → Boots q C d k x w1)
    (L : PyBC.Env Obj) (l1 : L n!"self" = some (.obj (.ref o))) (l2 : L n!"pair" = some (looseV siteV pair))
    (l3 : L n!"registry" = some (.obj (.path .site))) :
    Done (EndsL q s0.txns (openBody pair) w (supply s.env)
      (fun _ fl _ s' w' => fl = .go ∧ Made q o s0 s' w')
      (fun L' s' w' => L' n!"self" = some (.obj (.ref o)) ∧ Unfinished o s0.txns s' w'))
      (evalSs (prims C (call C (d + 5)) .Controller_open y) 0 ctlOpen_sc (tryBody (dropS 3 Controller_open_body)) none L s) := by
  obtain ⟨n, D⟩ := B.desk
  have h1 := D.obj
  have h2 := D.conn
  have t0 := B.grow.txns
  have lo := D.obj_lt
  have lp := D.pol_lt
  have a1 : p ≠ s.next := by omega
  have a2 : p ≠ s.next + 1 := by omega
  have b1 : o ≠ s.next := by omega
  have b2 : o ≠ s.next + 1 := by omega
  have ff := B.files
  have fp := ff.policy
  unfold openBody
  simp only [Controller_open_body, dropS, tryBody, Host.Policy.read, tr]
  have torn : ∀ {s1 : St} {w1 : World}, Rough s0 o p (fields0 p noneV noneV) s1 w1 → Unfinished o s0.txns s1 w1 := fun B =>
    B.torn00 rfl rfl
  go
  dop e1 with exact ⟨l1, torn (B.step (by grows) B.files)⟩
  refine Done.stepL (.done rfl) ?_
  dop e2 with exact ⟨l1, torn (B.step (by grows) B.files)⟩
  dop e3 with exact ⟨l1, torn (B.step (by grows) B.files)⟩
  rcases hz : s.world.policy with _ | x
  · go
    exact Ends.exc (by left) h (by calm) (isExc _ _) (.bind_raised (.fails (by rw [fp, hz]; rfl))) ⟨l1, torn (B.step (by grows) B.files)⟩
  have wz : w.policy = some x := fp.trans hz
  refine Done.stepL (.done (by rw [wz]; rfl)) ?_
  hold T hT
  go
  rw [← hT]
  clear hT
  have hu : supply s.env = supply e3 := by simp only [*]
  rw [hu]
  have key := fun L1 l => open_row q C d k y (s := ((((s.setEnv e1).alloc (.cursor [] (intV (-1)))).setEnv e2).alloc (.cursor [] (intV (-1)))).setEnv e3)
    (by exact h) (by calm) pair x (B.step (by grows) B.files) hs wz (fun k => small k x wz) (boots x wz) L1 l
  simp only [Controller_open_body, dropS, tryBody] at key
  refine key _ ?_
  exact ⟨l1, l2, l3, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end

/-- The function with `b` in place of the body of the `try`. -/
def withTry (b : Stmts) : Stmts → Stmts
  | .cons (.try_ _ h e f) r => .cons (.try_ b h e f) r
  | .cons a r => .cons a (withTry b r)
  | .nil => .nil

theorem open_split (pair : Loose Nat) : Host.Controller.open pair =
    (do Host.mayRefuse; Host.cleanup (openBody pair) (do let _ ← Host.Controller.close; pure ())) := rfl

/-- `Controller(root, pair, registry=registry)` makes a controller object with two open endpoints that have loaded no foreign
data keys, or raises after it has closed what it had opened. -/
theorem raw_ctlOpen (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (o : Nat) (ho : s.cell o = some (.inst .Controller [])) (lo : o < s.next) (pair : Loose Nat) (hs : q → Sound w)
    (small : q → ∀ x, w.policy = some x → x.epoch < 9223372036854775808 ∧ x.serial < 9223372036854775808)
    (boots : ∀ x, w.policy = some x → ∀ w1 : World, w1 = {w with site := w1.site, ctl := w1.ctl} → Boots q C d k x w1) :
    Ends q s.txns (Host.Controller.open pair) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Made q o s s' w')
      (fun s' w' => Files s'.world w' ∧ s'.txns = s.txns)
      (call C (d + 6) .Controller_open none y [.obj (.ref o), .obj (.path .root), looseV siteV pair, .obj (.path .site)] [] s) := by
  refine of_tree Controller_open_same C (d + 5) .Controller_open none rfl y _ _ s ctlOpen_sc
    [n!"self", n!"root", n!"pair", n!"registry"] false 0 rfl rfl rfl rfl rfl rfl ?_
  have key := fun s1 B m1 q1 L l1 l2 l3 => open_tests (s0 := s) (s := s1) (w := w) (o := o) (p := s.next) q C d k y m1 q1 pair B hs small boots L l1 l2 l3
  obtain ⟨b, hb⟩ : ∃ b, b = tryBody (dropS 3 Controller_open_body) := ⟨_, rfl⟩
  have sp : Controller_open_body = withTry b Controller_open_body := by rw [hb]; rfl
  rw [← hb] at key
  clear hb
  rw [Controller_open_src, sp]
  clear sp
  rw [open_split]
  have ne : o ≠ s.next := Nat.ne_of_lt lo
  have ne' : s.next ≠ o := ne.symm
  ev [Src.eval, Controller_open_body, withTry, h, ho]
  hold T hT
  simp only [Host.mayRefuse]
  dop e1 with exact ⟨f, rfl⟩
  have fp := f.policy
  have hu : supply e1 = supply s.env := by simp only [*]
  rcases hz : s.world.policy with _ | x
  · go
    obtain ⟨hd, hc⟩ := close_runs q w (supply s.env)
    refine Ends.exc (w1 := {w with handle := hd}) (by left) h (by calm) (isExc _ _) (.bind (.done rfl) ?_)
      ⟨⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, rfl⟩
    refine .cleanup_then (w1 := w) (.bind (by unfold Host.mayRefuse; exact .done rfl) (.bind_raised (.fails (by simp [fp, hz])))) ?_
    exact .bind (.bind hc (.pure _)) .raise
  go
  rw [← hT]
  clear hT
  ev [ne, ne', h]
  refine Done.step (.done rfl) ?_
  have B : Rough s o s.next (fields0 s.next noneV noneV) ((((s.setCell o (.inst .Controller (setField n!"_root" (.obj (.path .root)) []))).setEnv e1).alloc
      (.conn .policy true 0)).setCell o (.inst .Controller (setField n!"_b" (.lit .none) (setField n!"_a" (.lit .none)
        (setField n!"_policy" (.obj (.ref s.next)) (setField n!"_root" (.obj (.path .root)) [])))))) w :=
    ⟨⟨0, cell_same _ _ _, rfl, by ev [ne, ne'], by show o < s.next + 1; omega, by show s.next < s.next + 1; omega⟩, f, by grows, lo, Nat.le_refl _, hl⟩
  have m1 := h
  have q1 : q → Quiet e1 := by calm
  replace key := key _ B m1 q1
  rw [← hu]
  generalize hS : (St.setCell _ o (.inst .Controller (setField n!"_b" (.lit .none) (setField n!"_a" (.lit .none)
        (setField n!"_policy" (.obj (.ref s.next)) (setField n!"_root" (.obj (.path .root)) [])))))) = s1 at B key ⊢
  have u1 : supply e1 = supply s1.env := by rw [← hS]; rfl
  rw [u1]
  clear hS u1 hu
  piece (try_cleanup (K := fun _ fl _ s' w' => fl = .go ∧ Made q o s s' w')
    (E := fun L' s' w' => L' n!"self" = some (.obj (.ref o)) ∧ Unfinished o s.txns s' w')
    (K' := fun _ fl _ s' w' => fl = .go ∧ Made q o s s' w') (E' := fun _ s' w' => Files s'.world w' ∧ s'.txns = s.txns)
    (key _ rfl rfl rfl) ?_ (fun _ _ _ _ _ k => k) (fun _ _ => rfl) ?_)
  · rintro v L2 s2 w2 m2 q2 hv ⟨l1, f2, t2, p, fs, n, va, vb, la, lb, D, lp, ha, hb, ka, kb, nd⟩
    obtain ⟨c, args, rfl, hc⟩ := hv
    have h2 := D.obj
    simp only [tr]
    ev [m2, hc, h2, l1]
    lcall raw_close q C (d + 4) noYield s2 w2 m2 q2 f2 o p fs n D lp va vb la lb ha hb ka kb nd => fun e => e.elim
    rintro _ s3 _ w3 m3 q3 ⟨rfl, f3, t3⟩
    ev [m3, hc]
    exact Ends.raises m3 q3 ⟨c, args, rfl, hc⟩ .raise ⟨f3, t3.trans t2⟩
  · intro v L s m; ev [m]; exact ⟨_, _, rfl⟩
  · intro _ fl L s3 w3 h3 q3 ⟨hf, m⟩
    subst fl
    go
    returns (.pure _), ⟨rfl, m⟩
end BCRun
