import BCRun.Slot

set_option autoImplicit false

/-! `provision`: the body of its transaction, the captured statements and the translated ones. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Part Store Slot Opening New.part
  each transaction raise mayRefuse cleanup token slice)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def provision_sc : Scope :=
  ⟨[n!"path", n!"role", n!"seed", n!"direction", n!"profile", n!"session", n!"max_checks", n!"max_answers", n!"anchor", n!"strict", n!"status", n!"opening", n!"depth", n!"whole_batches", n!"rotation_starts", n!"session_cap", n!"stream", n!"managed", n!"db", n!"masks", n!"i", n!"offset", n!"identity", n!"phase"], [], [], provision_around.imports⟩

/-- The body of `with transaction(db):`. -/
def provision_seed : Stmts := blockS (dropS 3 (blockS (dropS 11 provision_body)))

/-- The local variables that the body of the transaction reads. -/
structure Params (L : PyBC.Env Obj) (i : Nat) (z : Slot) (role : Role) (seed : Bytes) (label a b : Nat) (o : Option Opening)
    (depth starts cap : Nat) : Prop where
  db : L n!"db" = some (.obj (.ref i))
  role : L n!"role" = some (roleV role)
  seed : L n!"seed" = some (bytesV seed)
  direction : L n!"direction" = some direction
  profile : L n!"profile" = some (.obj .pilot6)
  session : L n!"session" = some (labelV label)
  checks : L n!"max_checks" = some (nat a)
  answers : L n!"max_answers" = some (nat b)
  anchor : L n!"anchor" = some (slotAnchorV z)
  strict : L n!"strict" = some (boolV true)
  status : L n!"status" = some (boolV false)
  opening : L n!"opening" = some (openingV o)
  depth : L n!"depth" = some (nat depth)
  whole : L n!"whole_batches" = some (boolV true)
  starts : L n!"rotation_starts" = some (nat starts)
  cap : L n!"session_cap" = some (nat cap)
  stream : L n!"stream" = some (boolV true)
  managed : L n!"managed" = some (boolV true)

/-- The local variables that the handler reads. -/
structure SameNames (L L2 : PyBC.Env Obj) : Prop where
  path : L2 n!"path" = L n!"path"
  db : L2 n!"db" = L n!"db"
/-- They have not been assigned to. -/
macro "held" : tactic => `(tactic| exact ⟨rfl, rfl⟩)

set_option hygiene false in
/-- Behind a statement: the new state gets the name of the old one. -/
macro "behind" : tactic => `(tactic| (
  clear hq S c0
  intro s S hq hu ln keep
  replace st : Stuck q z t w u (supply s.env) := by rw [hu]; exact st
  replace us := hu.trans us
  clear hu ln keep))
set_option hygiene false in
/-- A statement that computes. -/
macro "ddl" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨n0, c0⟩ := S.conn
  ev [S.mode, p1, c0, $xs,*]
  seed (Seeds.stmt (by held) f hq st S (z.restore_fill a _) (by effect S, runSql_fill) (fun _ _ => rfl) ?_)
  behind))

set_option hygiene false in
/-- One round of the loop over the eight root masks. -/
macro "mask" : tactic => `(tactic| (
  obtain ⟨n0, c0⟩ := S1.conn
  ev [S1.mode, hk, p1, p3, p5, c0, ki.2, Ne.symm ki.2, hs]
  seed (Seeds.stmt (by held) f hq1 st1 (S1.setCell k _ ki.1 ki.2) (z.restore_fill a _)
    (by effect (S1.setCell k _ ki.1 ki.2), runSql_fill with [hs]) (fun _ _ => rfl) ?_)
  clear hq1 S1 c0 hk
  intro s2 S1 hq1 hu ln keep
  replace st1 : Stuck q z t w u (supply s2.env) := by rw [hu]; exact st1
  replace us := hu.trans us
  have hk := (keep k lk ki.2).trans (cell_same _ _ _)
  have lk : k < s2.next := Nat.lt_trans lk ln
  clear hu ln keep))

/-- `2 if depth and role == "bob" else 0`. -/
theorem phase_value {C : Crypto} {run : Runner} {y : Yield} {n : Nat} {L : PyBC.Env Obj} {cur : Option V} {s : St}
    {d : Nat} {r : Role} (h : s.mode = .live) (hd : L n!"depth" = some (.lit (.int d))) (hr : L n!"role" = some (roleV r)) :
    (evalE (prims C run .provision y) n provision_sc (.ifExp (.boolop false (.cons (.name n!"depth")
      (.cons (.compare (.name n!"role") [.eq] (.cons (.const (.str n!"bob")) .nil)) .nil))) (.const (.int 2)) (.const (.int 0)))).val
      L cur s = some (.ok (.lit (.int (if d ≠ 0 ∧ r = .bob then 2 else 0))), s) := by
  by_cases h0 : d = 0
  · ev [h, hd, h0]; try simp
  · cases r <;> simp only [roleV] at hr <;> ev [h, hd, h0, hr] <;> simp [h0]

theorem anchor_given (z : Slot) : (!Ops.isNone (slotAnchorV z)).toNat = 1 := rfl
theorem opening_given (o : Option Opening) : (!Ops.isNone (openingV o)).toNat = o.isSome.toNat := by cases o <;> rfl

/-- The first ten rows of the table `options`. -/
theorem first_options (x : Store) (b : Bool) (n : Nat) :
    setOptions [[.lit (.str n!"anchor"), .lit (.int 1)], [.lit (.str n!"mark"), .lit (.int 0)],
      [.lit (.str n!"strict"), .lit (.int true.toNat)], [.lit (.str n!"status"), .lit (.int false.toNat)],
      [.lit (.str n!"closed"), .lit (.int 0)], [.lit (.str n!"locked"), .lit (.int b.toNat)],
      [.lit (.str n!"abandoned"), .lit (.int 0)], [.lit (.str n!"control"), .lit (.int 2)],
      [.lit (.str n!"depth"), .lit (.int n)], [.lit (.str n!"released"), .lit (.int 0)]] x =
    some {x with mark := 0, dev := {x.dev with closed := false, locked := b, abandoned := false, depth := n, released := 0}} := by
  cases b <;> simp only [setOptions, setOption, bc] <;> rfl

theorem two_options (x : Store) (p1 p2 : Name) (n : Nat) : setOptions [[.lit (.str p1), .lit (.int n)], [.lit (.str p2), .lit (.int 0)]] x =
    (setOption p1 n x).bind (setOption p2 0) := by
  simp only [setOptions]
  cases setOption p1 n x with
  | none => rfl
  | some y => simp only [Option.bind_some]; cases setOption p2 0 y <;> rfl

set_option hygiene false in
/-- `db.executemany("INSERT INTO options ..", [(.., n), (.., 0)])`. -/
macro "pair" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨n0, c0⟩ := S.conn
  ev [S.mode, p1, c0, Nat.ne_of_lt S.next, $xs,*]
  seed (Seeds.stmt (by held) f hq st (S.alloc _) (z.restore_fill a _)
    (by effect (S.alloc _), runMany_fill with [two_options, setOption]) (fun _ _ => rfl) ?_)
  behind))

theorem range8 : (List.range 8).map nat = [nat 0, nat 1, nat 2, nat 3, nat 4, nat 5, nat 6, nat 7] := rfl

/-! ### The translated body -/

/-- What is used of the translated body: where it can be refused, and what it does with a token. `m`: the token. -/
structure Body (q : Prop) (z : Slot) (t : HM Nat) (w : World) (u : Supply) (X : Nat → Store) : Prop where
  before : Stuck q z t w u u
  out : u.2 = [] → ∃ w', (New.part z).restore w w' = w ∧ Runs q t w u .raised w' u
  after : ∀ m ts, u.2 = m :: ts → Stuck q z t w u (u.1, ts)
  full : ∀ m ts, u.2 = m :: ts → Runs q t w u (.ok (m + 1)) (z.fill w (X (m + 1))) (u.1, ts)

/-- The body of the transaction in `Host.provision`. -/
def seedRows (z : Slot) (role : Role) (seed : Bytes) (session max_checks max_answers : Nat) (opening : Option Opening)
    (depth rotation_starts session_cap : Nat) : HM Nat := do
  Host.New.tables z
  let masks := (1040 + 1104)
  let _ ← Host.New.insert z fun s => {s with role := role, generation := 0, dev := {s.dev with roundKey := slice seed 1040 masks, dataKey := slice seed 0 1040, label := session}}
  let _ ← each (fun (_ : Unit) i => do
      let offset := (masks + (16 * i))
      let _ ← Host.New.insert z fun s => {s with dev := {s.dev with masks := (8+i,slice seed offset (offset+16)) :: s.dev.masks}}
      pure ()
    ) () (List.range 8)
  let _ ← Host.New.insert z fun s => {s with dev := {s.dev with checkCap := max_checks, answerCap := max_answers, checks := 0, answers := 0}}
  let _ ← Host.New.insert z fun s => {s with mark := 0, dev := {s.dev with closed := false, locked := opening.isSome, abandoned := false, depth := depth, released := 0}}
  let identity ← token
  let _ ← Host.New.insert z fun s => {s with identity := identity}
  let phase := if depth ≠ 0 ∧ role = .bob then 2 else 0
  let _ ← Host.New.insert z fun s => {s with dev := {s.dev with phase := phase, outstanding := 0}}
  let _ ← Host.New.insert z fun s => {s with dev := {s.dev with sessionCap := session_cap, floor := 0}}
  let _ ← Host.New.insert z fun s => {s with dev := {s.dev with startCap := rotation_starts, starts := 0}}
  let () ← (if opening.isSome then do
      let _ ← Host.New.insert z fun s => {s with dev := {s.dev with opening := opening}}
      pure ()
    else do
      pure ())
  pure identity

theorem provision_folded (z : Slot) (role : Role) (seed : Bytes) (session a b : Nat) (o : Option Opening) (depth starts cap : Nat) :
    Host.provision z role seed session a b o depth starts cap = (do
      mayRefuse
      if seed.length ≠ 2272 then raise
      mayRefuse
      mayRefuse
      mayRefuse
      mayRefuse
      mayRefuse
      mayRefuse
      Host.New.create z
      cleanup (do
        mayRefuse
        let identity ← transaction (New.part z) (seedRows z role seed session a b o depth starts cap)
        let _ ← Host.New.anchor z identity
        pure ()) (do
        let _ ← Host.New.remove z
        pure ())) := rfl

section
variable {q : Prop} {z : Slot} {w : World} {u : Supply} {role : Role} {seed : Bytes} {label a b depth starts cap : Nat}
  {o : Option Opening}

theorem runs_tables : Runs q (Host.New.tables z) w u (.ok ()) (z.fill w Host.New.blank) u := by
  cases z <;> · unfold Host.New.tables; exact .done rfl
theorem runs_insert {x : Store} (f : Store → Store) :
    Runs q (Host.New.insert z f) (z.fill w x) u (.ok ()) (z.fill w (f x)) u := by
  cases z <;> exact .done (by simp only [Slot.fill, Host.put_same, Option.map_some, Host.put_put])
theorem insert_refused {v : World} (f : Store → Store) (nq : ¬q) : Runs q (Host.New.insert z f) v u .raised v u := by
  cases z <;> exact .refused nq
theorem insert_lost {v : World} (f : Store → Store) (nq : ¬q) : Runs q (Host.New.insert z f) v u .died v u := by
  cases z <;> exact .lost nq

/-- The program up to the token, and what follows it. -/
theorem seedRows_token {r : HRes Nat} {w2 : World} {u2 : Supply}
    (k : Runs q (token >>= fun identity => do
      let _ ← Host.New.insert z fun s => {s with identity := identity}
      let _ ← Host.New.insert z fun s => {s with dev := {s.dev with phase := if depth ≠ 0 ∧ role = .bob then 2 else 0, outstanding := 0}}
      let _ ← Host.New.insert z fun s => {s with dev := {s.dev with sessionCap := cap, floor := 0}}
      let _ ← Host.New.insert z fun s => {s with dev := {s.dev with startCap := starts, starts := 0}}
      let () ← (if o.isSome then do
          let _ ← Host.New.insert z fun s => {s with dev := {s.dev with opening := o}}
          pure ()
        else do
          pure ())
      pure identity)
      (z.fill w {Host.madeStore role seed label a b none depth 0 0 0 with
        dev := {(Host.madeStore role seed label a b none depth 0 0 0).dev with phase := 0, locked := o.isSome}}) u r w2 u2) :
    Runs q (seedRows z role seed label a b o depth starts cap) w u r w2 u2 := by
  unfold seedRows
  refine .bind runs_tables (.bind (runs_insert _) ?_)
  refine .bind (a := ()) (w1 := z.fill w ?_) (u1 := u) ?_ (.bind (runs_insert _) (.bind (runs_insert _) ?_))
  rotate_left
  · rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    iterate 8 refine .each_cons (.bind (runs_insert _) (.pure _)) ?_
    exact .each_nil
  · exact k

/-- **The translated body**, for every number of tokens. -/
theorem seedRows_body : Body q z (seedRows z role seed label a b o depth starts cap) w u
    (Host.madeStore role seed label a b o depth starts cap) where
  before := ⟨fun nq => ⟨w, z.restore_self w, by
      unfold seedRows Host.New.tables; cases z <;> exact .bind_raised (.refused nq)⟩, fun nq => ⟨w, z.restore_self w, by
      unfold seedRows Host.New.tables; cases z <;> exact .bind_died (.lost nq)⟩⟩
  out := fun h => by
    obtain ⟨cs, ts⟩ := u
    dsimp only at h
    subst h
    exact ⟨_, z.restore_fill w _, seedRows_token (.bind_raised .no_token)⟩
  after := fun m ts h => by
    obtain ⟨cs, ts'⟩ := u
    dsimp only at h
    subst h
    exact ⟨fun nq => ⟨_, z.restore_fill w _, seedRows_token (.bind .token (.bind_raised (insert_refused _ nq)))⟩,
      fun nq => ⟨_, z.restore_fill w _, seedRows_token (.bind .token (.bind_died (insert_lost _ nq)))⟩⟩
  full := fun m ts h => by
    obtain ⟨cs, ts'⟩ := u
    dsimp only at h
    subst h
    refine seedRows_token (.bind .token (.bind (runs_insert _) (.bind (runs_insert _) (.bind (runs_insert _)
      (.bind (runs_insert _) ?_)))))
    cases o with
    | none => exact .bind (.pure _) (.pure _)
    | some x => exact .bind (.bind (runs_insert _) (.pure _)) (.pure _)
end

/-! ### The body of the transaction -/

section
variable {q : Prop} {z : Slot} {t : HM Nat} {i : Nat} {T0 : List (Nat × Part × World)} {a w : World} {base s : St}
  {u : Supply} {L : PyBC.Env Obj} {cur : Option V} {role : Role} {seed : Bytes} {label ca cb depth starts cap : Nat}
  {o : Option Opening} {C : Crypto} {run : Runner} {fn : Fn} {y : Yield} {n : Nat}

theorem provision_seeds (P : Params L i z role seed label ca cb o depth starts cap) (f : Files a w) (hq : q → Quiet s.env)
    (hs : seed.length = 2272) (hz : storeIn a (New.part z) = none) (S : Seed z i ((i, New.part z, a) :: T0) a base a s) (hl : label < 18446744073709551616)
    (hf : q → ca < 9223372036854775808 ∧ cb < 9223372036854775808)
    (ho : ∀ x, o = some x → x.old < 18446744073709551616 ∧ x.left = 8)
    (us : supply s.env = u) (tr : Body q z t w u (Host.madeStore role seed label ca cb o depth starts cap)) :
    Seeds q z t i T0 a w base u (SameNames L) (fun x fl L2 s2 w2 => fl = .go ∧ 0 < x ∧ L2 n!"identity" = some (namedV x) ∧
        Agree [n!"masks", n!"i", n!"offset", n!"identity", n!"phase"] L L2 ∧
        Seed z i ((i, New.part z, a) :: T0) a base (z.fill a (Host.madeStore role seed label ca cb o depth starts cap x)) s2 ∧
        w2 = z.fill w (Host.madeStore role seed label ca cb o depth starts cap x))
      (evalSs (prims C run .provision y) 40 provision_sc provision_seed none L s) := by
  have st : Stuck q z t w u (supply s.env) := by rw [us]; exact tr.before
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩ := P
  unfold provision_seed provision_body
  obtain ⟨n0, c0⟩ := S.conn
  ev [dropS, blockS, S.mode, p1, c0]
  seed (Seeds.stmt (by held) f hq st S (z.restore_fill a blankStore) (by effect S, runSql_config z a hz) (fun _ _ => rfl) ?_)
  behind
  ddl []
  ddl []
  ddl []
  ddl []
  obtain ⟨n0, c0⟩ := S.conn
  ev [S.mode, p1, p2, p3, p4, p5, p6, c0, direction]
  seed (Seeds.stmt (by held) f hq st S (z.restore_fill a _) (by effect S, runSql_fill with [hl, roleOf_roleV, blankStore, Host.New.blank]) (fun _ _ => rfl) ?_)
  behind
  have ki : base.next ≤ s.next ∧ s.next ≠ i := ⟨S.grow.next, by have := S.next; omega⟩
  obtain ⟨n0, c0⟩ := S.conn
  ev [S.mode, range8, p1, p3, p5, c0, ki.2, Ne.symm ki.2, hs]
  seed (Seeds.stmt (by held) f hq st ((S.alloc _).setCell _ _ ki.1 ki.2) (z.restore_fill a _)
    (by effect ((S.alloc _).setCell _ _ ki.1 ki.2), runSql_fill with [hs]) (fun _ _ => rfl) ?_)
  intro s1 S1 hq1 hu ln keep
  have st1 : Stuck q z t w u (supply s1.env) := by rw [hu]; exact st
  replace us := hu.trans us
  have hk := (keep _ (Nat.lt_succ_self _) ki.2).trans (cell_same _ _ _)
  have lk : s.next < s1.next := Nat.lt_trans (Nat.lt_succ_self _) ln
  clear hu ln keep hq S c0 st
  revert ki lk hk
  generalize s.next = k
  intro ki hk lk
  iterate 7 mask
  obtain ⟨n0, c0⟩ := S1.conn
  ev [S1.mode, hk, p1, c0]
  clear ki
  have S := S1
  have st := st1
  have hq := hq1
  clear S1 st1 hq1
  seed (Seeds.stmt (by held) f hq st S (z.restore_fill a _) (by effect S, runSql_fill) (fun _ _ => rfl) ?_)
  clear hq S c0 hk
  intro s S hq hu ln keep
  replace st : Stuck q z t w u (supply s.env) := by rw [hu]; exact st
  replace us := hu.trans us
  clear hu ln keep
  obtain ⟨n0, c0⟩ := S.conn
  ev [S.mode, p1, c0, p7, p8]
  by_cases fit : ca < 9223372036854775808 ∧ cb < 9223372036854775808
  rotate_left
  · have nq : ¬q := fun x => fit (hf x)
    by_cases ha : ca < 9223372036854775808
    · have hb : ¬cb < 9223372036854775808 := fun y => fit ⟨ha, y⟩
      seed (Seeds.over (by held) f st nq S .OverflowError rfl (by effect S, runSql_fill with [ha, hb]) (fun _ _ => rfl))
    · seed (Seeds.over (by held) f st nq S .OverflowError rfl (by effect S, runSql_fill with [ha]) (fun _ _ => rfl))
  obtain ⟨ha, hb⟩ := fit
  seed (Seeds.stmt (by held) f hq st S (z.restore_fill a _) (by effect S, runSql_fill with [ha, hb]) (fun _ _ => rfl) ?_)
  behind
  ddl []
  obtain ⟨n0, c0⟩ := S.conn
  ev [S.mode, p1, c0, p9, p10, p11, p12, p13, Nat.ne_of_lt S.next, anchor_given, opening_given]
  seed (Seeds.stmt (by held) f hq st (S.alloc _) (z.restore_fill a _)
    (by effect (S.alloc _), runMany_fill with [first_options]) (fun _ _ => rfl) ?_)
  behind
  obtain ⟨n0, c0⟩ := S.conn
  ev [S.mode, p1, c0, p14, p17]
  seed (Seeds.stmt (by held) f hq st S (z.restore_fill a _) (by effect S, runSql_fill) (fun _ _ => rfl) ?_)
  behind
  ddl [p17, p18]
  ev [S.mode]
  rcases ht : s.env.tokens with _ | ⟨m, ts⟩
  · obtain ⟨w', h1, h2⟩ := tr.out (by rw [← us]; exact ht)
    ev []
    exact Ends.raises S.mode hq (isExc _ _) (by rw [us]; exact h2) ⟨by held, S.torn h1⟩
  ev []
  have hu : u.2 = m :: ts := by rw [← us]; exact ht
  have hc : u.1 = s.env.coins := by rw [← us]; rfl
  generalize he : ({ faults := s.env.faults, coins := s.env.coins, tokens := ts, choices := s.env.choices } : HEnv) = e'
  replace S := S.setEnv e'
  replace hq : q → Quiet (s.setEnv e').env := fun x => by rw [← he]; exact hq x
  replace us : supply (s.setEnv e').env = (u.1, ts) := by rw [← he, hc]; rfl
  replace st : Stuck q z t w u (supply (s.setEnv e').env) := by rw [us]; exact tr.after m ts hu
  clear he ht hc
  generalize s.setEnv e' = s at *
  ddl []
  ddl []
  dsimp only at S
  ddl []
  pair [p13, p2, ↓phase_value (d := depth) (r := role)]
  pair [p16]
  pair [p15]
  dsimp only at S
  rcases o with _ | ⟨k, ms, old, left⟩
  · ddl [p12, openingV]
    ddl []
    ev []
    exact Ends.returns S.mode hq (by rw [us]; exact tr.full m ts hu) ⟨rfl, Nat.succ_pos _, rfl, fun x hx => by
      simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hx
      simp only [env_set, hx, ite_false], S, rfl⟩
  · ddl [p12, openingV]
    obtain ⟨n0, c0⟩ := S.conn
    ev [S.mode, p1, c0, p12, openingV, List.cons_append, List.nil_append]
    seed (Seeds.stmt (by held) f hq st S (z.restore_fill a _) (by effect S, runSql_fill with [(ho _ rfl).1]) (fun _ _ => rfl) ?_)
    behind
    ddl []
    ddl []
    ev []
    obtain ⟨_, ho2⟩ := ho _ rfl
    dsimp only at ho2
    subst ho2
    exact Ends.returns S.mode hq (by rw [us]; exact tr.full m ts hu) ⟨rfl, Nat.succ_pos _, rfl, fun x hx => by
      simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hx
      simp only [env_set, hx, ite_false], S, rfl⟩
end
end BCRun
