import BCRun.Controller
import BCRun.Mark
import BCRun.Opened

set_option autoImplicit false

/-! `controller.Controller.close`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def close_sc : Scope := ⟨[n!"self", n!"c"], [], [], Controller_close_around.imports⟩

/-- An attribute `_a` or `_b`: `None` before the endpoint has been opened, then the `Core`. The list has the cells. -/
inductive Half (s : St) (w : World) : V → List Nat → Prop
  | none : Half s w noneV []
  | core (c : Nat) (a : Adr) (r : Ref) (n : Nat) (hc : Co s c a) (he : Ep s w r a n) (ht : s.txns.lookup a.db = Option.none) :
      Half s w (.obj (.ref c)) (c :: a.own)

theorem close_core (C : Crypto) (s : St) (c : Nat) (a : Adr) (as : List (Name × V)) (r : Ref) (n : Nat)
    (kvs : List (V × V)) (hc : s.cell c = some (.inst .Core (coreFields a))) (ho : s.cell a.obj = some (.inst .Store as))
    (h1 : as.lookup n!"pending" = some (.obj (.ref a.pend))) (h2 : as.lookup n!"db" = some (.obj (.ref a.db)))
    (hp : s.cell a.pend = some (.dict kvs)) (hi : s.cell a.db = some (.conn (.store r) true n)) (hd : a.db ≠ a.pend)
    (ht : s.txns.lookup a.db = none) : closeCoreV C (.obj (.ref c)) s =
      (.ok (.lit .none), (s.setCell a.pend (.dict [])).setCell a.db (.conn (.store r) false n)) := by
  have e1 : field s (.obj (.ref c)) n!"_ep" = some (.obj (.ref a.obj)) := by simp only [field, hc]; rfl
  have e2 : field s (.obj (.ref a.obj)) n!"pending" = some (.obj (.ref a.pend)) := by simp only [field, ho]; exact h1
  have e3 : field s (.obj (.ref a.obj)) n!"db" = some (.obj (.ref a.db)) := by simp only [field, ho]; exact h2
  have rb : rollback a.db (s.setCell a.pend (.dict [])) = s.setCell a.pend (.dict []) := by rw [rollback_def]; simp only [bc, ht]
  unfold closeCoreV
  rw [e1]
  simp only [helper, e2, e3, hp]
  unfold closeConn
  simp only [bc, hd, hi, rb]

theorem close_runs (q : Prop) (w : World) (u : Supply) :
    ∃ hd, Runs q Host.Controller.close w u (.ok ()) {w with handle := hd} u :=
  ⟨_, ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩⟩

/-- `close` closes the connections that exist. It never raises and changes no file; the handles of the translation
are blank after it. It may be called on an object that `__init__` has not finished. -/
theorem raw_close (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (o p : Nat) (fs : List (Name × V)) (n : Nat)
    (hd : Desk s o p fs n) (ht : s.txns.lookup p = none) (va vb : V) (la lb : List Nat)
    (ha : fs.lookup n!"_a" = some va) (hb : fs.lookup n!"_b" = some vb) (ka : Half s w va la) (kb : Half s w vb lb)
    (apart : (o :: p :: la ++ lb).Nodup) :
    Ends q s.txns Host.Controller.close w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Files s'.world w' ∧ s'.txns = s.txns) (fun _ _ => False)
      (call C (d + 1) .Controller_close none y [.obj (.ref o)] [] s) := by
  refine of_tree Controller_close_same C d .Controller_close none rfl y _ _ s close_sc
    [n!"self"] false 4 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨h1, h2, h3, l1, l2⟩ := hd
  obtain ⟨hd, run⟩ := close_runs q w (supply s.env)
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at apart
  obtain ⟨⟨o1, o2, o3⟩, ⟨p1, p2⟩, ab⟩ := apart
  have l3 : p ≠ s.next := Nat.ne_of_lt l2
  have l4 : o ≠ s.next := Nat.ne_of_lt l1
  have fin : ∀ {s' : St}, s'.mode = .live → s'.env = s.env → s'.world = s.world → s'.txns = s.txns →
      Ends q s.txns Host.Controller.close w (supply s.env) (fun _ v s' w' => v = noneV ∧ Files s'.world w' ∧ s'.txns = s.txns)
        (fun _ _ => False) (.ok noneV, s') := fun m e hw t =>
    ⟨m, by rw [show ((Except.ok noneV, _) : Except V V × St).2.env = s.env from e]; exact hq, (), _,
      by rw [show ((Except.ok noneV, _) : Except V V × St).2.env = s.env from e]; exact run, rfl,
      by rw [hw]; exact f.withHandle hd, t⟩
  cases ka with
  | none =>
    cases kb with
    | none =>
      ev [Controller_close_src, Src.eval, Controller_close_body, h, h1, h2, h3, ha, hb, ht, l3]
      exact fin h rfl rfl rfl
    | core cb b rb nb hc he hb' =>
      obtain ⟨eo, ec, ⟨kvs, ep, _⟩, e1, e2, e3, d1, d2, d3⟩ := he
      obtain ⟨cc, cl, cn⟩ := hc
      simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or] at p2 cn
      have n1 := Nat.ne_of_lt e1; have n2 := Nat.ne_of_lt e2; have n3 := Nat.ne_of_lt e3; have n4 := Nat.ne_of_lt cl
      ev [Controller_close_src, Src.eval, Controller_close_body, h, h1, h2, h3, ha, hb, ht, l3, cc, n4]
      rw [close_core C _ cb b (epFields rb (w.handle rb) b) rb nb kvs ?h1 ?h2 rfl rfl ?h3 ?h4 d3 ?h5]
      case h1 => ev [cc, n4]
      case h2 => ev [eo, n1]
      case h3 => ev [ep, n3]
      case h4 => ev [ec, n2]
      case h5 => ev [hb']
      have n5 := Ne.symm n3; have n6 := Ne.symm n2
      ev [h, h3, ht, l3, p2, n5, n6]
      exact fin h rfl rfl rfl
  | core ca a ra na hc he ha' =>
    obtain ⟨eo, ec, ⟨kvs, ep, _⟩, e1, e2, e3, d1, d2, d3⟩ := he
    obtain ⟨cc, cl, cn⟩ := hc
    have n1 := Nat.ne_of_lt e1; have n2 := Nat.ne_of_lt e2; have n3 := Nat.ne_of_lt e3; have n4 := Nat.ne_of_lt cl
    have n5 := Ne.symm n3; have n6 := Ne.symm n2
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or] at p1
    cases kb with
    | none =>
      ev [Controller_close_src, Src.eval, Controller_close_body, h, h1, h2, h3, ha, hb, ht, l3, cc, n4]
      rw [close_core C _ ca a (epFields ra (w.handle ra) a) ra na kvs ?h1 ?h2 rfl rfl ?h3 ?h4 d3 ?h5]
      case h1 => ev [cc, n4]
      case h2 => ev [eo, n1]
      case h3 => ev [ep, n3]
      case h4 => ev [ec, n2]
      case h5 => ev [ha']
      ev [h, h3, ht, l3, p1, n5, n6]
      exact fin h rfl rfl rfl
    | core cb b rb nb hc2 he2 hb' =>
      obtain ⟨eo2, ec2, ⟨kvs2, ep2, _⟩, f1, f2, f3, _, _, g3⟩ := he2
      obtain ⟨cc2, cl2, _⟩ := hc2
      have m1 := Nat.ne_of_lt f1; have m2 := Nat.ne_of_lt f2; have m3 := Nat.ne_of_lt f3; have m4 := Nat.ne_of_lt cl2
      have m5 := Ne.symm m3; have m6 := Ne.symm m2
      simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or] at p2
      have ab' : ∀ i ∈ [a.db, a.pend], ∀ j ∈ [cb, b.obj, b.db, b.pend], j ≠ i := by
        intro i hi j hj e
        have k := (List.nodup_append.mp ab).2.2 i (by simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega) j hj
        exact k e.symm
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ab'
      obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6, b7, b8⟩ := ab'
      ev [Controller_close_src, Src.eval, Controller_close_body, h, h1, h2, h3, ha, hb, ht, l3, cc, n4]
      rw [close_core C _ ca a (epFields ra (w.handle ra) a) ra na kvs ?h1 ?h2 rfl rfl ?h3 ?h4 d3 ?h5]
      case h1 => ev [cc, n4]
      case h2 => ev [eo, n1]
      case h3 => ev [ep, n3]
      case h4 => ev [ec, n2]
      case h5 => ev [ha']
      ev [h, h3, ht, l3, p1, p2, n5, n6, cc2, m4, b1, b5]
      rw [close_core C _ cb b (epFields rb (w.handle rb) b) rb nb kvs2 ?h1 ?h2 rfl rfl ?h3 ?h4 g3 ?h5]
      case h1 => ev [cc2, m4, b1, b5]
      case h2 => ev [eo2, m1, b2, b6]
      case h3 => ev [ep2, m3, b4, b8]
      case h4 => ev [ec2, m2, b3, b7]
      case h5 => ev [hb']
      ev [h, h3, ht, l3, p1, p2, n5, n6, m5, m6]
      exact fin h rfl rfl rfl

end BCRun
