/-
As `Pre.lean`, for statements. The code of a `return` also depends on which kinds of blocks
surround it, so the number of instructions is fixed for a given list of kinds.
-/
import PyBC.Pre
set_option autoImplicit false
namespace PyBC

variable {A : Type}

def Block.kind : Block → Nat
  | .with_ _ => 0
  | .loop _ => 1
  | .stop => 2

def shape (bs : List Block) : List Nat := bs.map Block.kind

abbrev PS (f : CoS) : Prop :=
  ∀ sh : List Nat, Pre (fun (a : Option Hd × Nat × {bs : List Block // shape bs = sh}) k =>
    f a.1 a.2.1 a.2.2.1 k)

theorem PS.at {f : CoS} (hf : PS f) {g : A → Cd → Cd} (h : A → Cd → Option Hd) (d : A → Cd → Nat)
    (bs : A → Cd → List Block) (sh : List Nat) (hb : ∀ a k, shape (bs a k) = sh) (hg : Pre g) :
    Pre (fun a k => f (h a k) (d a k) (bs a k) (g a k)) :=
  Pre.comp (fun a k => (h a k, d a k, ⟨bs a k, hb a k⟩)) (hf sh) hg

theorem PS.v {f : CoV} (hf : PV f) : PS (fun h d _ k => f h d k) := fun sh =>
  hf.at (fun (a : Option Hd × Nat × {bs : List Block // shape bs = sh}) _ => a.1)
    (fun a _ => a.2.1) .id

theorem leave_pre (c : Option Const) : ∀ (sh : List Nat),
    Pre (fun (a : {bs : List Block // shape bs = sh}) k => leave c k a.1)
  | [] => by
    refine Pre.of (g := fun (_ : Unit) k => leave c k []) (fun _ => ()) ?_ ?_
    · cases c
      · exact .cons _ .id
      · exact .cons _ (.cons _ .id)
    · rintro ⟨bs, h⟩ k
      cases bs with
      | nil => rfl
      | cons b bs => cases h
  | n :: sh => by
    have ih := leave_pre c sh
    refine Pre.of (g := fun (a : Option Hd × {bs : List Block // shape bs = sh}) k =>
      leave c k ((match n with | 0 => Block.with_ a.1 | 1 => .loop a.1 | _ => .stop) :: a.2.1))
      (fun a => ((match a.1 with | .with_ h :: _ => h | .loop h :: _ => h | _ => none),
        ⟨a.1.tail, by
          obtain ⟨bs, h⟩ := a
          cases bs with
          | nil => cases h
          | cons b bs => exact (List.cons.inj h).2⟩)) ?_ ?_
    · have ih' : Pre (fun (a : Option Hd × {bs : List Block // shape bs = sh}) k =>
        leave c k a.2.1) := ih.of (fun a => a.2) fun _ _ => rfl
      match n with
      | 0 => cases c
             · exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ ih')))))
             · exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ ih'))))
      | 1 => cases c
             · exact .cons _ (.cons _ ih')
             · exact .cons _ ih'
      | _ + 2 => exact spin_pre
    · rintro ⟨bs, h⟩ k
      cases bs with
      | nil => cases h
      | cons b bs =>
        have h1 := (List.cons.inj h).1
        cases b <;> subst h1 <;> rfl

theorem cleanup_pre {f : A → Cd → Cd} (h : A → Cd → Option Hd) (hf : Pre f) :
    Pre (fun a k => cleanup (h a k) (f a k)) := .cons _ (.cons _ (.cons _ hf))

theorem finally_pre {m fin : CoS} (hm : PS m) (hf : PS fin) : PS (finallyCode m fin) := fun _ => by
  unfold finallyCode
  refine hm.at _ _ (fun _ _ => [.stop]) [2] (fun _ _ => rfl)
    (hf.at _ _ (fun _ _ => [.stop]) [2] (fun _ _ => rfl) (.cons _ (.cons _ ?_)))
  exact hf.at _ _ (fun _ _ => [.stop]) [2] (fun _ _ => rfl) (.cons _ (cleanup_pre _ .id))

theorem except_pre {m els : CoS} {hs : Nat → Option Hd → CoV} (hm : PS m) (he : PS els)
    (hh : Pre (fun (a : Nat × Option Hd × Option Hd × Nat) k => hs a.1 a.2.1 a.2.2.1 a.2.2.2 k)) :
    PS (exceptCode m hs els) := fun sh => by
  unfold exceptCode
  refine hm.at _ _ _ sh (fun a _ => a.2.2.2) (he.at _ _ _ sh (fun a _ => a.2.2.2)
    (.cons _ (.cons _ ?_)))
  exact Pre.comp (g := fun (a : Nat × Option Hd × Option Hd × Nat) k =>
    hs a.1 a.2.1 a.2.2.1 a.2.2.2 k) (fun _ _ => (_, _, _, _)) hh
      (.cons _ (cleanup_pre _ .id))

theorem with_pre {inner : CoS} (hi : PS inner) : PS (withCode inner) := fun sh => by
  unfold withCode
  refine .cons _ (hi.at _ _ _ (0 :: sh) (fun a _ => congrArg (0 :: ·) a.2.2.2) ?_)
  exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
    (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (cleanup_pre _ .id))))))))))))))))

theorem cEach_pre (sc : Scope) : ∀ (ts : Exprs), PV (cEach sc ts)
  | .nil => .cons _ .id
  | .cons t .nil => by rw [cEach]; exact cT_pre t sc
  | .cons t (.cons t2 ts) => by
    rw [cEach]
    · exact .cons _ ((cT_pre t sc).at _ _ (cEach_pre sc (.cons t2 ts)))
    · intro h; cases h

theorem compAssign_pre (sc : Scope) (t : Name) (kd : CompKind) (elt : Expr) (gens : Gens) :
    PV (compCode kd (dedup gens.targets) (cFirst sc gens)
      (cGens (sc.within gens.targets) gens true gens.count (fun i h d k =>
        (cE (sc.within gens.targets) elt).val h d (pi h (.into kd.add 1 i) :: k)))
      (compOutTo t (dedup gens.targets))) :=
  compCode_pre _ _ (cFirst_pre gens sc) (cGens_pre gens _ _ _ (fun _ =>
      (cE_pre elt _).val.at _ _ (.cons _ .id))) (compOutTo_pre _ _)

theorem assign_pre (sc : Scope) (ts : Exprs) (e : Expr) : PS (cS sc (.assign ts e)) := fun _ => by
  rw [cS]
  dsimp only
  split
  · refine .ite _ ?_ ?_
    · exact (cE_pre _ sc).val.at _ _ ((cEach_pre sc _).at _ _ .id)
    · refine (cE_pre _ sc).val.at _ _ ((cE_pre _ sc).val.at _ _ ?_)
      split
      · exact .cons _ (.cons _ .id)
      · exact .cons _ ((cT_pre _ sc).at _ _ ((cT_pre _ sc).at _ _ .id))
  · split
    · exact (compAssign_pre sc _ _ _ _).at _ _ .id
    · exact (cE_pre _ sc).val.at _ _ ((cT_pre _ sc).at _ _ .id)
  · exact (cE_pre _ sc).val.at _ _ ((cEach_pre sc _).at _ _ .id)

mutual
theorem cS_pre : ∀ (s : Stmt) (sc : Scope), PS (cS sc s)
  | .expr e, sc => by
    by_cases h : ∃ c, e = .const c
    · obtain ⟨c, rfl⟩ := h; rw [cS]; exact fun _ => .id
    · rw [cS]
      · exact .v (f := fun h d k => _) ((cE_pre e sc).val.at _ _ (.cons _ .id))
      · exact fun c x => h ⟨c, x⟩
  | .assign ts e, sc => assign_pre sc ts e
  | .aug t o e, sc => by
    by_cases h : ∃ x, t = .name x
    · obtain ⟨x, rfl⟩ := h; rw [cS]
      exact .v (f := fun h d k => _) ((loadName_pre sc x).at _ _ ((cE_pre e sc).val.at _ _ (.cons _
        ((setName_pre sc x).at _ _ .id))))
    · by_cases h2 : ∃ w a, t = .attr w a
      · obtain ⟨w, a, rfl⟩ := h2; rw [cS]
        exact .v (f := fun h d k => _) ((cE_pre w sc).val.at _ _ (.cons _ (.cons _
          ((cE_pre e sc).val.at _ _ (.cons _ (.cons _ (.cons _ .id)))))))
      · rw [cS]
        · exact fun _ => spin_pre
        · exact fun x e => h ⟨x, e⟩
        · exact fun w a e => h2 ⟨w, a, e⟩
  | .ite c a b, sc => by
    rw [cS]
    exact fun sh => ((cE_pre c sc).cond false).at _ _ _ ((cSs_pre a sc).at _ _ _ sh
      (fun a _ => a.2.2.2) (.cons _ (cSs_pre b sc sh)))
  | .forIn t it body, sc => by
    rw [cS]
    intro sh
    refine (cE_pre it sc).val.at _ _ (.cons _ (fixHead_pre (f := fun l
      (a : Option Hd × Nat × {bs : List Block // shape bs = sh}) k => _) ?_))
    refine .cons _ ((cT_pre t sc).at _ _ ?_)
    exact (cSs_pre body sc).at _ _ _ (1 :: sh) (fun a _ => congrArg (1 :: ·) a.2.2.2.2)
      (.cons _ .id)
  | .with_ items body, sc => by rw [cS]; exact cWith_pre items sc (cSs_pre body sc)
  | .try_ body hs orelse fin, sc => by
    have h1 := cSs_pre body sc
    have h2 := cHs_pre hs sc
    have h3 := cSs_pre orelse sc
    have h4 := cSs_pre fin sc
    unfold cS
    cases hs <;> cases fin <;>
      first
      | exact h1
      | exact finally_pre h1 h4
      | exact except_pre h1 h3 h2
      | exact finally_pre (except_pre h1 h3 h2) h4
  | .raise e c, sc => by
    by_cases h : e = .absent
    · subst h; rw [cS]; exact fun _ => .cons _ .id
    · by_cases h2 : c = .absent
      · subst h2; rw [cS]
        · exact .v (f := fun h d k => _) ((cE_pre e sc).val.at _ _ (.cons _ .id))
        · exact h
      · rw [cS]
        · exact .v (f := fun h d k => _) ((cE_pre e sc).val.at _ _ ((cE_pre c sc).val.at _ _
            (.cons _ .id)))
        · exact h
        · exact h2
  | .ret e, sc => by
    rw [cS]
    intro sh
    dsimp only
    split
    · exact (leave_pre _ sh).of (fun a => a.2.2) fun _ _ => rfl
    · exact (cE_pre e sc).val.at _ _ ((leave_pre _ sh).of (fun a => a.2.2) fun _ _ => rfl)
  | .pass, _ => fun _ => .id
  | .def_ id x ps ds body, sc => by
    rw [cS]
    cases ds with
    | nil => exact .v (f := fun h d k => _) (cFun_pre _ _ _ ((setName_pre sc x).at _ _ .id))
    | cons d ds => exact .v (f := fun h d k => _) ((cE_pre _ sc).val.at _ _ (cFun_pre _ _ _ (.cons _
        ((setName_pre sc x).at _ _ .id))))

theorem cSs_pre : ∀ (ss : Stmts) (sc : Scope), PS (cSs sc ss)
  | .nil, _ => fun _ => .id
  | .cons s ss, sc => by
    rw [cSs]
    exact fun sh => (cS_pre s sc).at _ _ _ sh (fun a _ => a.2.2.2) (cSs_pre ss sc sh)

theorem cWith_pre : ∀ (is : Items) (sc : Scope) {body : CoS}, PS body → PS (cWith sc is body)
  | .nil, _, _, h => h
  | .cons c t rest, sc, body, h => by
    rw [cWith]
    intro sh
    refine (cE_pre c sc).val.at _ _ (with_pre ?_ sh)
    intro sh
    have ih := cWith_pre rest sc h sh
    cases t <;> first | exact .cons _ ih | exact (cT_pre _ sc).at _ _ ih

theorem cHs_pre : ∀ (hs : Handlers) (sc : Scope),
    Pre (fun (a : Nat × Option Hd × Option Hd × Nat) k => cHs sc hs a.1 a.2.1 a.2.2.1 a.2.2.2 k)
  | .nil, _ => .id
  | .cons t x body rest, sc => by
    have hn := cHs_pre rest sc
    have hb := cSs_pre body sc
    have key : Pre (fun (a : Nat × Option Hd × Option Hd × Nat) k =>
        let next := cHs sc rest a.1 a.2.1 a.2.2.1 a.2.2.2 k
        match x with
        | none => pi a.2.2.1 .pop :: cSs sc body a.2.2.1 (a.2.2.2 + 1) [.stop]
            (pi a.2.1 .popExc :: jmp a.1 :: next)
        | some x =>
          match sc.kind x with
          | .fast =>
            let clean := pi a.2.2.1 (.const .none) :: li a.2.2.1 .setV x :: li a.2.2.1 .del x ::
              pi a.2.2.1 (.reraise 1) :: next
            li a.2.2.1 .setV x :: cSs sc body (some ⟨clean.length, a.2.2.2 + 1, true⟩)
              (a.2.2.2 + 1) [.stop]
              (pi a.2.1 .popExc :: pi a.2.1 (.const .none) :: li a.2.1 .setV x ::
                li a.2.1 .del x :: jmp a.1 :: clean)
          | _ => spin next) := by
      cases x with
      | none => exact .cons _ (hb.at _ _ (fun _ _ => [.stop]) [2] (fun _ _ => rfl)
          (.cons _ (.cons _ hn)))
      | some x =>
        dsimp only
        split
        · exact .cons _ (hb.at _ _ (fun _ _ => [.stop]) [2] (fun _ _ => rfl)
            (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
              hn))))))))))
        · exact .cons _ hn
    unfold cHs
    cases t <;> first | exact key | exact (cE_pre _ sc).val.at _ _ (.cons _ (.cons _ key))
end

end PyBC
