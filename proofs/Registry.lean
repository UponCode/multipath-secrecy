import Launch
set_option autoImplicit false

/-!
# Local actions and the site registry

Actions that do not write the site registry commute with clearing it (`local_action`). A
journal without site writes replays to the same local state (`strip_eq`, `enact`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch.Fixture
open Host.Execution

def clearSite (s : State) := {s with site := none}

def independent : Execution.Action → Bool
  | .site _ | .spend _ => false
  | _ => true

theorem local_action (s : State) (a : Execution.Action) (ok : independent a = true) :
    (perform s a).map clearSite = perform (clearSite s) a := by
  cases a <;> try contradiction
  all_goals
    simp [perform,clearSite,State.alice,State.bob,State.withDev,Option.map_bind,Function.comp_def]
    <;> try rfl
  case fetch =>
    congr 1; funext d; congr 1; funext pair
    rcases pair with ⟨b,_ | _⟩
    · dsimp only; split <;> rfl
    · rfl
  case handOver =>
    congr 1; funext d
    generalize List.take 4 (Sql.whole d) = rows
    split <;> rfl

def bare (s : State × List Shown) := (clearSite s.1,s.2)

def withoutWrites : Option Execution.Action → Journal
  | some (.site _) => []
  | a => [a]

def localEvent (s : State × List Shown) (a : Option Execution.Action) :=
  match a with
  | some (.spend _) =>
    match s.1.hold with
    | some (b,true) => some ({s.1 with hold := none,box := some (.batch b)},s.2)
    | _ => none
  | _ => event s a

theorem event_eq (s t : State × List Shown) (a : Option Execution.Action)
    (h : event s a = some t) :
    (withoutWrites a).foldlM localEvent (bare s) = some (bare t) := by
  cases a with
  | none =>
    cases hs : s.1.box with
    | none => simp [event,hs] at h
    | some x =>
      simp [event,hs] at h
      subst t
      simp [withoutWrites,bare,clearSite,localEvent,event,hs]
  | some a =>
    obtain ⟨d,p,rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases ok : independent a = true
    · have eq := local_action s.1 a ok
      rw [p] at eq
      have w : withoutWrites (some a) = [some a] := by cases a <;> first | rfl | contradiction
      have l : localEvent (bare s) (some a) = event (bare s) (some a) := by
        cases a <;> first | rfl | contradiction
      rw [w,List.foldlM_cons,l]
      simp [event,bare,← eq]
    · cases a <;> try contradiction
      case site q =>
        simp [perform,Option.bind_eq_some_iff] at p
        obtain ⟨_,_,_,_,rfl⟩ := p
        rfl
      case spend q =>
        cases hh : s.1.hold with
        | none => simp [perform,hh] at p
        | some b =>
          obtain ⟨batch,f⟩ := b
          cases f <;> simp [perform,hh,Option.bind_eq_some_iff] at p
          obtain ⟨_,_,_,_,rfl⟩ := p
          simp [withoutWrites,localEvent,bare,clearSite,hh]

def strip (js : List Journal) := js.map (List.flatMap withoutWrites)

theorem replay_eq (s t : State × List Shown) (j : Journal)
    (h : replay s j = some t) :
    (j.flatMap withoutWrites).foldlM localEvent (bare s) = some (bare t) := by
  induction j generalizing s with
  | nil => simp [replay] at h; subst t; rfl
  | cons a j ih =>
    simp only [replay,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,tail⟩ := h
    rw [List.flatMap_cons,List.foldlM_append,event_eq s u a hu]
    exact ih u tail

def localPlay (s : State) : List Journal → Option (State × HistoryLog)
  | [] => some (s,[])
  | j::js => do
    let (u,o) ← j.foldlM localEvent (s,[])
    let (v,rest) ← localPlay u js
    return (v,o.head?::rest)

theorem strip_eq (s t : State) (js : List Journal) (xs : HistoryLog)
    (h : play s js = some (t,xs)) :
    localPlay (clearSite s) (strip js) = some (clearSite t,xs) := by
  induction js generalizing s xs with
  | nil =>
    simp [play] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | cons j js ih =>
    simp only [play,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨u,os⟩,first,⟨v,ys⟩,rest,eq⟩ := h
    simp at eq
    rcases eq with ⟨rfl,rfl⟩
    have p := replay_eq _ _ _ first
    unfold bare at p
    rw [strip,List.map_cons,localPlay]
    simp only [p,Option.bind_eq_bind,Option.bind]
    exact (by unfold strip at *; rw [ih _ _ rest]; rfl)

theorem enact (p : Process) (s ref t : State) (pre : HistoryLog) (cs : List Command)
    (ws : List (List Bytes)) (xs : HistoryLog) (js model : List Journal)
    (f : follows pre cs xs) (sz : ws.length = cs.length)
    (init : clearSite s = clearSite ref)
    (h : Records p s (attach pre.length cs ws) js)
    (actions : strip js = strip model)
    (played : play ref model = some (t,xs)) :
    (advance fixed ⟨p,pre,false⟩ ws).shown = pre ++ xs ∧
    ∃ u, play s js = some (u,xs) ∧ clearSite u = clearSite t := by
  obtain ⟨u,e⟩ := records_play h
  have z := strip_eq _ _ _ _ e
  rw [init,actions,strip_eq _ _ _ _ played] at z
  obtain ⟨same,shown⟩ := Prod.mk.inj (Option.some.inj z)
  rw [direct p pre cs ws xs f sz shown.symm]
  rw [← shown] at e
  exact ⟨rfl,u,e,same.symm⟩


theorem represented {p s cs js} (records : Records p s cs js)
    (init : Represents p s ∧ SafeSize s) :
    ∃ u, play s js = some (u,(trace _root_.profile6 p cs).2) ∧
      Represents (trace _root_.profile6 p cs).1 u ∧ SafeSize u := by
  induction records with
  | done => exact ⟨_,rfl,init⟩
  | @step m s c t j cs rest h more ih =>
    obtain ⟨u,z,rep⟩ := ih ⟨h.2.1,sized_history init.2 h.1⟩
    refine ⟨u,?_,rep⟩
    have k := h.2.2 []
    obtain ⟨a,b⟩ := c
    simp only [play,k,List.nil_append,Option.bind_eq_bind,Option.bind,z,trace]
    cases (m.next _root_.profile6 a b).2 <;> rfl

theorem from_model (p : Process) (s ref t : State) (pre : HistoryLog) (cs : List Command)
    (ws : List (List Bytes)) (xs : HistoryLog) (js model : List Journal)
    (f : follows pre cs xs) (sz : ws.length = cs.length)
    (init : clearSite s = clearSite ref) (rep : Represents p s ∧ SafeSize s)
    (h : Records p s (attach pre.length cs ws) js)
    (actions : strip js = strip model)
    (played : play ref model = some (t,xs)) :
    let endRun := advance fixed ⟨p,pre,false⟩ ws
    endRun.shown = pre ++ xs ∧ endRun.halted = false ∧
    ∃ u, Represents endRun.proc u ∧ SafeSize u ∧ clearSite u = clearSite t := by
  obtain ⟨_,u,e,same⟩ := enact p s ref t pre cs ws xs js model f sz init h actions played
  obtain ⟨v,g,repr⟩ := represented h rep
  rw [e] at g
  obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj g)
  dsimp only
  rw [direct p pre cs ws xs f sz eq.symm]
  exact ⟨rfl,rfl,_,repr.1,repr.2,same⟩

theorem concrete_epoch (seed : Bytes) (len : seed.length = 2272)
    (lab depth : Nat) (fit : lab+1 < 2^64)
    (s : State) (ready : StartPair s seed lab depth)
    (x y z w u v : Bytes)
    (sizes : ∀ a ∈ [x,y,z,w,u,v], a.length = 2192)
    (row : SiteRow) (site : s.site = some row) (nd : row.spent.Nodup)
    (q : Commit.Request) (kind : q.kind = 2) (names : q.names = [12,13])
    (depthOk : q.point.epoch = depth) (ok : Commit.permits (ledgerOf row) q = true)
    (depthEq : s.epoch = depth) (range : depth < 3)
    (pre : HistoryLog) (pos : pre.length = 23*depth) :
    ∃ js cs out t,
      play s js = some (t,out) ∧
      follows pre cs out ∧ cs.length = 23 ∧
      visibleLog false out = traffic 8 [x,y,z,w,u,v] ++
        [document (labelPair lab) (dataBytes seed) (valBlock x) (valBlock y) (valBlock z) (valBlock w)] ∧
      t.epoch = depth+1 ∧ (transferSeed x y z).length = 2272 ∧
      StartPair t (transferSeed x y z) (lab+1) (depth+1) ∧
      ∀ (p : Process) (st : State) (actual : List Journal),
        Represents p st ∧ SafeSize st → clearSite st = clearSite s →
        let ws := distribute slots [x,y,z,w,u,v] []
        Records p st (attach pre.length cs ws) actual → strip actual = strip js →
        let finish := advance fixed ⟨p,pre,false⟩ ws
        finish.shown = pre ++ out ∧ finish.halted = false ∧
        ∃ next, Represents finish.proc next ∧ SafeSize next ∧
          next.epoch = depth+1 ∧ StartPair next (transferSeed x y z) (lab+1) (depth+1) := by
  obtain ⟨js,cs,out,t,played,f,sz,vis,ep,ln,nxt⟩ :=
    scripted seed len lab depth fit s ready x y z w u v sizes row site nd q kind names
      depthOk ok depthEq range pre pos
  refine ⟨js,cs,out,t,played,f,sz,vis,ep,ln,nxt,?_⟩
  intro p st actual rep init ws recs same
  obtain ⟨showEq,live,next,representation,size,e⟩ := from_model p st s t pre cs ws out actual js
    f (by rw [sz]; exact width slots _ _ |>.trans slot_count) init rep recs same played
  refine ⟨showEq,live,next,representation,size,?_,?_⟩
  · exact (congrArg State.epoch e).trans ep
  · change StartPair (clearSite next) _ _ _
    rw [e]
    exact nxt

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch.Fixture
