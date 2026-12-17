import Six
set_option autoImplicit false

/-!
# The command script of the fixed client

The commands that `Fixture.command` issues in one epoch (`commands`, `finishCalls`), the proof
that the dispatcher follows them (`follow_epoch`, `final_script`), and the link from the script
to a run of the translated controller (`direct`, `scripted`, `concrete`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch.Fixture
open Host.Execution Host.HashBridge Counting

abbrev HistoryLog := List (Option Shown)
def req (e j : Nat) : Loose Request :=
  .val ⟨.val 1,.val 1,.val 2,.val (e : Int),.val ((21*e+j : Nat) : Int)⟩

def follows (pre : HistoryLog) : List Command → HistoryLog → Prop
  | [],[] => True
  | cmd::rest,o::os => command pre = some cmd ∧ follows (pre ++ [o]) rest os
  | _,_ => False

theorem concat (pre : HistoryLog) (cs ds : List Command) (xs ys : HistoryLog)
    (a : follows pre cs xs) (b : follows (pre ++ xs) ds ys) :
    follows pre (cs ++ ds) (xs ++ ys) := by
  induction cs generalizing xs pre with
  | nil =>
    cases xs with
    | nil => simpa using b
    | cons => contradiction
  | cons c cs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [follows] at a
      rw [List.cons_append,List.cons_append,follows]
      exact ⟨a.1,ih _ _ a.2 (by simpa using b)⟩

def commands (epoch j : Nat) (f : Bytes × Bytes) (ack : Bytes) : List Command :=
  [.start (req epoch j),.receive (req epoch (j+1)) (.val [.val f.1,.val f.2]),
    .finish (req epoch (j+2)) (.val ack)]

theorem follow_step (pre : HistoryLog) (e i : Nat) (lo : 8 ≤ i) (hi : i < 14)
    (range : e < 4) (pos : pre.length = 23*e + (3*(i-8)+1))
    (a : Device) (p x : Bytes) :
    follows pre (commands e (3*(i-8)+1) (Spec.frames mathematical a.roundKey p i x)
      (word i ++ (mat x).ack)) (outputs a i p x) := by
  let j := 3*(i-8)+1
  have base : pre.length = 23*e+j := pos
  have mod0 : pre.length % 23 = j := by omega
  have mod1 : (pre.length+1) % 23 = j+1 := by omega
  have mod2 : (pre.length+1+1) % 23 = j+2 := by omega
  have d0 : pre.length / 23 = e := by omega
  have d1 : (pre.length+1) / 23 = e := by omega
  have d2 : (pre.length+1+1) / 23 = e := by omega
  simp only [commands,outputs,follows,command,List.length_append,List.length_singleton,
    d0,d1,d2,mod0,mod1,mod2,show (j+2)%3=0 by omega,show (j+1)%3=2 by omega,
    show j%3=1 by omega,Nat.not_le.mpr range,ite_false,show j ≠ 0 by omega,
    show j ≤ 18 by omega,show j+1 ≤ 18 by omega,show j+2 ≤ 18 by omega,
    Nat.succ_ne_zero,ite_true,List.getLast?_append]
  simp [j,req]

inductive Calls (e : Nat) : Nat → HistoryLog → List Command → Prop where
  | endOf (i : Nat) : Calls e i [] []
  | hop {i x y ack tail cs} (more : Calls e (i+1) tail cs) :
    Calls e i (some (.frames [x,y]) :: some (.reply (some ack)) :: some (.verdict true) :: tail)
      (commands e (3*(i-8)+1) (x,y) ack ++ cs)

theorem follow_all {a i xs js ys} (ex : Exchanges a i xs js ys)
    (e : Nat) (range : e < 4) (lo : 8 ≤ i) (hi : i+xs.length ≤ 14)
    (pre : HistoryLog) (pos : pre.length = 23*e + (3*(i-8)+1)) :
    ∃ cs, Calls e i ys cs ∧ follows pre cs ys := by
  induction ex generalizing pre with
  | empty => exact ⟨[],.endOf _,trivial⟩
  | @more a i x xs p js ys m tail ih =>
    simp only [List.length_cons] at hi
    obtain ⟨cs,c,h⟩ := ih (by omega) (by omega) (pre ++ outputs a i p x)
      (by simp [outputs]; omega)
    exact ⟨_,.hop c,concat _ _ _ _ _ (follow_step pre e i lo (by omega) range pos a p x) h⟩

def finishCalls (e : Nat) (t : Bytes) : List Command :=
  [.release (req e 19) (.val [.val 12,.val 13]),.offer (req e 20),
   .rotate (req e 21) (.val t),.close]

theorem end_calls (pre : HistoryLog) (e : Nat) (bound : e < 3)
    (pos : pre.length = 23*e+19) (b : Batch) (ticket : Bytes) :
    follows pre (finishCalls e ticket)
      [some (.batch b),some (.document ticket),some (.epoch (e+1)),none] := by
  have casesE : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases casesE with rfl|rfl|rfl <;>
    simp [finishCalls,follows,command,pos,req,List.getLast?_append]

theorem follow_epoch {a xs js ys} (ex : Exchanges a 8 xs js ys) (six : xs.length = 6)
    (e : Nat) (bound : e < 3) (pre : HistoryLog) (pos : pre.length = 23*e)
    (b : Batch) (ticket : Bytes) :
    ∃ cs, Calls e 8 ys cs ∧
      follows pre (.construct (.val 1) :: (cs ++ finishCalls e ticket))
        (none :: (ys ++ [some (.batch b),some (.document ticket),some (.epoch (e+1)),none])) := by
  obtain ⟨cs,h,run⟩ := follow_all ex e (by omega) (by decide) (by omega)
    (pre ++ [none]) (by simp [pos])
  have ly := (projection ex).2.1
  refine ⟨cs,h,?_⟩
  rw [follows]
  constructor
  · have z : pre.length % 23 = 0 := by omega
    have v : pre.length / 23 < 4 := by omega
    simp [command,z,Nat.not_le.mpr v]
  · exact concat _ _ _ _ _ run (end_calls _ e bound (by simp; omega) b ticket)


theorem length_follows {pre cs xs} (ok : follows pre cs xs) : cs.length = xs.length := by
  induction cs generalizing pre xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons c cs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [follows] at ok
      exact congrArg Nat.succ (ih ok.2)

def attach (i : Nat) : List Command → List (List Bytes) → List Call
  | c::cs,w::ws => (c,{env (i+1) with coins := w}) :: attach (i+1) cs ws
  | _,_ => []

theorem direct (p : Process) (pre : HistoryLog) (cs : List Command)
    (ws : List (List Bytes)) (xs : HistoryLog) (f : follows pre cs xs)
    (sz : ws.length = cs.length)
    (actual : (trace _root_.profile6 p (attach pre.length cs ws)).2 = xs) :
    advance fixed ⟨p,pre,false⟩ ws =
      ⟨(trace _root_.profile6 p (attach pre.length cs ws)).1,pre ++ xs,false⟩ := by
  induction cs generalizing p pre xs ws with
  | nil =>
    cases xs with
    | nil => simp at sz; subst ws; simp [advance,attach,trace]
    | cons => contradiction
  | cons c cs ih =>
    cases ws with
    | nil => simp at sz
    | cons w ws =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        rw [follows] at f
        simp only [attach,trace,List.cons.injEq] at actual
        have choice : (driver fixed).act pre = some (c,env (pre.length+1)) := by
          simp [driver,fixed,f.1]
        simp only [advance,Bool.false_eq_true,ite_false,choice,attach,trace,actual.1]
        have go := ih _ _ _ _ f.2 (by simpa using sz) (by simp; exact actual.2)
        simpa using go

theorem scripted (seed : Bytes) (len : seed.length = 2272)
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
      StartPair t (transferSeed x y z) (lab+1) (depth+1) := by
  obtain ⟨js,ys,mid,batch,t,ex,_,_,_,_,_,_,_,⟨out,played,ly,⟨ticket,h⟩,vis⟩,ep,sz,nxt⟩ :=
    epoch_journal seed len lab depth fit s ready x y z w u v sizes row site nd q kind names depthOk ok
  rw [depthEq] at h ep
  obtain ⟨cs,_,f⟩ := follow_epoch ex rfl depth range pre pos batch ticket
  have p := play_append s t t _ [[]] _ [none] played (by rfl)
  have full := play_append s s t [[]] _ [none] _ (by rfl) p
  have follow : follows pre (.construct (.val 1) :: (cs ++ finishCalls depth ticket))
      ([none] ++ (out ++ [none])) := by simpa [h] using f
  refine ⟨_,_,_,_,full,follow,?_,?_,ep,sz,nxt⟩
  · rw [length_follows follow]; simp [ly]
  · rw [vis_append,vis_append,vis]
    rw [show visibleLog false [none] = [] from rfl,List.append_nil,List.nil_append]

def retire (q : Commit.Request) : Journal := [some .stop,some (.site q)]

theorem revoke_seen (s : State) (row : SiteRow) (site : s.site = some row)
    (q : Commit.Request) (kind : q.kind = 3) :
    ∃ t, play s [retire q] = some (t,[none]) ∧ t.off = true ∧
      ∃ y, t.site = some y ∧ y.revoked = true ∧ y.spent = row.spent := by
  simp [play,retire,replay,event,perform,site,siteApply,Commit.transaction,kind,
    writeBack,ledgerOf]

theorem final_script (seed : Bytes) (len : seed.length = 2272)
    (lab depth : Nat) (fit : lab+1 < 2^64)
    (s : State) (ready : StartPair s seed lab depth)
    (x y z w u v : Bytes)
    (sizes : ∀ a ∈ [x,y,z,w,u,v], a.length = 2192)
    (row : SiteRow) (site : s.site = some row) (nd : row.spent.Nodup)
    (q : Commit.Request) (kind : q.kind = 2) (names : q.names = [12,13])
    (depthOk : q.point.epoch = depth) (ok : Commit.permits (ledgerOf row) q = true)
    (final : depth = 3) (pre : HistoryLog) (pos : pre.length = 69)
    (rev : Commit.Request) (kill : rev.kind = 3) :
    ∃ js cs out t, play s js = some (t,out) ∧ follows pre cs out ∧ cs.length = 23 ∧
      visibleLog false out = traffic 8 [x,y,z,w,u,v] ∧
      t.off = true ∧ ∃ r, t.site = some r ∧ r.revoked = true ∧
        r.spent = [(3,12),(3,13)] ++ row.spent := by
  rw [final] at ready depthOk
  obtain ⟨js,ys,t,batch,ex,first,hold,_,_,_,st,_⟩ :=
    six seed len lab 3 none none fit s ready.1 ready.2 x y z w u v sizes
  obtain ⟨mid,last,_,_,_,r,rsite,spent⟩ :=
    paid t batch row q (st.trans site) hold kind ok nd
  have joined := fuse js ys s t mid withdrawn (publish q) (.batch batch) first last
  obtain ⟨u,ret,off,z',reg,flag,rowsEq⟩ := revoke_seen mid r rsite rev kill
  have p := play_append _ _ _ _ _ _ _ joined ret
  have c := play_append _ _ u _ [[],[]] _ [none,none] p (by rfl)
  have full := play_append s s u [[]] _ [none] _ (by rfl) c
  obtain ⟨_,ly,vis⟩ := projection ex
  change ys.length = 18 at ly
  obtain ⟨cs,_,run⟩ := follow_all ex 3 (by decide) (by decide) (by simp)
    (pre ++ [none]) (by simp [pos])
  let tail := [Command.release (req 3 19) (.val [.val 12,.val 13]),.revoke,.close,.close]
  have endOk : follows ((pre ++ [none]) ++ ys) tail [some (.batch batch),none,none,none] := by
    simp [follows,tail,command,pos,ly,req]
  have f : follows pre (.construct (.val 1) :: (cs ++ tail))
      ([none] ++ (((ys ++ [some (.batch batch)]) ++ [none]) ++ [none,none])) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append,follows]
    exact ⟨by simp [command,pos],concat _ _ _ _ _ run endOk⟩
  refine ⟨_,_,_,_,full,f,?_,?_,off,z',reg,flag,?_⟩
  · rw [length_follows f]; simp [ly]
  · rw [vis_append,vis_append,vis_append,vis_append,vis]
    simp [visibleLog,List.filterMap_cons,project]
  · rw [rowsEq,spent,Commit.blocks,names,depthOk]; rfl

theorem concrete (p : Process) (s t : State) (pre : HistoryLog) (cs : List Command)
    (ws : List (List Bytes)) (xs : HistoryLog) (js : List Journal)
    (f : follows pre cs xs) (sz : ws.length = cs.length)
    (h : Records p s (attach pre.length cs ws) js)
    (played : play s js = some (t,xs)) :
    (advance fixed ⟨p,pre,false⟩ ws).shown = pre ++ xs := by
  obtain ⟨u,z⟩ := records_play h
  rw [played] at z
  have val := (Prod.mk.inj (Option.some.inj z)).2.symm
  rw [direct p pre cs ws xs f sz val]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch.Fixture
