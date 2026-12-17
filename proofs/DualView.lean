import Ledger

set_option autoImplicit false

namespace Retry.Renewal.Ledger
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}


variable {r : Nat}

open Returns
variable {label : Bytes} {start : Cache d w}

/-- Public replay of Alice's live names. Only tags and ACK bytes are read. -/
def track : {b : Cache d w} → {n : Nat} → Flow d w label b n →
    List Nat → Book d w → List Nat
  | _, _, .done _, ns, _ => ns
  | _, _, .step _ _ _, ns, [] => ns
  | _, _, .step i g next, ns, (u,e)::rest =>
    track (next u (reply e)) (change ns i (echo i (turn (g u).last) (reply e))) rest

theorem track_twist (P : Flow d w label start r) (ns : List Nat)
    (f : Nat → Chunk d w) (hist : Book d w) :
    track P ns (twist f hist) = track P ns hist := by
  induction P generalizing ns f hist with
  | done => rfl
  | step i g next ih =>
    cases hist with
    | nil => rfl
    | cons e hist =>
      obtain ⟨u,a⟩ := e
      simp only [twist,track,reply_flip,ih]

def restore (ns : List Nat) (b : Pool w) : Pool w :=
  ns.map (fun j => (j,(maskOf b j).getD 0))

theorem lookup_mem (a : Pool w) (h : (names a).Nodup)
    (j : Nat) (z : Pad w) (mem : (j,z) ∈ a) : maskOf a j = some z := by
  induction a with
  | nil => cases mem
  | cons e a ih =>
    obtain ⟨i,v⟩ := e
    have nd := List.nodup_cons.mp h
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq; simp [maskOf]
    · have ne : i ≠ j := by
        rintro rfl
        have m : i ∈ names a := List.mem_map_of_mem rest
        exact nd.1 m
      simp [maskOf,ne,ih nd.2 rest]

theorem restore_exact (a b : Pool w) (sub : Covered a b) (front : Frontier (names a)) :
    restore (names a) b = a := by
  rw [restore,names,List.map_map]
  refine Eq.trans ?_ (List.map_id a)
  apply List.map_congr_left
  rintro ⟨j,z⟩ mem
  have m : j ∈ names a := List.mem_map_of_mem mem
  simp [← (sub j m).2,lookup_mem a front.1 j z mem]

theorem stop_plan (cfg : Config) (i c : Nat) (a b : Pool w)
    (fa : Frontier (names a))
    (go : valid (wire cfg) c (names a) i = false) :
    valid (wire cfg) c (names b) (if i ∈ names a then i else 0) = false := by
  by_cases mem : i ∈ names a
  · rw [ite_eq_left mem]
    simp only [valid,unique_count _ fa.1 _ mem,decide_eq_false_iff_not] at go
    rw [valid,decide_eq_false_iff_not]
    exact fun e => go ⟨e.1,e.2.1,trivial,e.2.2.2⟩
  · simp [mem,valid]

abbrev View (d w : Nat) := Book d w × Pool w × Pool w

/-- Real execution, including behavior after an error. This function
does not inspect the ideal outcome or the proof monitor. -/
def capture (H : Hash d w) (cfg : Config) :
    {b : Cache d w} → {n : Nat} → Flow d w label b n → Cache d w →
      Pool w → State w → Tape (Raw d w) n → View d w
  | _, _, .done _, _, a, s, .nil => ([],a,s.masks)
  | _, _, .step i g next, buf, a, s, .cons x xs =>
    if valid (wire cfg) s.checks (names a) i then
      let u := tag H ((maskOf a i).getD 0) x
      let t := turn (g u).last
      let z := window 2 H cfg label buf s (feed (g u) x)
      match z.outcome with
      | .incomplete => ([],a,s.masks)
      | .complete _ dec =>
        let ack := observeStep dec
        let grant := issued x t ack
        let a' := revise a i x grant
        let y := capture H cfg (next u ack) z.buffer a' z.state xs
        ((u,record dec)::y.1,y.2)
    else ([],a,s.masks)

def simulated (H : Hash d w) (cfg : Config) (P : Flow d w label start r)
    (ns : List Nat) (s : State w) (xs : Tape (Raw d w) r) : View d w :=
  let z := transcript H (wire cfg) (forget (plan P ns)) s xs
  (z.1,restore (track P ns z.1) z.2,z.2)
theorem coupled (H : Hash d w) (cfg : Config) (probe : Bool)
    (hl : label.length = 8) (P : Flow d w label start r) (a : Pool w)
    (s : State w) (xs : Tape (Raw d w) r) (sub : Covered a s.masks)
    (h : Frontier (names s.masks)) (fa : Frontier (names a))
    (ok : Returns.fails H (wire cfg) probe (plan P (names a)) s xs = false) :
    capture H cfg P start a s xs = simulated H cfg P (names a) s xs := by
  induction P generalizing a s with
  | done guess => cases xs; simp only [capture,simulated,plan,forget,transcript,track,restore_exact _ _ sub fa]
  | @step b r i g next ih =>
    cases xs with
    | cons x xs =>
      cases go : valid (wire cfg) s.checks (names a) i with
      | false =>
        have stop := stop_plan cfg i s.checks a s.masks fa go
        unfold names at stop
        rw [capture,ite_eq_right (by simp [go])]
        simp only [simulated,plan,forget,transcript,names,stop,Bool.false_eq_true,ite_false,
          track]
        rw [restore_exact _ _ sub fa]
      | true =>
        obtain ⟨live,enabled,matchPad⟩ := can_send _ _ sub h _ _ _ go
        have rang := of_decide_eq_true go
        have hi : i < 2^31 := rang.2.1.resolve_right (by simp [wire])
        let u := tag H ((maskOf a i).getD 0) x
        let t := turn (g u).last
        let pass := intact t.action u
        let want := ideal i s.checks (spend s.masks i) pass x
        let ack := observeStep want.1
        let grant := issued x t ack
        let a' := revise a i x grant
        let out := execute H (wire cfg) s i (t.action.body x)
        simp only [plan,live,ite_true,Returns.fails] at ok
        rw [← matchPad] at ok
        change (if valid (wire cfg) s.checks (names s.masks) i then
          if snapshot out = snapshot want ∧ guessed u t x = false then
            Returns.fails H (wire cfg) probe (plan (next u (observeStep out.1))
              (change (names a) i (echo i t (observeStep out.1)))) out.2 xs
          else true else false) = false at ok
        rw [ite_eq_left enabled] at ok
        split at ok
        next good =>
          have eq := (snapshot_exact _ _).mp good.1
          have yes : grant = echo i t ack ∧ (grant = true → pass = true) :=
            echo_correct i s.checks (spend s.masks i) u t x good.2
          have bob : want.2.masks = revise s.masks i x pass := bob_reserve ..
          have sub' : Covered a' want.2.masks := by
            rw [bob]
            exact covered_step _ _ sub h _ live _ _ _ yes.2
          have h' : Frontier (names want.2.masks) := by
            rw [bob,revise_names]
            exact frontier_step _ h i (sub i live).1 pass
          have rest : Returns.fails H (wire cfg) probe (plan (next u ack) (names a')) want.2 xs =
              false := by
            rw [eq] at ok
            unfold a'
            rw [revise_names,yes.1]
            exact ok
          have fa' : Frontier (names a') := by
            rw [show names a' = change (names a) i grant from revise_names ..]
            exact frontier_step _ fa i live grant
          have tail := ih u ack a' want.2 xs sub' h' fa' rest
          rw [capture,ite_eq_left go]
          have e : window 2 H cfg label b s (feed (g u) x) =
              ⟨.complete i want.1,(feed (g u) x).length,remaining (g u),want.2⟩ := by
            rw [batch_exact H cfg s _ x hl rang.1 hi]
            change Receiver.Result.mk (.complete i out.1) _ _ out.2 = _
            rw [eq]
          dsimp only
          rw [e]
          dsimp only
          rw [tail]
          conv => rhs; unfold simulated
          rw [plan,ite_eq_left live,forget,transcript,ite_eq_left enabled,← matchPad]
          dsimp only
          rw [track,redact]
          have nameEq : change (names a) i (echo i t ack) = names a' := by
            unfold a'
            rw [revise_names,yes.1]
          rw [nameEq]
          rfl
        next => contradiction

def countView (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Flow d w label start r) (c : Nat) (ns : List Nat)
    (T : View d w → K → Bool) (spec : Bool) :=
  joint ks ns fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (T (if spec then simulated (h k) cfg P ns ⟨p,c⟩ xs
      else capture (h k) cfg P start p ⟨p,c⟩ xs) k)

theorem compare_view (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Flow d w label start r) (hl : label.length = 8) (c : Nat) (ns : List Nat)
    (front : Frontier ns) (T : View d w → K → Bool) (a b : Bool) :
    countView ks h cfg P c ns T a ≤ countView ks h cfg P c ns T b +
      Returns.bad ks h (wire cfg) false (plan P ns) c ns := by
  unfold countView Returns.bad joint Returns.losses
  rw [← mass_add]
  apply mass_mono
  intro k
  rw [← mass_add]
  apply Ticket.mass_mono_mem
  intro p hp
  rw [← mass_add]
  apply mass_mono
  intro xs
  cases e : Returns.fails (h k) (wire cfg) false (plan P ns) ⟨p,c⟩ xs with
  | true =>
    simp only [flag,ite_true]
    cases a <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> split <;> omega
  | false =>
    have en : names p = ns := stock_names ns p hp
    have fa : Frontier (names p) := by rw [en]; exact front
    have eq := coupled (h k) cfg false hl P p ⟨p,c⟩ xs
      (fun j mem => ⟨mem,rfl⟩) fa fa (by rw [en]; exact e)
    rw [en] at eq
    rw [eq,ite_self,ite_self]
    exact Nat.le_add_right _ _

def translate (f : Nat → Chunk d w) (z : View d w) : View d w := (twist f z.1,z.2)

/-- Exact joint translation invariance of the reference experiment,
which also reconstructs Alice's reserve after losses. -/
theorem uniform_view (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Flow d w label start r) (c : Nat) (ns : List Nat)
    (T : View d w → K → Bool) (f : Nat → Chunk d w) :
    countView ks h cfg P c ns (fun z => T (translate f z)) true =
      countView ks h cfg P c ns T true := by
  let F : Test K d w := fun book k p => flag (T (book,restore (track P ns book) p,p) k)
  have eq := chunks_uniform ks h (wire cfg) (forget (plan P ns)) c ns f F
  unfold score testCount at eq
  simp only [shifted,F,track_twist] at eq
  exact eq

def weight : Nat := 2^64 * 2^8448

def viewCost (cfg : Config) (P : Flow 1024 8 label [] r) (c : Nat) :=
  Returns.bad (byteKeys 1064) pilot3Hash (wire cfg) false (plan P Octet.up) c Octet.up

def factor (blind : Bool) (n : Nat) :=
  (((if blind then n else 2*n) * 2^8448 + n * 2^64) *
    total 1024 8 n (byteKeys 1064).length Octet.up)

theorem bound_cost (cfg : Config) (P : Flow 1024 8 label [] r) (c : Nat)
    (blind : Bool) (ok : blind = true → silent (plan P Octet.up)) :
    weight * viewCost cfg P c ≤ factor blind r := by
  unfold weight viewCost factor
  cases blind with
  | false =>
    have b := Returns.pilot3_renewal false c cfg (plan P Octet.up)
    simp only [extra,Bool.false_eq_true,ite_false,Nat.add_zero] at b
    exact b
  | true =>
    have e : Returns.bad (byteKeys 1064) pilot3Hash (wire cfg) false (plan P Octet.up)
        c Octet.up =
        Renewal.bad (byteKeys 1064) pilot3Hash (wire cfg) false (forget (plan P Octet.up)) c
          Octet.up := by
      simp only [Returns.bad,Renewal.bad,Returns.losses,Renewal.losses,
        silent_eq _ _ _ _ _ _ (ok rfl)]
    rw [e]
    have b := Renewal.pilot3_renewal false c cfg (forget (plan P Octet.up))
    simp only [extra,Bool.false_eq_true,ite_false,Nat.add_zero] at b
    exact b

/-- Both directions of the comparison, for any test of the history,
accepted chunks, both actual reserves and long-term secret. -/
theorem pilot3_joint (cfg : Config) (P : Flow 1024 8 label [] r)
    (hl : label.length = 8) (c : Nat)
    (T : View 1024 8 → Bytes → Bool) (a b : Bool)
    (blind : Bool) (ok : blind = true → silent (plan P Octet.up)) :
    let value := countView (byteKeys 1064) pilot3Hash cfg P c Octet.up T
    weight * value a ≤ weight * value b + factor blind r := by
  have e := Nat.mul_le_mul_left weight
    (compare_view (byteKeys 1064) pilot3Hash cfg P hl c Octet.up roots T a b)
  rw [Nat.mul_add weight] at e
  exact Nat.le_trans e (Nat.add_le_add_left (bound_cost cfg P c blind ok) _)

/-- A direct real-vs-real corollary, at twice the coupling cost. -/
theorem pilot3_chunks (cfg : Config) (P : Flow 1024 8 label [] r)
    (hl : label.length = 8) (c : Nat)
    (T : View 1024 8 → Bytes → Bool) (f : Nat → Chunk 1024 8)
    (blind : Bool) (ok : blind = true → silent (plan P Octet.up)) :
    let value := fun test => countView (byteKeys 1064) pilot3Hash cfg P c Octet.up test false
    weight * value (fun z => T (translate f z)) ≤
      weight * value T + 2 * factor blind r := by
  have a := pilot3_joint cfg P hl c (fun z => T (translate f z)) false true blind ok
  have b := pilot3_joint cfg P hl c T true false blind ok
  simp only at a b ⊢
  rw [uniform_view] at a
  rw [Nat.two_mul,← Nat.add_assoc]
  exact Nat.le_trans a (Nat.add_le_add_right b _)

end Retry.Renewal.Ledger
