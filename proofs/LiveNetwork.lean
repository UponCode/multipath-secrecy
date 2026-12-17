import LiveBudget

set_option autoImplicit false

namespace Retry.Renewal.Live
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)
open Ledger (Book Entry record reply Chunk)
variable {d w m r : Nat} {K : Type}

open Post (Slot Move publicTag gate act stamp chosen solo_fixed vote allowed privateRow Aligned
  align_gate align_next stage retained feed remaining segment_exact Rule strike later Ballot Pay
  localPay remotePay credited tl no_unbacked PairView quota overhead wideHash wide_xu)
open Returns (Cache names Frontier)
variable {label : Bytes} {start : Cache d w}

/-!
# Online strategies over serialized window checks
This interface is deliberately strong. The continuation can read the
accepted block itself before choosing the next slot, including later
ACKs. The current slot's ballot uses the current ACK and earlier entries.
Alice's local comparison still uses the authentic word she drew.
-/
theorem match_pay (H : Hash d w) (cfg : Rules) (P : Policy d w m r) (s : State w)
    (xs : Tape (Raw d w) r) (g : Rule d w) (ok : lucky H cfg P s xs g = false) :
    let book := (transcript H cfg P s xs).1
    localPay xs book (g book) = remotePay book (g book) := by
  induction P generalizing s g with
  | done => cases xs; rfl
  | step i act next ih =>
    cases xs with
    | cons x xs =>
      cases go : valid cfg s.checks (s.masks.map Prod.fst) i with
      | false => simp only [transcript,go,Bool.false_eq_true,ite_false,localPay,remotePay]
      | true =>
        let u := tag H ((maskOf s.masks i).getD 0) x
        let pass := intact (act u) u
        let out := ideal i s.checks (spend s.masks i) pass x
        let a := record out.1
        let ys := (transcript H cfg (next u a) out.2 xs).1
        simp only [lucky,go,ite_true,Bool.or_eq_false_iff] at ok
        have tail := ih u a out.2 xs (later g u a) ok.2
        have head : (if g ((u,a)::ys) 0 = some (Returns.token x)
            then some (legitimate 0 x).1.chunk else none) = credited a (g ((u,a)::ys) 0) := by
          have miss : strike g u a x ys = false := ok.1
          unfold strike at miss
          generalize g ((u,a)::ys) 0 = v at miss ⊢
          cases e : pass with
          | true =>
            have ha : a = some ((legitimate i x).2,(legitimate 0 x).1.chunk) := by
              unfold a out; rw [e]; rfl
            rw [ha,credited,Ledger.Demo.forwarded]
          | false =>
            have ha : a = none := by unfold a out; rw [e]; rfl
            simp [ha] at miss
            simp [credited,ha,miss]
        simp only [transcript,go,ite_true,localPay,remotePay]
        exact congr (congrArg List.cons head) tail

inductive Net (d w m : Nat) (label : Bytes) : Cache d w → Nat → Type where
  | done {b : Cache d w} : Net d w m label b 0
  | step {b : Cache d w} {n : Nat} (i : Nat) (a : Move d w m label b i)
      (next : ∀ z : Pad w, Entry d w → Net d w m label (remaining (a.batch z)) n) :
      Net d w m label b (n+1)

def compile : {b : Cache d w} → {n : Nat} → Net d w m label b n →
    List (Slot w) → Policy d w m n
  | _, _, .done, _ => .done none
  | _, _, .step j a next, prev =>
    .step (gate j a.own prev) (act a) fun u ack =>
      compile (next (publicTag a.own u) ack) (prev ++ [stamp a u (reply ack)])

def logOf : {b : Cache d w} → {n : Nat} → Net d w m label b n → Book d w → List (Slot w)
  | _, _, .done, _ => []
  | _, _, .step _ _ _, [] => []
  | _, _, .step _ a next, (u,e)::ys =>
    stamp a u (reply e) :: logOf (next (publicTag a.own u) e) ys

def ballot (P : Net d w m label start r) : Rule d w := fun book => vote (logOf P book)

def run (H : Hash d w) (cfg : Config) :
    {b : Cache d w} → {n : Nat} → Net d w m label b n → List (Slot w) →
    Cache d w → Pool w → State w → Tape (Raw d w) n → Book d w × Pool w
  | _, _, .done, _, _, _, s, .nil => ([],s.masks)
  | _, _, .step j a next, prev, buf, store, s, .cons x xs =>
    if valid (wire cfg) s.checks (names s.masks) (gate j a.own prev) then
      let u := tag H ((maskOf store j).getD 0) x
      let z := window m H cfg label buf s (feed (chosen a u) x)
      match z.outcome with
      | .incomplete => ([],s.masks)
      | .complete _ dec =>
        let e := record dec
        let out := run H cfg (next (publicTag a.own u) e)
          (prev ++ [privateRow a u (reply e) x]) z.buffer (stage store j x a.own) z.state xs
        ((u,e)::out.1,out.2)
    else ([],s.masks)

theorem run_eq (H : Hash d w) (cfg : Config) (hl : label.length = 8)
    (P : Net d w m label start r) (localLog prev : List (Slot w)) (store : Pool w)
    (s : State w) (xs : Tape (Raw d w) r)
    (sub : Returns.Covered s.masks store) (front : Frontier (names s.masks))
    (ready : Aligned localLog prev
      (logOf P (transcript H (wire cfg) (compile P prev) s xs).1))
    (luck : lucky H (wire cfg) (compile P prev) s xs (ballot P) = false)
    (ok : fails H (wire cfg) false (compile P prev) s xs = false) :
    run H cfg P localLog start store s xs =
      transcript H (wire cfg) (compile P prev) s xs := by
  induction P generalizing localLog prev store s with
  | done => cases xs; rfl
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      have gateEq := align_gate _ _ _ ready j a.own
      cases go : valid (wire cfg) s.checks (names s.masks) (gate j a.own prev) with
      | false =>
        unfold names at go
        simp only [run,gateEq,compile,transcript,names,go,Bool.false_eq_true,ite_false]
      | true =>
        obtain ⟨enable,lo,hi,live,_⟩ := allowed cfg s j a.own prev go
        have eq := (sub j live).2
        let u := tag H ((maskOf store j).getD 0) x
        let pass := intact (act a u) u
        let want := ideal j s.checks (spend s.masks j) pass x
        let out := execute H (wire cfg) s j ((act a u).body x)
        let e := record want.1
        have own : pass = true → a.own = true := by
          cases hh : a.own
          · exact fun p => Bool.noConfusion
              (p.symm.trans (solo_fixed a u u x x hh).2)
          · exact fun _ => rfl
        unfold names at go
        rw [compile,fails,ite_eq_left go,enable,eq] at ok
        dsimp only at ok
        split at ok
        next same =>
          have step : out = want := (snapshot_exact _ _).mp same
          have win : window m H cfg label b s (feed (chosen a u) x) =
              ⟨.complete j want.1,(feed (chosen a u) x).length,remaining (chosen a u),want.2⟩ := by
            rw [segment_exact H cfg s _ x hl lo hi]
            change Receiver.Result.mk (.complete j out.1) _ _ out.2 = _
            rw [step]
          have bob : want.2.masks = Returns.revise s.masks j x pass := Returns.bob_reserve ..
          have after : Returns.Covered want.2.masks (stage store j x a.own) := by
            rw [bob]; exact retained _ _ sub front _ live x _ _ own
          have shape : Frontier (names want.2.masks) := by
            rw [bob,Returns.revise_names]
            exact Returns.frontier_step _ front _ live pass
          have tail : fails H (wire cfg) false (compile (next (publicTag a.own u) e)
              (prev ++ [stamp a u (reply e)])) want.2 xs = false := by
            unfold e
            rw [← step]
            exact ok
          let prev' := prev ++ [stamp a u (reply e)]
          let P' := next (publicTag a.own u) e
          let log := (transcript H (wire cfg) (compile P' prev') want.2 xs).1
          rw [compile,transcript,ite_eq_left go,enable,eq] at ready
          change Aligned localLog prev (stamp a u (reply e) :: logOf P' log) at ready
          rw [compile,lucky,ite_eq_left go,enable,eq] at luck
          change (_ || _) = false at luck
          have clear := Bool.or_eq_false_iff.mp luck
          have early : strike (ballot (.step j a next)) u e x log = false := clear.1
          have late : lucky H (wire cfg) (compile P' prev') want.2 xs (ballot P') = false :=
            clear.2
          have agree : reply e = some (legitimate j x).2 ∨
              (reply e = none ∧ vote (stamp a u (reply e)::logOf P' log) 0 ≠
                some (Returns.token x)) := by
            have hit : e = none ∨ e = some ((legitimate j x).2,(legitimate j x).1.chunk) := by
              unfold e want
              cases pass
              · exact Or.inl rfl
              · exact Or.inr rfl
            cases hit with
            | inl he =>
              refine Or.inr ⟨by rw [he]; rfl,?_⟩
              intro bad
              have present : ballot (.step j a next) ((u,e)::log) 0 =
                  some (Returns.token x) := bad
              unfold strike at early
              rw [present,he] at early
              simp at early
            | inr he => exact Or.inl (by rw [he]; rfl)
          have post := align_next _ _ a u x (reply e) _ ready agree
          have t := ih (publicTag a.own u) e _ _ _ _ xs after shape post late tail
          rw [run,gateEq,ite_eq_left go]
          dsimp only
          rw [win,compile,transcript,ite_eq_left go,enable,eq]
          dsimp only
          exact congrArg (fun z => ((u,e)::z.1,z.2)) t
        next => contradiction

def real (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (s : State w) (xs : Tape (Raw d w) r) : PairView d w :=
  let z := run H cfg P [] start s.masks s xs
  (z.1,localPay xs z.1 (ballot P z.1),z.2)

def build (P : Net d w m label start r) (book : Book d w) (p : Pool w) : PairView d w :=
  (book,remotePay book (ballot P book),p)

def reference (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (s : State w) (xs : Tape (Raw d w) r) : PairView d w :=
  let z := transcript H (wire cfg) (compile P []) s xs
  build P z.1 z.2

theorem coupled (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (hl : label.length = 8) (s : State w) (xs : Tape (Raw d w) r)
    (front : Frontier (names s.masks))
    (good : fault H (wire cfg) (compile P []) s xs (ballot P) = false) :
    real H cfg P s xs = reference H cfg P s xs := by
  obtain ⟨ok,luck⟩ := Bool.or_eq_false_iff.mp good
  have re := run_eq H cfg hl P [] [] s.masks s xs (fun j h => ⟨h,rfl⟩)
    front (fun _ _ _ _ => rfl) luck ok
  unfold real reference build
  rw [re]
  dsimp only
  rw [match_pay H (wire cfg) _ s xs (ballot P) luck]

theorem same_key (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (hl : label.length = 8) (s : State w) (xs : Tape (Raw d w) r)
    (front : Frontier (names s.masks))
    (good : fault H (wire cfg) (compile P []) s xs (ballot P) = false)
    (j : Nat) (z : Chunk d w)
    (got : (real H cfg P s xs).2.1[j]? = some (some z)) :
    ∃ u ack, (real H cfg P s xs).1[j]? = some (u,some (ack,z)) := by
  rw [coupled _ _ P hl _ _ front good] at got ⊢
  exact no_unbacked _ _ _ _ got

def honestSlots (P : Net d w m label start r) (book : Book d w) :=
  (logOf P book).all fun z => z.sent || z.ack.isNone

theorem no_solo (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (prev : List (Slot w)) (s : State w) (xs : Tape (Raw d w) r) :
    honestSlots P (transcript H (wire cfg) (compile P prev) s xs).1 = true := by
  induction P generalizing prev s with
  | done => cases xs; rfl
  | step i a next ih =>
    cases xs with
    | cons x xs =>
      rw [compile,transcript]
      split
      · dsimp only
        unfold honestSlots
        rw [logOf,List.all_cons,Bool.and_eq_true]
        refine ⟨?_,ih _ _ _ _ _⟩
        let u := tag H ((maskOf s.masks (gate i a.own prev)).getD 0) x
        cases e : a.own with
        | true => simp [stamp,e]
        | false =>
          have no := (solo_fixed a u u x x e).2
          unfold u at no
          rw [e] at no
          simp only [stamp,e,no,ideal,Bool.false_eq_true,ite_false,record,reply]
          rfl
      · rfl

def broken (P : Net d w m label start r) (v : PairView d w) :=
  !(honestSlots P v.1 && decide (v.2.1 = remotePay v.1 (ballot P v.1)))

theorem sound (H : Hash d w) (cfg : Config) (P : Net d w m label start r)
    (hl : label.length = 8) (s : State w) (xs : Tape (Raw d w) r)
    (front : Frontier (names s.masks))
    (good : fault H (wire cfg) (compile P []) s xs (ballot P) = false) :
    broken P (real H cfg P s xs) = false := by
  rw [coupled _ _ _ hl _ _ front good]
  simp [broken,reference,build,no_solo]

def errors (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Net d w m label start r) (c : Nat) (ns : List Nat) :=
  joint ks ns fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (broken P (real (h k) cfg P ⟨p,c⟩ xs))

theorem auth_reduction (ks : List K) (h : K → Hash d w) (P : Net d w m label [] r)
    (cfg : Config) (hl : label.length = 8) (c : Nat) :
    errors ks h cfg P c Octet.up ≤ tally ks h (wire cfg) (compile P []) c Octet.up (ballot P) := by
  apply mass_mono
  intro k
  apply Ticket.mass_mono_mem
  intro p hp
  have fr : Frontier (names p) := by
    rw [show names p = Octet.up from stock_names _ _ hp]; exact Returns.roots
  apply mass_mono
  intro xs
  cases e : fault (h k) (wire cfg) (compile P []) ⟨p,c⟩ xs (ballot P) with
  | false => rw [sound _ _ _ hl _ _ fr e]; exact Nat.le_refl _
  | true => simp [flag]; split <;> omega

theorem wide_auth (P : Net 1024 16 m label [] r) (conf : Config)
    (hl : label.length = 8) (c : Nat) :
    N 16 * R 1024 16 * errors (byteKeys 1104) wideHash conf P c Octet.up ≤
      overhead 1024 16 r (byteKeys 1104).length (quota conf c r) :=
  by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (auth_reduction _ _ P conf hl c))
    exact joint_limit (wire conf) wide_xu (compile P []) c Octet.up (ballot P)

end Retry.Renewal.Live
