import TransitDemo

set_option autoImplicit false

namespace Retry.Renewal.Returns.Delay
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}


/-- One row is either spendable or pending comparison. The candidate,
if any, is committed at the response, before any later observations.
The grant decision is made only when the row is opened. -/
inductive Row (w : Nat) where
  | live (j : Nat) (v : Pad w)
  | hold (i : Nat) (a b expected : Pad w) (candidate : Option (Pad w))

abbrev Bank (w : Nat) := List (Row w)

def wrap (p : Pool w) : Bank w := p.map (fun z => .live z.1 z.2)

def readyNow : Row w → Pool w
  | .live j v => [(j,v)]
  | .hold .. => []

def due : Row w → Pool w
  | .live j v => [(j,v)]
  | .hold i a b t reply =>
    if reply = some t then [(2*i,a),(2*i+1,b)] else []

def active (a : Bank w) := a.flatMap readyNow
def balance (a : Bank w) := a.flatMap due

theorem balance_wrap (p : Pool w) : balance (wrap p) = p := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    simpa [wrap,balance,due] using congrArg (List.cons z) ih

def releaseRow (ids : List Nat) : Row w → Bank w
  | .live i v => [.live i v]
  | .hold i a b t reply =>
    if i ∈ ids then wrap (due (.hold i a b t reply)) else [.hold i a b t reply]

def release (ids : List Nat) (a : Bank w) := a.flatMap (releaseRow ids)

/-- Opening any subset moves entitlements without creating or losing
any element of the virtual reserve. A repeated release has no effect. -/
theorem balance_release (ids : List Nat) (a : Bank w) :
    balance (release ids a) = balance a := by
  induction a with
  | nil => rfl
  | cons row rest ih =>
    have e : balance (releaseRow ids row) = due row := by
      cases row with
      | live => rfl
      | hold i a b t reply =>
        rw [releaseRow]
        split
        · exact balance_wrap _
        · simp [balance]
    change balance (releaseRow ids row ++ release ids rest) = due row ++ balance rest
    unfold balance at e ih ⊢
    rw [List.flatMap_append,e,ih]

theorem replay (ids : List Nat) (a : Bank w) :
    release ids (release ids a) = release ids a := by
  induction a with
  | nil => rfl
  | cons row rest ih =>
    have e : release ids (releaseRow ids row) = releaseRow ids row := by
      cases row with
      | live => rfl
      | hold i a b t reply =>
        by_cases h : i ∈ ids
        · by_cases eq : reply = some t <;> simp [releaseRow,h,due,eq,wrap,release]
        · simp [releaseRow,h,release]
    change release ids (releaseRow ids row ++ release ids rest) =
      releaseRow ids row ++ release ids rest
    unfold release at e ih ⊢
    rw [List.flatMap_append,e,ih]

theorem sub (a : Bank w) : active a ⊆ balance a := by
  intro z mem
  obtain ⟨row,h,here⟩ := List.mem_flatMap.mp mem
  refine List.mem_flatMap.mpr ⟨row,h,?_⟩
  cases row with
  | live => exact here
  | hold => cases here

theorem accessible (a : Bank w) (fr : Frontier (names (balance a))) :
    Covered (active a) (balance a) := by
  intro j mem
  obtain ⟨⟨k,v⟩,inA,rfl⟩ := List.mem_map.mp mem
  have hb := sub a inA
  refine ⟨List.mem_map_of_mem hb,?_⟩
  have lookup (p : Pool w) (small : p ⊆ balance a) (h : (k,v) ∈ p) :
      maskOf p k = some v := by
    induction p with
    | nil => cases h
    | cons z p ih =>
      obtain ⟨n,y⟩ := z
      by_cases eq : n = k
      · subst n
        have hn := small List.mem_cons_self
        have same := (Ledger.lookup_mem _ fr.1 _ _ hn).symm.trans (Ledger.lookup_mem _ fr.1 _ _ hb)
        simp [maskOf,Option.some.inj same]
      · simp [maskOf,eq]
        exact ih (fun _ he => small (List.mem_cons_of_mem _ he))
          ((List.mem_cons.mp h).resolve_left (by simp [Ne.symm eq]))
  exact (lookup _ (sub a) inA).trans (Ledger.lookup_mem _ fr.1 _ _ hb).symm

def debit (i : Nat) : Bank w → Bank w
  | [] => []
  | .live j v :: tail =>
    if j = i then debit i tail else .live j v :: debit i tail
  | .hold j a b t q :: tail => .hold j a b t q :: debit i tail

theorem spend_append (p q : Pool w) (i : Nat) :
    spend (p ++ q) i = spend p i ++ spend q i := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨j,t⟩ := z
    by_cases e : j = i <;> simp [spend,e,ih]

theorem debit_balance (i : Nat) (a : Bank w)
    (nd : (names (balance a)).Nodup) (live : i ∈ names (active a)) :
    balance (debit i a) = spend (balance a) i := by
  induction a with
  | nil => rfl
  | cons row rest ih =>
    change (names (due row ++ balance rest)).Nodup at nd
    rw [names,List.map_append,List.nodup_append] at nd
    change i ∈ names (readyNow row ++ active rest) at live
    cases row with
    | live j v =>
      by_cases e : j = i
      · have notin : i ∉ names (balance rest) := by
          intro hm
          exact nd.2.2 i (by simp [due,e]) i hm rfl
        have alone (p : Bank w) (free : i ∉ names (balance p)) : debit i p = p := by
          clear ih nd live notin
          induction p with
          | nil => rfl
          | cons r p rec =>
            change i ∉ names (due r ++ balance p) at free
            simp only [names,List.map_append,List.mem_append,not_or] at free
            cases r with
            | live k x =>
              have ne : k ≠ i := by rintro rfl; exact free.1 (by simp [due])
              rw [debit,ite_eq_right ne,rec free.2]
            | hold => rw [debit,rec free.2]
        rw [debit,ite_eq_left e,alone _ notin]
        change _ = spend ((j,v)::balance rest) i
        rw [spend,ite_eq_left e,unchanged _ _ notin]
      · have restlive : i ∈ names (active rest) :=
          (List.mem_cons.mp live).resolve_left (Ne.symm e)
        rw [debit,ite_eq_right e]
        change (j,v)::balance (debit i rest) = spend ((j,v)::balance rest) i
        rw [spend,ite_eq_right e,ih nd.2.1 restlive]
    | hold j a b t q =>
      have restlive : i ∈ names (active rest) := live
      have here : i ∈ names (balance rest) := List.mem_map.mpr (by
        obtain ⟨z,hz,e⟩ := List.mem_map.mp restlive
        exact ⟨z,sub rest hz,e⟩)
      have prev : i ∉ names (due (.hold j a b t q)) := fun hm => nd.2.2 i hm i here rfl
      rw [debit]
      change due (.hold j a b t q) ++ balance (debit i rest) =
        spend (due (.hold j a b t q) ++ balance rest) i
      rw [spend_append,unchanged _ _ prev,ih nd.2.1 restlive]

def save (i : Nat) (a : Bank w) (x : Raw d w) (t : Turn d w m) (ack : Option Bytes) :=
  let z : Mat d w := Pilot.derive x
  Row.hold i z.first z.second z.ack (t.back ack) :: debit i a

theorem save_balance (i : Nat) (a : Bank w) (x : Raw d w) (t : Turn d w m) (ack : Option Bytes)
    (nd : (names (balance a)).Nodup) (live : i ∈ names (active a)) :
    balance (save i a x t ack) = revise (balance a) i x (issued x t ack) := by
  let z : Mat d w := Pilot.derive x
  change due (.hold i z.first z.second z.ack (t.back ack)) ++ balance (debit i a) = _
  rw [debit_balance i a nd live]
  change (if t.back ack = some (token x) then [(2*i,z.first),(2*i+1,z.second)] else []) ++ _ = _
  by_cases e : t.back ack = some (token x) <;> simp [revise,issued,e,z]

theorem never_revive (i : Nat) (a : Bank w) (x : Raw d w) (t : Turn d w m) (ack : Option Bytes)
    (nd : (names (balance a)).Nodup) (live : i ∈ names (active a)) (lo : 8 ≤ i)
    (ids : List Nat) :
    i ∉ names (active (release ids (save i a x t ack))) := by
  intro bad
  obtain ⟨z,hz,e⟩ := List.mem_map.mp bad
  have mem : i ∈ names (balance (release ids (save i a x t ack))) :=
    List.mem_map.mpr ⟨z,sub _ hz,e⟩
  rw [balance_release,save_balance _ _ _ _ _ nd live,revise_names] at mem
  cases h : issued x t ack <;> simp [change,h] at mem
  omega

/-- Keep the history of spent names in the invariant, even after a
long sequence of sends and out-of-order returns. -/
def Retired (ns used : List Nat) : Prop :=
  ns.Nodup ∧ ∃ past : Nat → Prop, (∀ j, past j → past (j/2)) ∧
    (∀ j ∈ ns, past (j/2) ∧ ¬ past j) ∧ ∀ j ∈ used, past j

theorem retired_front {ns used : List Nat} (h : Retired ns used) : Frontier ns := by
  obtain ⟨nd,p,up,on,_⟩ := h
  exact ⟨nd,p,up,on⟩

theorem retired_start (ns : List Nat) (h : Frontier ns) : Retired ns [] := by
  obtain ⟨nd,p,up,on⟩ := h
  exact ⟨nd,p,up,on,by simp⟩

theorem retired_step {used : List Nat} (ns : List Nat) (h : Retired ns used) (i : Nat) (live : i ∈ ns)
    (yes : Bool) : Retired (change ns i yes) (i::used) := by
  have nd' := (frontier_step ns (retired_front h) i live yes).1
  obtain ⟨_,past,up,on,history⟩ := h
  have pos : i ≠ 0 := by
    rintro rfl
    exact (on 0 live).2 (on 0 live).1
  have keep : ∀ j ∈ ns.filter (· != i), past (j/2) ∧ ¬past j ∧ j ≠ i := by
    intro j mem
    simp only [List.mem_filter,bne_iff_ne] at mem
    exact ⟨(on _ mem.1).1,(on _ mem.1).2,mem.2⟩
  refine ⟨nd',fun j => past j ∨ j = i,?_,?_,?_⟩
  · rintro j (p | rfl)
    · exact .inl (up _ p)
    · exact .inl (on _ live).1
  · intro j mem
    have rail : j ∈ ns.filter (· != i) → (past (j/2) ∨ j/2 = i) ∧ ¬(past j ∨ j = i) := by
      intro mem'
      obtain ⟨x,y,z⟩ := keep j mem'
      exact ⟨.inl x,by simp [y,z]⟩
    cases yes with
    | false => exact rail mem
    | true =>
      simp only [change,ite_true,List.mem_cons] at mem
      rcases mem with rfl | rfl | old
      · exact ⟨.inr (by omega),by
          rintro (p|e)
          · exact (on i live).2 (by simpa using up _ p)
          · omega⟩
      · exact ⟨.inr (by omega),by
          rintro (p|e)
          · exact (on i live).2 (by rw [← show (2*i+1)/2 = i by omega]; exact up _ p)
          · omega⟩
      · exact rail old

  · intro j mem
    rcases List.mem_cons.mp mem with eq | old
    · exact .inr eq
    · exact .inl (history j old)

def clean (a : Bank w) (used : List Nat) :=
  (names (balance a)).all (fun i => decide (i ∉ used))

theorem clean_of (a : Bank w) (used : List Nat)
    (h : Retired (names (balance a)) used) : clean a used = true := by
  obtain ⟨_,_,_,on,gone⟩ := h
  simp only [clean,List.all_eq_true,decide_eq_true_eq]
  exact fun i live old => (on i live).2 (gone i old)

variable {label : Bytes} {start : Cache d w} {r : Nat}

abbrev Timing := List (List Nat)

/-- Open any set of pending responses before each send and at the end.
Stop on an unavailable sender request. The monitor charges even a
correct guess not yet released. The used list is ghost history. -/
def delayed (H : Hash d w) (cfg : Config) (probe : Bool) :
    {b : Cache d w} → {n : Nat} → Flow d w label b n → Cache d w →
      Bank w → State w → Tape (Raw d w) n → Timing → List Nat → Bool
  | _, _, .done guess, _, bank, s, .nil, whenAck, used =>
    let a := release (whenAck.headD []) bank
    if clean a used && agrees (active a) s.masks then hit probe s.masks guess else true
  | _, _, .step i g next, buf, bank, s, .cons x xs, whenAck, used =>
    let a := release (whenAck.headD []) bank
    if valid (wire cfg) s.checks (names (active a)) i then
      let u := tag H ((maskOf (active a) i).getD 0) x
      let t := turn (g u).last
      let z := window 2 H cfg label buf s (feed (g u) x)
      match z.outcome with
      | .incomplete => true
      | .complete j dec =>
        let ack := observeStep dec
        let bank' := save i a x t ack
        let pass := intact t.action u
        let want := ideal i s.checks (spend s.masks i) pass x
        if j = i ∧ z.used = (feed (g u) x).length ∧ snapshot (dec,z.state) = snapshot want ∧
            (issued x t ack = true → pass = true) ∧ agrees (balance bank') z.state.masks = true ∧
            clean a used = true ∧ clean bank' (i::used) = true ∧ agrees (active a) s.masks = true then
          delayed H cfg probe (next u ack) z.buffer bank' z.state xs whenAck.tail (i::used)
        else true
    else false

theorem cover_trans {a b c : Pool w} (ab : Covered a b) (bc : Covered b c) : Covered a c := by
  intro j mem
  obtain ⟨m,e⟩ := ab j mem
  exact ⟨(bc j m).1,e.trans (bc j m).2⟩

/-- One good draw for the immediate virtual execution protects all
release schedules simultaneously. No union bound over timing. -/
theorem all_orders (H : Hash d w) (cfg : Config) (probe : Bool)
    (hl : label.length = 8) (P : Flow d w label start r) (bank : Bank w)
    (s : State w) (xs : Tape (Raw d w) r) (whenAck : Timing) (used : List Nat)
    (covered : Covered (balance bank) s.masks)
    (h : Frontier (names s.masks)) (prior : Retired (names (balance bank)) used)
    (ok : fails H (wire cfg) probe (plan P (names (balance bank))) s xs = false) :
    delayed H cfg probe P start bank s xs whenAck used = false := by
  induction P generalizing bank s whenAck used with
  | done guess =>
    cases xs
    let a := release (whenAck.headD []) bank
    have same : balance a = balance bank := balance_release ..
    have retained : Retired (names (balance a)) used := by rw [same]; exact prior
    have physical : Covered (active a) s.masks := cover_trans
      (accessible a (retired_front retained)) (by rw [same]; exact covered)
    rw [delayed]
    rw [clean_of _ _ retained,(agrees_iff _ _).mpr physical]
    exact ok
  | @step b r i g next ih =>
    cases xs with
    | cons x xs =>
      let a := release (whenAck.headD []) bank
      have prev : balance a = balance bank := balance_release ..
      have retained : Retired (names (balance a)) used := by rw [prev]; exact prior
      have front := retired_front retained
      have reachable := accessible a front
      have sub : Covered (balance a) s.masks := by rw [prev]; exact covered
      have physical := cover_trans reachable sub
      rw [← prev] at ok
      cases go : valid (wire cfg) s.checks (names (active a)) i with
      | false =>
        rw [delayed]
        dsimp only
        rw [go]
        rfl
      | true =>
        obtain ⟨alive,enabled,matchPad⟩ := can_send _ _ physical h _ _ _ go
        have live := (reachable i alive).1
        have rang := of_decide_eq_true go
        have hi : i < 2^31 := rang.2.1.resolve_right (by simp [wire])
        let u := tag H ((maskOf (active a) i).getD 0) x
        let t := turn (g u).last
        let pass := intact t.action u
        let want := ideal i s.checks (spend s.masks i) pass x
        let ack := observeStep want.1
        let grant := issued x t ack
        let a' := save i a x t ack
        have same : balance a' = revise (balance a) i x grant :=
          save_balance _ _ _ _ _ front.1 alive
        let out := execute H (wire cfg) s i (t.action.body x)
        simp only [plan,live,ite_true,fails] at ok
        rw [← matchPad] at ok
        change (if valid (wire cfg) s.checks (names s.masks) i then
          if snapshot out = snapshot want ∧ guessed u t x = false then
            fails H (wire cfg) probe (plan (next u (observeStep out.1))
              (change (names (balance a)) i (echo i t (observeStep out.1)))) out.2 xs
          else true else false) = false at ok
        rw [ite_eq_left enabled] at ok
        split at ok
        next good =>
          have eq := (snapshot_exact _ _).mp good.1
          have yes : grant = echo i t ack ∧ (grant = true → pass = true) :=
            echo_correct i s.checks (spend s.masks i) u t x good.2
          have bob : want.2.masks = revise s.masks i x pass := bob_reserve ..
          have sub' : Covered (balance a') want.2.masks := by
            rw [bob,same]
            exact covered_step _ _ sub h _ live _ _ _ yes.2
          have h' : Frontier (names want.2.masks) := by
            rw [bob,revise_names]
            exact frontier_step _ h i (sub i live).1 pass
          have rest : fails H (wire cfg) probe (plan (next u ack) (names (balance a'))) want.2 xs =
              false := by
            rw [eq] at ok
            rw [same,revise_names,yes.1]
            exact ok
          have retired' : Retired (names (balance a')) (i::used) := by
            rw [same,revise_names]
            exact retired_step _ retained i live grant
          have tail := ih u ack a' want.2 xs whenAck.tail (i::used) sub' h' retired' rest
          rw [delayed]
          dsimp only
          rw [ite_eq_left go]
          have e : window 2 H cfg label b s (feed (g u) x) =
              ⟨.complete i want.1,(feed (g u) x).length,remaining (g u),want.2⟩ := by
            rw [batch_exact H cfg s _ x hl rang.1 hi]
            change Receiver.Result.mk (.complete i out.1) _ _ out.2 = _
            rw [eq]
          rw [e]
          dsimp only
          rw [ite_eq_left ⟨rfl,rfl,rfl,yes.2,(agrees_iff _ _).mpr sub',
            clean_of _ _ retained,clean_of _ _ retired',(agrees_iff _ _).mpr physical⟩]
          exact tail
        next => contradiction

/-- Mathematical event only. The existential is inside the count,
not a schedule chosen once outside the probability. -/
noncomputable def any_delay (H : Hash d w) (cfg : Config) (probe : Bool)
    (P : Flow d w label start r) (c : Nat) (p : Pool w) (xs : Tape (Raw d w) r) : Bool := by
  classical
  exact decide (∃ whenAck, delayed H cfg probe P start (wrap p) ⟨p,c⟩ xs whenAck [] = true)

noncomputable def delay_count (ks : List K) (h : K → Hash d w) (cfg : Config) (probe : Bool)
    (P : Flow d w label start r) (c : Nat) (ns : List Nat) :=
  joint ks ns fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (any_delay (h k) cfg probe P c p xs)

theorem delay_reduction (ks : List K) (h : K → Hash d w) (cfg : Config) (probe : Bool)
    (P : Flow d w label start r) (hl : label.length = 8) (c : Nat) (ns : List Nat)
    (front : Frontier ns) :
    delay_count ks h cfg probe P c ns ≤ bad ks h (wire cfg) probe (plan P ns) c ns := by
  apply mass_mono
  intro k
  apply Ticket.mass_mono_mem
  intro p hp
  have en : names p = ns := stock_names ns p hp
  apply mass_mono
  intro xs
  cases e : fails (h k) (wire cfg) probe (plan P ns) ⟨p,c⟩ xs with
  | true => simp [flag]; split <;> omega
  | false =>
    have fa : Frontier (names p) := by rw [en]; exact front
    have vanish : any_delay (h k) cfg probe P c p xs = false := by
      classical
      unfold any_delay
      apply decide_eq_false
      rintro ⟨schedule,bad⟩
      have ok := all_orders (h k) cfg probe hl P (wrap p) ⟨p,c⟩ xs schedule []
        (by rw [balance_wrap]; exact fun j mem => ⟨mem,rfl⟩) fa
        (by rw [balance_wrap]; exact retired_start _ fa)
        (by rw [balance_wrap,en]; exact e)
      exact Bool.noConfusion (ok.symm.trans bad)
    simp [flag,vanish]

theorem pilot3_any_delay (cfg : Config) (P : Flow 1024 8 label [] r)
    (hl : label.length = 8) (c : Nat)
    (blind : Bool) (ok : blind = true → silent (plan P Octet.up)) :
    Ledger.weight * delay_count (byteKeys 1064) pilot3Hash cfg false P c Octet.up ≤
      Ledger.factor blind r := by
  apply Nat.le_trans (Nat.mul_le_mul_left Ledger.weight
    (delay_reduction (byteKeys 1064) pilot3Hash cfg false P hl c Octet.up roots))
  exact Ledger.bound_cost cfg P c blind ok

theorem delay_with_probe (cfg : Config) (P : Flow 1024 8 label [] r)
    (hl : label.length = 8) (c : Nat) :
    Ledger.weight * delay_count (byteKeys 1064) pilot3Hash cfg true P c Octet.up ≤
      ((2*r + 1) * 2^8448 + r * 2^64) * total 1024 8 r (byteKeys 1064).length Octet.up := by
  apply Nat.le_trans (Nat.mul_le_mul_left Ledger.weight
    (delay_reduction (byteKeys 1064) pilot3Hash cfg true P hl c Octet.up roots))
  unfold Ledger.weight
  exact pilot3_renewal true c cfg (plan P Octet.up)

def queue : Bank 1 := [.hold 9 41 42 6 (some 6),.hold 8 31 32 5 (some 5)]

theorem interleaved :
    let a := release [8] queue
    let b := release [8,9,8] (debit 16 a)
    maskOf (active a) 16 = some 31 ∧ maskOf (active a) 18 = none ∧
      maskOf (active b) 16 = none ∧ maskOf (active b) 17 = some 32 ∧
      maskOf (active b) 18 = some 41 ∧ maskOf (active b) 19 = some 42 := by decide

theorem replay_after_wrong :
    active (release [8] (release [8] ([.hold 8 31 32 5 (some 6)] : Bank 1))) = [] := by decide

open Ledger.Demo

/-- Root 9 is sent while the response for root 8 is pending and
the first share for child 16 is still buffered. -/
def crossing (u : Pad 1) :
    Batch 1 1 testLabel [(16,[some (9,1),none,none])] 9 where
  bytes := [wirePart (d := 1) (w := 1) testLabel 9 0 (3,5),
    wirePart (d := 1) (w := 1) testLabel 9 1 (6,8)]
  pending := [(16,[some (9,1),none,none]),(9,[some (3,5),some (6,8),none])]
  last := ending (3,5) (6,8) u (forward 1)
  scan := by
    simp only [prepare,
      readPart (d := 1) (w := 1) testLabel rfl 9 0 (3,5) (by decide) (by decide) (by decide),
      readPart (d := 1) (w := 1) testLabel rfl 9 1 (6,8) (by decide) (by decide) (by decide)]
    rfl
  ready := rfl

def crossed : Flow 1 1 testLabel [] 3 :=
  .step 8 (parent (by rfl) (2,3) (12,4) (9,1) (forward 1)) fun _ _ =>
    .step 9 crossing fun _ _ =>
      .step 16 (childStage (by rfl) (9,1) (17,2)) fun _ _ => .done (some (32,21))

def crossedTest (probe : Bool) (times : Timing) :=
  delayed tinyHash ⟨none,true⟩ probe crossed [] (wrap testStock.masks) testStock
    (.cons (assemble 23 17 18) (.cons (assemble 44 11 12) (.cons (assemble 42 21 22) .nil)))
    times []

/-- The fixed correct terminal guess is a reachability witness. Without
release of 8 the request for 16 cannot run and the guess is never made. -/
theorem crossed_progress :
    let times := [[],[],[8],[9,8,16]]
    crossedTest false times = false ∧ crossedTest true times = true ∧
      crossedTest true [[],[],[9],[8,16]] = false := by decide +kernel

end Retry.Renewal.Returns.Delay
