import Fixture.NHost
import Fixture.NGame
set_option autoImplicit false

/-! The simulation of the fixed client of `n` epochs: invariant, start, silence and step. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch Host.HashBridge
open WC (Tape)

theorem sysN_d (n : Nat) : (Fixture.systemN n).d = Fixture.fixedN n := rfl
theorem sysN_order (n : Nat) : (Fixture.systemN n).order = Fixture.slots := rfl
theorem sysN_b (n : Nat) : (Fixture.systemN n).b = Fixture.bootN n := rfl
theorem sysN_right (n : Nat) : (Fixture.systemN n).d.right = false := rfl

/-- The invariant at a live epoch boundary of the fixed client of `n` epochs. -/
def InvN (n : Nat) (k : Full) (q : Cursor) : Prop :=
  ∃ e, e < n ∧ Good k ∧ Roots k ∧ q.halted = false ∧ q.shown.length = 23*e ∧
    Fixture.number (observation (Fixture.systemN n) q) = e ∧
    Desc e (startN n e (Host.Transfer.pack k)) q.proc ∧ FarN e q.proc

/-- At least `23 n` results are shown; from then on the client issues nothing (`stoppedN`). -/
def QuietN (n : Nat) (q : Cursor) : Prop := 23 * n ≤ q.shown.length

theorem stoppedN (n : Nat) (xs : List (Option Shown)) (h : 23 * n ≤ xs.length) :
    (driver (Fixture.fixedN n)).act xs = none := by
  have e : n ≤ xs.length / 23 := by omega
  simp [driver,Fixture.fixedN,Fixture.commandN,e]

theorem no_restartN (n : Nat) (q : Cursor) (h : 23 * n ≤ q.shown.length) (ws : List (List Bytes)) :
    (Dispatch.advance (Fixture.fixedN n) q ws).shown = q.shown := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    rw [Dispatch.advance]
    split
    · rfl
    · rw [stoppedN n q.shown h]

theorem inv_initN (n : Nat) (adm : Adm n) (k : Full) (hk : k ∈ fullKeys) :
    InvN n k (initial (Fixture.systemN n) k) := by
  have good := support_full k hk
  have roots := root_support k hk
  have h2 : n < 2^63 := by unfold Adm at adm; omega
  have hp : (initial (Fixture.systemN n) k).proc =
      Execution.Boot.process (withSeed (Fixture.bootN n) (Host.Transfer.pack k)) := by
    unfold initial; rw [sysN_b]
  have hs : (initial (Fixture.systemN n) k).shown = [] := rfl
  have hn : Fixture.number (observation (Fixture.systemN n) (initial (Fixture.systemN n) k)) = 0 := by
    unfold observation; rw [hs]; rfl
  refine ⟨0,adm.1,good,roots,rfl,by rw [hs]; rfl,hn,?_,?_⟩
  · rw [hp]
    exact (boot_okN n _ (pack_length k good roots) adm.1 h2 2 (Nat.le_refl _)).1
  · intro i hi
    rw [hp]
    exact (boot_okN n _ (pack_length k good roots) adm.1 h2 i hi).2

/-- After the last epoch, further bundles change neither the state nor the network log. -/
theorem quiet_silentN (n : Nat) (q : Cursor) (hq : QuietN n q) (c : Coins 6 0) :
    QuietN n (epoch (Fixture.systemN n) q c) ∧ observation (Fixture.systemN n) (epoch (Fixture.systemN n) q c) =
      observation (Fixture.systemN n) q := by
  have e := no_restartN n q hq (distribute Fixture.slots (wordsOf c.1) (wordsOf c.2.1))
  unfold QuietN epoch observation
  rw [sysN_d,sysN_order,e]
  exact ⟨hq,rfl⟩

theorem visible_outsN (n e : Nat) (s x0 x1 x2 x3 x4 x5 : Bytes) :
    visibleLog false (hostOutsN n e s x0 x1 x2 x3 x4 x5) =
      visibleLog false (tripOuts s 8 x0 ++ tripOuts s 9 x1 ++ tripOuts s 10 x2 ++
        tripOuts s 11 x3 ++ tripOuts s 12 x4 ++ tripOuts s 13 x5) ++
      (if e + 1 < n then [Notice.ticket (tick s (24+e) (Spec.cut (slice x3 0 1088)).chunk)] else []) := by
  by_cases he : e + 1 < n <;>
  simp only [hostOutsN,he,↓reduceIte,visibleLog,List.filterMap_append,List.filterMap_cons,
      List.filterMap_nil,
    proj_none,proj_batch,proj_epoch,proj_doc,List.append_assoc,List.nil_append,List.append_nil]

theorem outs_lengthN (n e : Nat) (s x0 x1 x2 x3 x4 x5 : Bytes) :
    (hostOutsN n e s x0 x1 x2 x3 x4 x5).length = 23 := by
  by_cases he : e + 1 < n <;> simp [hostOutsN,tripOuts,he]

theorem host_sideN (n : Nat) (adm : Adm n) (e : Nat) (hen : e < n) (k : Full) (good : Good k)
    (roots : Roots k) (p : Process) (pre : List (Option Shown)) (hlen : pre.length = 23*e)
    (d : Desc e (startN n e (Host.Transfer.pack k)) p) (f : FarN e p)
    (v0 v1 v2 v3 v4 v5 : Draw) (zs : Ledger.Coins 1024 16 6) :
    ∃ p', epoch (Fixture.systemN n) ⟨p,pre,false⟩ (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        ⟨p',pre ++ hostOutsN n e (Host.Transfer.pack k) (bytes 2192 v0) (bytes 2192 v1)
          (bytes 2192 v2) (bytes 2192 v3) (bytes 2192 v4) (bytes 2192 v5),false⟩ ∧
      (e + 1 < n → Desc (e+1) (startN n (e+1) (Host.Transfer.pack (heirKey (blk (Host.Dispatch.raw v0))
        (blk (Host.Dispatch.raw v1)) (blk (Host.Dispatch.raw v2))))) p' ∧ FarN (e+1) p') := by
  obtain ⟨p',adv,nxt⟩ := hostRunN n e adm hen (Host.Transfer.pack k) (bytes 2192 v0)
    (bytes 2192 v1) (bytes 2192 v2) (bytes 2192 v3) (bytes 2192 v4) (bytes 2192 v5)
    (pack_length k good roots) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _)
    (bytes_len _ _) (bytes_len _ _) p pre hlen d f
  refine ⟨p',?_,?_⟩
  · unfold epoch
    rw [sysN_d,sysN_order,words_six,words_nil,adv]
  · rw [← next_seed]; exact nxt

theorem host_viewN (n e : Nat) (k : Full) (key : Receiver.Bytes) (m0 m1 m2 m3 m4 m5 : T)
    (p' : Process) (pre : List (Option Shown)) (v0 v1 v2 v3 v4 v5 : Draw) :
    observation (Fixture.systemN n) ⟨p',
        pre ++ hostOutsN n e (Host.Transfer.pack k) (bytes 2192 v0) (bytes 2192 v1)
        (bytes 2192 v2) (bytes 2192 v3) (bytes 2192 v4) (bytes 2192 v5),false⟩ =
      gameLog (visibleLog false pre) key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5 ++
        (if e + 1 < n then [Notice.ticket (tick (Host.Transfer.pack k) (24+e)
          (Spec.cut (slice (bytes 2192 v3) 0 1088)).chunk)] else []) := by
  unfold observation
  simp only [sysN_right,visibleLog,List.filterMap_append]
  rw [← visibleLog,← visibleLog,visible_outsN,gameLog,
    ← visible_trips _ v0 v1 v2 v3 v4 v5 key m0 m1 m2 m3 m4 m5]
  exact (List.append_assoc _ _ _).symm

theorem ticket_bridgeN (n : Nat) (k : Full) (good : Good k) (roots : Roots k) (e : Nat)
    (fit : 24 + e + 1 < 2^64) (v0 v1 v2 v3 : Draw) (Y : Log) (hY : Fixture.number Y = e) :
    Notice.ticket (tick (Host.Transfer.pack k) (24+e) (Spec.cut (slice (bytes 2192 v3) 0 1088)).chunk) =
      document ((Fixture.specimenN n).labels Y) k.1 (blk (Host.Dispatch.raw v0))
        (blk (Host.Dispatch.raw v1)) (blk (Host.Dispatch.raw v2)) (blk (Host.Dispatch.raw v3)) := by
  let dev := freshDevice (Host.Transfer.pack k) (24+e) e 24 24 20 4 .alice none
  have dk : dev.dataKey = octets k.1 := (boot_core k good roots (24+e) e 24 24 20 4 .alice none).2.1
  have fit' : dev.label + 1 < 2^64 := by show 24 + e + 1 < 2^64; exact fit
  have t := (documents_eq dev k.1 good.1 dk fit' (blk (Host.Dispatch.raw v0)) (blk (Host.Dispatch.raw v1))
    (blk (Host.Dispatch.raw v2)) (blk (Host.Dispatch.raw v3))).1
  have lab : labelsFor dev = (Fixture.specimenN n).labels Y := by
    show (⟨BitVec.ofNat 64 (24+e),BitVec.ofNat 64 (24+e+1)⟩ : Labels) =
      ⟨BitVec.ofNat 64 (24 + Fixture.number Y),BitVec.ofNat 64 (25 + Fixture.number Y)⟩
    rw [hY]; congr 2; omega
  rw [lab,← host_chunk] at t
  unfold document
  rw [← t]
  rfl

/-- `InvN` and `QuietN` form a simulation of the fixed client of `n` epochs. -/
theorem fixture_simN (n : Nat) (adm : Adm n) : Simulation (Fixture.systemN n) (InvN n) (QuietN n) := by
  refine ⟨inv_initN n adm,fun q hq c _ => quiet_silentN n q hq c,?_⟩
  intro k q hq c _
  generalize hem : emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
    (observation (Fixture.systemN n) q) k c = r
  obtain ⟨e,le,good,roots,hlt,hlen,hnum,d,f⟩ := hq
  obtain ⟨v0,v1,v2,v3,v4,v5,zs,rfl⟩ := coins_six c
  obtain ⟨p,pre,halted⟩ := q
  simp only at hlt hlen d f
  subst hlt
  refine Exists.elim (host_sideN n adm e le k good roots p pre hlen d f v0 v1 v2 v3 v4 v5 zs)
    (fun p' h => ?_)
  rw [h.1]
  have nxt := h.2
  obtain ⟨dk,key,pool⟩ := k
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,hpool⟩ := pool_eight pool roots
  have view := host_viewN n e (dk,key,pool) key m0 m1 m2 m3 m4 m5 p' pre v0 v1 v2 v3 v4 v5
  have hY := game_number (observation (Fixture.systemN n) ⟨p,pre,false⟩) key m0 m1 m2 m3 m4 m5
    v0 v1 v2 v3 v4 v5
  rw [hnum] at hY
  have hx : observation (Fixture.systemN n) ⟨p,pre,false⟩ = visibleLog false pre := rfl
  subst hpool
  rcases emit_epochN n dk key good.1 good.2 m0 m1 m2 m3 m4 m5 m6 m7
      (observation (Fixture.systemN n) ⟨p,pre,false⟩) v0 v1 v2 v3 v4 v5 zs with none | some
  · rw [hem] at none; subst none; trivial
  · rw [hem,hY] at some; subst some
    by_cases he : e + 1 < n
    · have he' : e < n - 1 := by omega
      simp only [he',↓reduceIte]
      obtain ⟨d',f'⟩ := nxt he
      refine ⟨⟨e+1,he,unpack_good _,heir_roots _ _ _,rfl,?_,?_,d',f'⟩,?_⟩
      · simp only [List.length_append,hlen,outs_lengthN]; omega
      · rw [view,← hx]
        simp only [he,↓reduceIte]
        rw [number_append,hY]
        rfl
      · rw [view,hx]
        simp only [he,↓reduceIte]
        have fit : 24 + e + 1 < 2^64 := by unfold Adm at adm; omega
        rw [ticket_bridgeN n (dk,key,_) good roots e fit v0 v1 v2 v3 _ (hx ▸ hY)]
    · have he' : ¬ (e < n - 1) := by omega
      simp only [he',↓reduceIte]
      refine ⟨?_,?_⟩
      · show 23 * n ≤ (pre ++ _).length
        simp only [List.length_append,hlen,outs_lengthN]; omega
      · rw [view,hx]; simp only [he,↓reduceIte,List.append_nil]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
