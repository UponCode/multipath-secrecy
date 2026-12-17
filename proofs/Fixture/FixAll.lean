import Fixture.HostAll
import Fixture.GameOk
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Host.HashBridge Counting
open WC (mass Tape)
open Host.Fix (Inv Quiet fixture_sim host_all pool_eight coins_six)

/-! The premise `ok` of `four_epochs`: `check` returns `true` for every key in the support and every
tape of
four epochs. The game never takes the alarm branch of `check` on the fixed client: its round
is never refused (`emit_some`) and its decision is either a rotation or a plain stop. -/

theorem tape_parts {n : Nat} {c : Coins 6 0} {cs : Tape (Coins 6 0) n}
    (h : Tape.cons c cs ∈ tapes 6 0 (n+1)) : c ∈ randoms 6 0 ∧ cs ∈ tapes 6 0 n := by
  rw [tapes,WC.tapes,List.mem_flatMap] at h
  obtain ⟨v,hv,t⟩ := h
  obtain ⟨u,hu,e⟩ := List.mem_map.mp t
  cases e
  exact ⟨hv,hu⟩

/-- On a key of the support the game's answer to one epoch of the fixed client exists and is
not an alarm. -/
theorem emit_ok (k : Full) (good : Good k) (roots : Roots k) (x : Log) (c : Coins 6 0) :
    emit Fixture.system.cfg Fixture.system.p Fixture.system.f x k c ≠ none ∧
      ∀ y, emit Fixture.system.cfg Fixture.system.p Fixture.system.f x k c ≠ some (y,.inl true) := by
  obtain ⟨dk,key,pool⟩ := k
  have hd : dk.length = 1040 := good.1
  have hk : key.length = 1104 := good.2
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,rfl⟩ := pool_eight pool roots
  obtain ⟨v0,v1,v2,v3,v4,v5,zs,rfl⟩ := coins_six c
  rcases emit_epoch dk key hd hk m0 m1 m2 m3 m4 m5 m6 m7 x v0 v1 v2 v3 v4 v5 zs with h | h
  · rw [emit_some dk key hk m0 m1 m2 m3 m4 m5 m6 m7 x v0 v1 v2 v3 v4 v5 zs] at h
    exact absurd h (by simp)
  · rw [h]
    refine ⟨by simp,fun y => ?_⟩
    by_cases r : Fixture.number (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) < 3
    · rw [ite_eq_left r]; simp
    · rw [ite_eq_right r]; simp

/-- From the invariant, `check` passes on every tape of the support. -/
theorem check_true : ∀ {n : Nat} (cs : Tape (Coins 6 0) n) (k : Full) (q : Cursor),
    Inv k q → cs ∈ tapes 6 0 n → check Fixture.system q k cs = true
  | _,.nil,_,_,_,_ => rfl
  | _,.cons c cs,k,q,hq,hc => by
    obtain ⟨hcm,hcs⟩ := tape_parts hc
    obtain ⟨_,_,good,roots,_⟩ := id hq
    have ok := emit_ok k good roots (observation Fixture.system q) c
    have step := (fixture_sim host_all).step k q hq c hcm
    unfold check
    generalize hem : emit Fixture.system.cfg Fixture.system.p Fixture.system.f
      (observation Fixture.system q) k c = r at step ok ⊢
    match r, step, ok with
    | none, _, ok => exact absurd rfl ok.1
    | some (y,.inl true), _, ok => exact absurd rfl (ok.2 y)
    | some (y,.inl false), step, _ =>
      obtain ⟨quiet,obs⟩ := step
      have tail := tail_silent Fixture.system (fixture_sim host_all) _ quiet cs hcs
      simp only [tail,obs,decide_true,Bool.and_self]
    | some (_,.inr (k',y)), step, _ =>
      obtain ⟨inv,obs⟩ := step
      simp only [obs,decide_true,Bool.true_and]
      exact check_true cs k' _ inv hcs

/-- `check` returns `true` for every key of the support and every tape of four bundles: the
premise `ok` of `four_epochs`, in the same form. -/
theorem fixture_all :
    ∀ k ∈ fullKeys, ∀ cs ∈ tapes 6 0 4,
      check Fixture.system (initial Fixture.system k) k cs = true :=
  fun k hk cs hcs => check_true cs k _ (Host.Fix.inv_init k hk) hcs

/-- The scale of `Online.lean`. -/
local notation "D" => (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)))

/-- The bound of `four_epochs` for the fixed client, with its premise discharged by
`fixture_all`. -/
theorem fixture_bound
    (test : Log → Bool) :
    D * hostScore Fixture.system 4 test ≤ D * (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).score 4 true [] +
      (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) ∧
    D * (byteMachine Fixture.system.cfg Fixture.system.p Fixture.system.f test).score 4 true [] ≤ D * hostScore Fixture.system 4 test +
      (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) + (4 *
    ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) * charge Fixture.system.cfg 6 0 +
      scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
        8*(2^128*Retry.Renewal.R 1024 16))) *
    (fullKeys.length * (WC.tapes (randoms 6 0) 4).length)) :=
  four_epochs fixture_all test

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
