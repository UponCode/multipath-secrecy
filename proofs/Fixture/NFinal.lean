import Fixture.NSim
import Fixture.FixAll
import Fixture.Numbers
set_option autoImplicit false

/-! The results for the fixed client on a pair provisioned with session cap `n`. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.Execution Host.HashBridge Counting
open WC (mass Tape)
open Host.Fix (InvN QuietN fixture_simN pool_eight coins_six Adm)

theorem emit_okN (n : Nat) (k : Full) (good : Good k) (roots : Roots k) (x : Log) (c : Coins 6 0) :
    emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x k c ≠ none ∧
      ∀ y, emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x k c ≠
        some (y,.inl true) := by
  obtain ⟨dk,key,pool⟩ := k
  have hd : dk.length = 1040 := good.1
  have hk : key.length = 1104 := good.2
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,rfl⟩ := pool_eight pool roots
  obtain ⟨v0,v1,v2,v3,v4,v5,zs,rfl⟩ := coins_six c
  rcases emit_epochN n dk key hd hk m0 m1 m2 m3 m4 m5 m6 m7 x v0 v1 v2 v3 v4 v5 zs with h | h
  · rw [emit_someN n dk key hk m0 m1 m2 m3 m4 m5 m6 m7 x v0 v1 v2 v3 v4 v5 zs] at h
    exact absurd h (by simp)
  · rw [h]
    refine ⟨by simp,fun y => ?_⟩
    by_cases r : Fixture.number (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) < n - 1
    · rw [ite_eq_left r]; simp
    · rw [ite_eq_right r]; simp

/-- From the invariant, `check` passes on every tape of the support. -/
theorem check_trueN (n : Nat) (adm : Adm n) : ∀ {m : Nat} (cs : Tape (Coins 6 0) m) (k : Full)
    (q : Cursor), InvN n k q → cs ∈ tapes 6 0 m → check (Fixture.systemN n) q k cs = true
  | _,.nil,_,_,_,_ => rfl
  | _,.cons c cs,k,q,hq,hc => by
    obtain ⟨hcm,hcs⟩ := tape_parts hc
    obtain ⟨_,_,good,roots,_⟩ := id hq
    have ok := emit_okN n k good roots (observation (Fixture.systemN n) q) c
    have step := (fixture_simN n adm).step k q hq c hcm
    unfold check
    generalize hem : emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
      (observation (Fixture.systemN n) q) k c = r at step ok ⊢
    match r, step, ok with
    | none, _, ok => exact absurd rfl ok.1
    | some (y,.inl true), _, ok => exact absurd rfl (ok.2 y)
    | some (y,.inl false), step, _ =>
      obtain ⟨quiet,obs⟩ := step
      have tail := tail_silent (Fixture.systemN n) (fixture_simN n adm) _ quiet cs hcs
      simp only [tail,obs,decide_true,Bool.and_self]
    | some (_,.inr (k',y)), step, _ =>
      obtain ⟨inv,obs⟩ := step
      simp only [obs,decide_true,Bool.true_and]
      exact check_trueN n adm cs k' _ inv hcs

/-- On a pair provisioned with an admissible session cap `n`, `check` returns `true` for the
fixed client of `n` epochs on every key of the support and every tape of `n` bundles. -/
theorem fixtureN_all (n : Nat) (adm : Adm n) :
    ∀ k ∈ fullKeys, ∀ cs ∈ tapes 6 0 n,
      check (Fixture.systemN n) (initial (Fixture.systemN n) k) k cs = true :=
  fun k hk cs hcs => check_trueN n adm cs k _ (Host.Fix.inv_initN n adm k hk) hcs

/-- The host experiment of the fixed client of `n` epochs finishes with a trace `xs`, the real
side of `byteMachine` returns what any test returns on the visible part of `xs`, and the issued
identifiers are distinct. -/
theorem fixtureN_link (n : Nat) (adm : Adm n) (k : Full) (hk : k ∈ fullKeys)
    (cs : Tape (Coins 6 0) n) (hcs : cs ∈ tapes 6 0 n) :
    ∃ t xs, experiment (withSeed (Fixture.systemN n).b (Host.Transfer.pack k))
        (driver (Fixture.systemN n).d) (supply (Fixture.systemN n).order cs) = some (t,xs) ∧
      (∀ test : Log → Bool,
          (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f test).run
        false k [] cs = test (visibleLog (Fixture.systemN n).d.right xs)) ∧
      ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup :=
  to_experiment (Fixture.systemN n) k cs (fixtureN_all n adm k hk cs hcs)

local notation "D" => (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)))

/-- The number of key and tape pairs of `n` epochs is positive. -/
theorem fixtureN_support_pos (n : Nat) : 0 < fullKeys.length * (tapes 6 0 n).length := by
  have aux (k : Nat) : 0 < 2^k := Nat.pow_pos (by decide)
  have t (w k : Nat) : 0 < (WC.tapes (WC.words w) k).length := by
    rw [WC.tapes_length,WC.words_length]
    exact Nat.pow_pos (aux w)
  have a : 0 < (randoms 6 0).length := by
    rw [randoms,pairs_length,pairs_length]
    exact Nat.mul_pos (t _ _) (Nat.mul_pos (t _ _) (t _ _))
  rw [tapes,WC.tapes_length]
  exact Nat.mul_pos full_pos (Nat.pow_pos a)

/-- The two-sided bound for the fixed client of `n` epochs, through `online_privacy`. -/
theorem fixtureN_bound (n : Nat) (adm : Adm n) (test : Log → Bool) :
    D * hostScore (Fixture.systemN n) n test ≤
      D * (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
        test).score n true [] +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) ∧
    D * (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
        test).score n true [] ≤
      D * hostScore (Fixture.systemN n) n test +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) :=
  online_privacy (Fixture.systemN n) (fixture_simN n adm) rfl Fixture.increasing n test

/-- The additive coefficient of one epoch at word count `w`. -/
def epochSlack (w : Nat) :=
  (2^128 * Retry.Renewal.R 1024 16 * w) * charge Fixture.system.cfg 6 0 +
  scale * (Retry.Renewal.R 1024 16 * w + 8*(2^128*Retry.Renewal.R 1024 16))

theorem slack_four (w : Nat) : fixtureSlack w = 4 * epochSlack w := rfl

/-- Per epoch, twice the coefficient times `2^123` is below the factor of the scores: for `n ≥ 1`
epochs `2ε_n < n · 2^-123`, with `ε_n = n · epochSlack w / fixtureScale w`. -/
theorem epoch_slack_small :
    2 * epochSlack (WC.words 512).length * 2^123 < fixtureScale (WC.words 512).length := by
  have h := fixture_slack_small
  rw [slack_four] at h
  generalize epochSlack (WC.words 512).length = a at h ⊢
  have p : (2:Nat)^123 = 4 * 2^121 := by
    rw [show (123:Nat) = 2 + 121 from rfl,Nat.pow_add]
  have e : 2 * (4 * a) * 2^121 = 2 * a * 2^123 := by
    rw [p]; ac_rfl
  rw [e] at h
  exact h

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
