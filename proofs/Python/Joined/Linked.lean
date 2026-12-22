import Python.Joined.Live
import Fixture.NFinal
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
open Py Py.Program
namespace Py.Joined
variable [Stop]


open Execution Host.Dispatch Host.HashBridge Counting
open WC (mass Tape)
open Retry.RootPair (flag)
open Host.Fix (Adm)

variable (depth : Nat) (v root registry : Val)
/-- The network log of the online run of the joined history under the dispatcher `d`: the
visible log of route `d.right` of the shown values (empty if the run gives nothing). Calls are at
most `depth+7` deep. -/
def network (b : Boot) (d : Dispatcher) (ws : List (List Bytes)) : Log :=
  match online depth v root registry (driver d) b ws with
  | none => []
  | some (_,xs) => visibleLog d.right xs

/-- For a registry other than `None` and `1 ≤ label + sessions`, the network log of the joined
history is that of the translated controller (`Host.Dispatch.wire`). -/
theorem network_eq (hr : registry ≠ .none) (b : Boot) (hp : 1 ≤ b.label + b.sessions)
    (d : Dispatcher) (ws : List (List Bytes)) :
    network depth v root registry b d ws = Host.Dispatch.wire b d ws := by
  rw [network,online_eq _ _ _ _ _ _ hr hp,Host.Dispatch.wire_eq]

/-- The number of runs of the joined history for the fixed client of `n` epochs, over every
2272-byte provisioning seed and every tape of `n` bundles, whose network log passes `test`. -/
noncomputable def score (n : Nat) (test : Log → Bool) :=
  let a := Fixture.systemN n
  mass (Host.Transfer.draws 2272) fun key =>
    mass (tapes 6 0 n) fun cs =>
      flag (test (network depth v root registry (withSeed a.b key) a.d (supply a.order cs)))

omit [Stop] in
/-- The boot record of the fixed client satisfies `1 ≤ label + sessions` for every seed. -/
theorem positive (n : Nat) (key : Bytes) :
    1 ≤ (withSeed (Fixture.systemN n).b key).label +
      (withSeed (Fixture.systemN n).b key).sessions := by
  change 1 ≤ 24 + n
  omega

/-- For a registry other than `None`, the score of the joined history is the host score of the
translated controller. -/
theorem score_eq (hr : registry ≠ .none) (n : Nat) (test : Log → Bool) :
    score depth v root registry n test = hostScore (Fixture.systemN n) n test := by
  unfold score hostScore
  apply mass_congr
  intro k
  apply mass_congr
  intro cs
  rw [network_eq depth v root registry hr _ (positive n k)]

/-- **The fixed client of `n` epochs, pointwise.** Assume a registry other than `None` and an
admissible session cap `n` (`Adm n`). For every key `k` of `fullKeys` and every tape `cs` of `n`
bundles, with the provisioning seed `pack k`: the online run of the joined history gives `(z, xs)`,
the experiment gives `(t, xs)` with the same `xs`, `z` represents `t`, `t` has `SafeSize`, for every
test the real side of `byteMachine` on `k` and `cs` is the test of the visible log of `xs`, and
the identifiers of the issued batches are distinct. -/
theorem pointwise (hr : registry ≠ .none) (n : Nat) (adm : Adm n)
    (k : Full) (hk : k ∈ fullKeys) (cs : Tape (Coins 6 0) n) (hcs : cs ∈ tapes 6 0 n) :
    let a := Fixture.systemN n
    let b := withSeed a.b (Host.Transfer.pack k)
    let ws := supply a.order cs
    ∃ z t xs, online depth v root registry (driver a.d) b ws = some (z,xs) ∧
      experiment b (driver a.d) ws = some (t,xs) ∧ Represents z t ∧ SafeSize t ∧
      (∀ test : Log → Bool, (byteMachine a.cfg a.p a.f test).run false k [] cs =
        test (visibleLog a.d.right xs)) ∧
      ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup := by
  obtain ⟨z,t,xs,h1,h2,h3,h4,h5⟩ := experiment_eq depth v root registry
    (driver (Fixture.systemN n).d) _ hr (positive n (Host.Transfer.pack k))
    (supply (Fixture.systemN n).order cs)
  obtain ⟨t',ys,hy,ht,_⟩ := fixtureN_link n adm k hk cs hcs
  rw [h2] at hy
  cases hy
  exact ⟨_,_,_,h1,h2,h3,h4,ht,h5⟩

/-- **The bound of `fixtureN_bound` for the joined history.** Assume a registry other than `None`
and an admissible session cap `n` (`Adm n`). For every test of the network log, the score of the
joined history (`score`, over every 2272-byte seed and every tape of `n` bundles) and the score of
the ideal side of `byteMachine` over `n` epochs satisfy the two inequalities of `fixtureN_bound`:
`D * score ≤ D * ideal + n * E1 * M` and `D * ideal ≤ D * score + n * E1 * M + n * E1 * M`, with
`score` in place of the host score (`D`, `E1` and `M` as in section 3.29 of `SOUNDNESS.md`).
Calls are at most `depth+7` deep, for any `depth`. -/
theorem bound (hr : registry ≠ .none) (n : Nat) (adm : Adm n) (test : Log → Bool) :
    (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * score depth v root registry n test ≤
      (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
        test).score n true [] +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) ∧
    (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
        test).score n true [] ≤
      (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * score depth v root registry n test +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) +
      (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
        charge (Fixture.systemN n).cfg 6 0 +
        scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
          8*(2^128*Retry.Renewal.R 1024 16))) *
      (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) := by
  rw [score_eq depth v root registry hr]
  exact fixtureN_bound n adm test
end Py.Joined
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
