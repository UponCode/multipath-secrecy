import BCRun.Final.Exact
import Python.SourceRun

set_option autoImplicit false

/-!
**The fixed client on the captured bytecode, and its score.**

Everything here follows from `online_exact` (Exact.lean) and from the theorems about the translation.

`client_quiet`, `client_exact`: the fixed client satisfies the conditions of `online_exact`, for every admissible number of epochs
(`Adm n`), every seed of 2272 bytes and every tape. `network_eq`: the network log of the bytecode is that of the translated controller.
`score_eq`: the two scores are equal. `pointwise`, `bound`: the theorems of `SourceRun` with the bytecode in place of the program.

What the theorems do not say. The client sees nothing fail: these are runs in undisturbed surroundings (`Undisturbed`). Histories with
failures are in Final/Histories.lean. A seed of another length than 2272 is not counted by either score. The random words are the
sample points of a finite count, not the output of a generator of an operating system.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime (scale charge randoms)
open Retry.Renewal.Onward.Lifetime.Transition (Full fullKeys)
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Bytes Shown Command Env Process Undisturbed batchesOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot experiment SafeSize)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.HashBridge (byteMachine)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch (Coins tapes Log driver visibleLog withSeed Fixture.systemN)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix (Adm)
open WC (Tape)
namespace Final

/-- Every command of a run is one that the peer has given after some results, with the words of the step in place of its samples. -/
theorem script_mem {C : Host.Crypto} {p : Peer} {ws : List (List Bytes)} {m : Process} {seen : List (Option Shown)} {x : Command × Env}
    (h : x ∈ p.script C ws m seen) : ∃ xs c e w, p.act xs = some (c, e) ∧ x = (c, {e with coins := w}) := by
  induction ws generalizing m seen with
  | nil => cases h
  | cons w ws ih =>
    unfold Host.Peer.script at h
    cases ha : p.act seen with
    | none => rw [ha] at h; cases h
    | some y =>
      obtain ⟨c, e⟩ := y
      rw [ha] at h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨seen, c, e, w, ha, h⟩
      · exact ih h

/-- The fixed client never issues `settle`. -/
theorem client_settles {n : Nat} {xs : List (Option Shown)} {c : Command} (h : Host.Dispatch.Fixture.commandN n xs = some c) :
    ∀ r y z, c ≠ .settle r y z := by
  rintro r y z rfl
  unfold Host.Dispatch.Fixture.commandN at h
  dsimp only at h
  repeat' split at h
  all_goals cases h

/-- **The fixed client is undisturbed and never issues `settle`**, from every process and for all random words. -/
theorem client_quiet (n : Nat) (ws : List (List Bytes)) (m : Process) (seen : List (Option Shown)) :
    ∀ x ∈ (driver (Host.Dispatch.Fixture.fixedN n)).script _root_.profile6 ws m seen,
      Undisturbed x.2 ∧ ∀ r y z, x.1 ≠ .settle r y z := by
  intro x h
  obtain ⟨xs, c, e, w, ha, rfl⟩ := script_mem h
  simp only [Host.Dispatch.driver, Host.Dispatch.Fixture.fixedN, Option.map_eq_some_iff, Prod.mk.injEq] at ha
  obtain ⟨c', hc, rfl, rfl⟩ := ha
  exact ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩, client_settles hc⟩

/-- **The fixed client on the bytecode**: for every admissible number of epochs, every seed of 2272 bytes and every tape it sees what it
sees on the translation. -/
theorem client_exact (d n : Nat) (adm : Adm n) (seed : Bytes) (len : seed.length = 2272) (cs : Tape (Coins 6 0) n) :
    let a := Fixture.systemN n
    let b := withSeed a.b seed
    let ws := Host.Dispatch.supply a.order cs
    (online (d + deep) rootV registryV (driver a.d) b ws).2 = (Host.Execution.actual b (driver a.d) ws).2 ∧
      Same (online (d + deep) rootV registryV (driver a.d) b ws).1 (Host.Execution.actual b (driver a.d) ws).1 := by
  obtain ⟨h, _, k⟩ := online_exact d (driver (Host.Dispatch.Fixture.fixedN n)) (withSeed (Host.Dispatch.Fixture.bootN n) seed)
    (Host.Dispatch.supply Host.Dispatch.Fixture.slots cs) (client_boot n adm seed)
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩ (fun x hx => (client_quiet n _ _ _ x hx).1)
    (along_other _ (fun x hx => (client_quiet n _ _ _ x hx).2) (client_fits n adm seed len cs))
  exact ⟨h, k⟩

/-- The network log of the bytecode is the log of the translated controller. -/
theorem network_wire (d n : Nat) (adm : Adm n) (seed : Bytes) (len : seed.length = 2272) (cs : Tape (Coins 6 0) n) :
    let a := Fixture.systemN n
    network (d + deep) rootV registryV (withSeed a.b seed) a.d (Host.Dispatch.supply a.order cs) =
      Host.Dispatch.wire (withSeed a.b seed) a.d (Host.Dispatch.supply a.order cs) := by
  dsimp only
  rw [Host.Dispatch.wire_eq]
  exact congrArg _ (client_exact d n adm seed len cs).1

/-- **The network log of the bytecode is that of the translated program** (`SourceRun`), for every depth of calls on both sides, every
root and every registry other than `None` of the translated program, and whatever it does outside its subset (`Stop`). -/
theorem network_eq [Host.Py.Stop] (d depth : Nat) (v root registry : Host.Py.Val) (hr : registry ≠ .none) (n : Nat)
    (adm : Adm n) (seed : Bytes) (len : seed.length = 2272) (cs : Tape (Coins 6 0) n) :
    let a := Fixture.systemN n
    network (d + deep) rootV registryV (withSeed a.b seed) a.d (Host.Dispatch.supply a.order cs) =
      Host.Py.SourceRun.network v root registry depth (withSeed a.b seed) a.d (Host.Dispatch.supply a.order cs) := by
  dsimp only
  rw [network_wire d n adm seed len cs, ← Host.Py.Joined.network_eq depth v root registry hr _ (Host.Py.Joined.positive n seed)]
  unfold Host.Py.SourceRun.network Host.Py.Joined.network
  rw [Host.Py.SourceRun.online_eq]
  cases Host.Py.Joined.online depth v root registry _ _ _ <;> rfl

/-- The score of the bytecode is the score of the translated controller. Both count over the seeds of 2272 bytes. -/
theorem score_host (d n : Nat) (adm : Adm n) (test : Log → Bool) :
    score (d + deep) rootV registryV n test = Host.Dispatch.hostScore (Fixture.systemN n) n test := by
  unfold score Host.Dispatch.hostScore
  refine Retry.Renewal.Onward.mass_congr_mem _ fun seed hs => Counting.mass_congr _ fun cs => ?_
  rw [network_wire d n adm seed ((Host.Transfer.support 2272 seed).mp hs) cs]

/-- **The score of the bytecode is the score of the translated program**, `SourceRun.score`, for every depth of calls on both sides, every root
and every registry other than `None` of the translated program, every admissible number of epochs and every test of the network log.

`SourceRun.score_eq`, which compares two readings of the source, has no condition `Adm n`. Here it is needed, because CPython has a limit that the
undisturbed translation does not have: `provision_pair` accepts 4 and `2^63 - 1` sessions and refuses `2^63` with ValueError "invalid
allocation", and the translation accepts all three. `Adm n` (`1 ≤ n`, `21*n + 2 < 2^63`) keeps every number of the client below this limit. -/
theorem score_eq [Host.Py.Stop] :
    ∀ (d depth : Nat) (v root registry : Host.Py.Val) (_ : registry ≠ .none) (n : Nat) (_ : Adm n) (test : Log → Bool),
      score (d + deep) rootV registryV n test = Host.Py.SourceRun.score v root registry depth n test := by
  intro d depth v root registry hr n adm test
  rw [score_host d n adm test, Host.Py.SourceRun.score_eq, Host.Py.Joined.score_eq depth v root registry hr]

/-- **The fixed client of `n` epochs, run by run.** For every key of the game and every tape: the run of the bytecode has a meaning, it has
shown what the experiment of the translation shows, its last process represents the last state of the experiment; in every store of Bob in
that state, also in one that waits under its staging name, the round key has 1104 bytes and every mask has 16 (`SafeSize`); for every test of the network log, the real side of the game (`byteMachine`) on this key and this tape is the test of the log
that the bytecode has produced; and no key identifier is issued twice. -/
theorem pointwise :
    ∀ (d n : Nat) (_ : Adm n) (k : Full) (_ : k ∈ fullKeys) (cs : Tape (Coins 6 0) n) (_ : cs ∈ tapes 6 0 n),
      let a := Fixture.systemN n
      let b := withSeed a.b (Host.Transfer.pack k)
      let ws := Host.Dispatch.supply a.order cs
      ∃ z t xs, online (d + deep) rootV registryV (driver a.d) b ws = (z, xs) ∧ z.wrong = none ∧
        experiment b (driver a.d) ws = some (t, xs) ∧ Represents z t ∧ SafeSize t ∧
        (∀ test : Log → Bool, (byteMachine a.cfg a.p a.f test).run false k [] cs = test (visibleLog a.d.right xs)) ∧
        ((batchesOf (xs.filterMap id)).flatMap (·.identifiers)).Nodup := by
  intro d n adm k hk cs hcs
  dsimp only
  obtain ⟨e1, e2⟩ := client_exact d n adm (Host.Transfer.pack k) (key_length hk) cs
  obtain ⟨t, h1, h2, h3, h4⟩ := Host.Execution.full_trace (withSeed (Fixture.systemN n).b (Host.Transfer.pack k)) (driver (Fixture.systemN n).d)
    (Host.Dispatch.supply (Fixture.systemN n).order cs)
  obtain ⟨t', ys, j1, j2, _⟩ := Host.Dispatch.fixtureN_link n adm k hk cs hcs
  rw [h1] at j1
  cases j1
  rw [← e1] at h1 h4 j2
  exact ⟨_, t, _, rfl, e2.wrong, h1, ⟨_, e2, h2⟩, h3, j2, h4⟩

/-- **The bound for the captured bytecode**, with the numbers of `SourceRun.bound`. For every admissible number of epochs and every test of
the network log: the score of the bytecode, over every seed of 2272 bytes and every tape, and the score of the ideal side of the game satisfy the two
inequalities. -/
theorem bound :
    ∀ (d n : Nat) (_ : Adm n) (test : Log → Bool),
      (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * score (d + deep) rootV registryV n test ≤
        (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
          test).score n true [] +
        (n * ((2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512)) *
          charge (Fixture.systemN n).cfg 6 0 +
          scale * (Retry.Renewal.R 1024 16 * List.length (WC.words 512) +
            8*(2^128*Retry.Renewal.R 1024 16))) *
        (fullKeys.length * (WC.tapes (randoms 6 0) n).length)) ∧
      (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * (byteMachine (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f
          test).score n true [] ≤
        (scale * (2^128 * Retry.Renewal.R 1024 16 * List.length (WC.words 512))) * score (d + deep) rootV registryV n test +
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
  intro d n adm test
  rw [score_host d n adm test]
  exact Host.Dispatch.fixtureN_bound n adm test

end Final
end BCRun
