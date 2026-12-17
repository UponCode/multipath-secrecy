import Fixture.Steps
import Fixture.EvalL
set_option autoImplicit false

/-!
Snapshots of epoch 3 of the fixed client: `E3S{j}` describes the process after the first
`j` of the 23 commands of the epoch.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

abbrev E3S0 (seed _x0 _x1 _x2 _x3 _x4 _x5 : Bytes) := bound 3 seed 2145 2177 2146 2178 1505 [(2,12),
    (2,13),(1,12),(1,13),(0,12),(0,13)]
abbrev E3S1 (seed x0 x1 x2 x3 x4 x5 : Bytes) := opened 3 2241 2242 (E3S0 seed x0 x1 x2 x3 x4 x5)
abbrev E3S2 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 8 x0 64 2273 (E3S1 seed x0 x1 x2 x3 x4 x5)
abbrev E3S3 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 8 x0 65 2305 (E3S2 seed x0 x1 x2 x3 x4 x5)
abbrev E3S4 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 8 x0 66 2337 (E3S3 seed x0 x1 x2 x3 x4 x5)
abbrev E3S5 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 9 x1 67 2369 (E3S4 seed x0 x1 x2 x3 x4 x5)
abbrev E3S6 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 9 x1 68 2401 (E3S5 seed x0 x1 x2 x3 x4 x5)
abbrev E3S7 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 9 x1 69 2433 (E3S6 seed x0 x1 x2 x3 x4 x5)
abbrev E3S8 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 10 x2 70 2465 (E3S7 seed x0 x1 x2 x3 x4 x5)
abbrev E3S9 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 10 x2 71 2497 (E3S8 seed x0 x1 x2 x3 x4 x5)
abbrev E3S10 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 10 x2 72 2529 (E3S9 seed x0 x1 x2 x3 x4 x5)
abbrev E3S11 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 11 x3 73 2561 (E3S10 seed x0 x1 x2 x3 x4 x5)
abbrev E3S12 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 11 x3 74 2593 (E3S11 seed x0 x1 x2 x3 x4 x5)
abbrev E3S13 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 11 x3 75 2625 (E3S12 seed x0 x1 x2 x3 x4 x5)
abbrev E3S14 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 12 x4 76 2657 (E3S13 seed x0 x1 x2 x3 x4 x5)
abbrev E3S15 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 12 x4 77 2689 (E3S14 seed x0 x1 x2 x3 x4 x5)
abbrev E3S16 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 12 x4 78 2721 (E3S15 seed x0 x1 x2 x3 x4 x5)
abbrev E3S17 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 13 x5 79 2753 (E3S16 seed x0 x1 x2 x3 x4 x5)
abbrev E3S18 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 13 x5 80 2785 (E3S17 seed x0 x1 x2 x3 x4 x5)
abbrev E3S19 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 13 x5 81 2817 (E3S18 seed x0 x1 x2 x3 x4 x5)
abbrev E3S20 (seed x0 x1 x2 x3 x4 x5 : Bytes) := released 3 82 2849 (E3S19 seed x0 x1 x2 x3 x4 x5)
abbrev E3S21 (seed x0 x1 x2 x3 x4 x5 : Bytes) := revokedS (E3S20 seed x0 x1 x2 x3 x4 x5)
abbrev E3S22 (seed x0 x1 x2 x3 x4 x5 : Bytes) := closed (E3S21 seed x0 x1 x2 x3 x4 x5)
abbrev E3S23 (seed x0 x1 x2 x3 x4 x5 : Bytes) := closed (E3S22 seed x0 x1 x2 x3 x4 x5)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
