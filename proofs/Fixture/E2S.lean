import Fixture.Steps
import Fixture.EvalL
set_option autoImplicit false

/-!
Snapshots of epoch 2 of the fixed client: `E2S{j}` describes the process after the first
`j` of the 23 commands of the epoch.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

abbrev E2S0 (seed _x0 _x1 _x2 _x3 _x4 _x5 : Bytes) := bound 2 seed 1409 1441 1410 1442 769 [(1,12),
    (1,13),(0,12),(0,13)]
abbrev E2S1 (seed x0 x1 x2 x3 x4 x5 : Bytes) := opened 2 1505 1506 (E2S0 seed x0 x1 x2 x3 x4 x5)
abbrev E2S2 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 8 x0 43 1537 (E2S1 seed x0 x1 x2 x3 x4 x5)
abbrev E2S3 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 8 x0 44 1569 (E2S2 seed x0 x1 x2 x3 x4 x5)
abbrev E2S4 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 8 x0 45 1601 (E2S3 seed x0 x1 x2 x3 x4 x5)
abbrev E2S5 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 9 x1 46 1633 (E2S4 seed x0 x1 x2 x3 x4 x5)
abbrev E2S6 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 9 x1 47 1665 (E2S5 seed x0 x1 x2 x3 x4 x5)
abbrev E2S7 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 9 x1 48 1697 (E2S6 seed x0 x1 x2 x3 x4 x5)
abbrev E2S8 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 10 x2 49 1729 (E2S7 seed x0 x1 x2 x3 x4 x5)
abbrev E2S9 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 10 x2 50 1761 (E2S8 seed x0 x1 x2 x3 x4 x5)
abbrev E2S10 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 10 x2 51 1793 (E2S9 seed x0 x1 x2 x3 x4 x5)
abbrev E2S11 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 11 x3 52 1825 (E2S10 seed x0 x1 x2 x3 x4 x5)
abbrev E2S12 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 11 x3 53 1857 (E2S11 seed x0 x1 x2 x3 x4 x5)
abbrev E2S13 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 11 x3 54 1889 (E2S12 seed x0 x1 x2 x3 x4 x5)
abbrev E2S14 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 12 x4 55 1921 (E2S13 seed x0 x1 x2 x3 x4 x5)
abbrev E2S15 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 12 x4 56 1953 (E2S14 seed x0 x1 x2 x3 x4 x5)
abbrev E2S16 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 12 x4 57 1985 (E2S15 seed x0 x1 x2 x3 x4 x5)
abbrev E2S17 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 13 x5 58 2017 (E2S16 seed x0 x1 x2 x3 x4 x5)
abbrev E2S18 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 13 x5 59 2049 (E2S17 seed x0 x1 x2 x3 x4 x5)
abbrev E2S19 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 13 x5 60 2081 (E2S18 seed x0 x1 x2 x3 x4 x5)
abbrev E2S20 (seed x0 x1 x2 x3 x4 x5 : Bytes) := released 2 61 2113 (E2S19 seed x0 x1 x2 x3 x4 x5)
abbrev E2S21 (seed x0 x1 x2 x3 x4 x5 : Bytes) := offered 2 62 2145 2146 (E2S20 seed x0 x1 x2 x3 x4 x5)
abbrev E2S22 (seed x0 x1 x2 x3 x4 x5 : Bytes) := rotated 2 63 2177 2178 (E2S21 seed x0 x1 x2 x3 x4 x5)
abbrev E2S23 (seed x0 x1 x2 x3 x4 x5 : Bytes) := closed (E2S22 seed x0 x1 x2 x3 x4 x5)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
