import Fixture.Steps
import Fixture.EvalL
set_option autoImplicit false

/-!
Snapshots of epoch 1 of the fixed client: `E1S{j}` describes the process after the first
`j` of the 23 commands of the epoch.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

abbrev E1S0 (seed _x0 _x1 _x2 _x3 _x4 _x5 : Bytes) := bound 1 seed 673 705 674 706 33 [(0,12),(0,
    13)]
abbrev E1S1 (seed x0 x1 x2 x3 x4 x5 : Bytes) := opened 1 769 770 (E1S0 seed x0 x1 x2 x3 x4 x5)
abbrev E1S2 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 8 x0 22 801 (E1S1 seed x0 x1 x2 x3 x4 x5)
abbrev E1S3 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 8 x0 23 833 (E1S2 seed x0 x1 x2 x3 x4 x5)
abbrev E1S4 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 8 x0 24 865 (E1S3 seed x0 x1 x2 x3 x4 x5)
abbrev E1S5 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 9 x1 25 897 (E1S4 seed x0 x1 x2 x3 x4 x5)
abbrev E1S6 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 9 x1 26 929 (E1S5 seed x0 x1 x2 x3 x4 x5)
abbrev E1S7 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 9 x1 27 961 (E1S6 seed x0 x1 x2 x3 x4 x5)
abbrev E1S8 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 10 x2 28 993 (E1S7 seed x0 x1 x2 x3 x4 x5)
abbrev E1S9 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 10 x2 29 1025 (E1S8 seed x0 x1 x2 x3 x4 x5)
abbrev E1S10 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 10 x2 30 1057 (E1S9 seed x0 x1 x2 x3 x4 x5)
abbrev E1S11 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 11 x3 31 1089 (E1S10 seed x0 x1 x2 x3 x4 x5)
abbrev E1S12 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 11 x3 32 1121 (E1S11 seed x0 x1 x2 x3 x4 x5)
abbrev E1S13 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 11 x3 33 1153 (E1S12 seed x0 x1 x2 x3 x4 x5)
abbrev E1S14 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 12 x4 34 1185 (E1S13 seed x0 x1 x2 x3 x4 x5)
abbrev E1S15 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 12 x4 35 1217 (E1S14 seed x0 x1 x2 x3 x4 x5)
abbrev E1S16 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 12 x4 36 1249 (E1S15 seed x0 x1 x2 x3 x4 x5)
abbrev E1S17 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 13 x5 37 1281 (E1S16 seed x0 x1 x2 x3 x4 x5)
abbrev E1S18 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 13 x5 38 1313 (E1S17 seed x0 x1 x2 x3 x4 x5)
abbrev E1S19 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 13 x5 39 1345 (E1S18 seed x0 x1 x2 x3 x4 x5)
abbrev E1S20 (seed x0 x1 x2 x3 x4 x5 : Bytes) := released 1 40 1377 (E1S19 seed x0 x1 x2 x3 x4 x5)
abbrev E1S21 (seed x0 x1 x2 x3 x4 x5 : Bytes) := offered 1 41 1409 1410 (E1S20 seed x0 x1 x2 x3 x4 x5)
abbrev E1S22 (seed x0 x1 x2 x3 x4 x5 : Bytes) := rotated 1 42 1441 1442 (E1S21 seed x0 x1 x2 x3 x4 x5)
abbrev E1S23 (seed x0 x1 x2 x3 x4 x5 : Bytes) := closed (E1S22 seed x0 x1 x2 x3 x4 x5)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
