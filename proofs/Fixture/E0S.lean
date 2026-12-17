import Fixture.Steps
import Fixture.EvalL
set_option autoImplicit false

/-!
Snapshots of epoch 0 of the fixed client: `E0S{j}` describes the process after the first
`j` of the 23 commands of the epoch.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

abbrev E0S0 (seed _x0 _x1 _x2 _x3 _x4 _x5 : Bytes) := boot seed
abbrev E0S1 (seed x0 x1 x2 x3 x4 x5 : Bytes) := opened 0 33 34 (E0S0 seed x0 x1 x2 x3 x4 x5)
abbrev E0S2 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 8 x0 1 65 (E0S1 seed x0 x1 x2 x3 x4 x5)
abbrev E0S3 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 8 x0 2 97 (E0S2 seed x0 x1 x2 x3 x4 x5)
abbrev E0S4 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 8 x0 3 129 (E0S3 seed x0 x1 x2 x3 x4 x5)
abbrev E0S5 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 9 x1 4 161 (E0S4 seed x0 x1 x2 x3 x4 x5)
abbrev E0S6 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 9 x1 5 193 (E0S5 seed x0 x1 x2 x3 x4 x5)
abbrev E0S7 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 9 x1 6 225 (E0S6 seed x0 x1 x2 x3 x4 x5)
abbrev E0S8 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 10 x2 7 257 (E0S7 seed x0 x1 x2 x3 x4 x5)
abbrev E0S9 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 10 x2 8 289 (E0S8 seed x0 x1 x2 x3 x4 x5)
abbrev E0S10 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 10 x2 9 321 (E0S9 seed x0 x1 x2 x3 x4 x5)
abbrev E0S11 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 11 x3 10 353 (E0S10 seed x0 x1 x2 x3 x4 x5)
abbrev E0S12 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 11 x3 11 385 (E0S11 seed x0 x1 x2 x3 x4 x5)
abbrev E0S13 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 11 x3 12 417 (E0S12 seed x0 x1 x2 x3 x4 x5)
abbrev E0S14 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 12 x4 13 449 (E0S13 seed x0 x1 x2 x3 x4 x5)
abbrev E0S15 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 12 x4 14 481 (E0S14 seed x0 x1 x2 x3 x4 x5)
abbrev E0S16 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 12 x4 15 513 (E0S15 seed x0 x1 x2 x3 x4 x5)
abbrev E0S17 (seed x0 x1 x2 x3 x4 x5 : Bytes) := started 13 x5 16 545 (E0S16 seed x0 x1 x2 x3 x4 x5)
abbrev E0S18 (seed x0 x1 x2 x3 x4 x5 : Bytes) := received 13 x5 17 577 (E0S17 seed x0 x1 x2 x3 x4 x5)
abbrev E0S19 (seed x0 x1 x2 x3 x4 x5 : Bytes) := finished 13 x5 18 609 (E0S18 seed x0 x1 x2 x3 x4 x5)
abbrev E0S20 (seed x0 x1 x2 x3 x4 x5 : Bytes) := released 0 19 641 (E0S19 seed x0 x1 x2 x3 x4 x5)
abbrev E0S21 (seed x0 x1 x2 x3 x4 x5 : Bytes) := offered 0 20 673 674 (E0S20 seed x0 x1 x2 x3 x4 x5)
abbrev E0S22 (seed x0 x1 x2 x3 x4 x5 : Bytes) := rotated 0 21 705 706 (E0S21 seed x0 x1 x2 x3 x4 x5)
abbrev E0S23 (seed x0 x1 x2 x3 x4 x5 : Bytes) := closed (E0S22 seed x0 x1 x2 x3 x4 x5)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
