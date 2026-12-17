import ControlBytes

set_option autoImplicit false

open Retry.Receiver Retry.Renewal.Onward.Lifetime
open Retry.Renewal.Onward.Lifetime.Transition

/- Only fixed public test inputs. No runtime secrets or file inputs. -/
private def sample (n salt : Nat) : Bytes :=
  (List.range n).map fun i => BitVec.ofNat 8 (i * 73 + i / 251 + salt)

private def hex (bs : Bytes) : String :=
  let digit := fun i => Char.ofNat (if i < 10 then 48 + i else 87 + i)
  String.ofList (bs.flatMap fun b => [digit (b.toNat / 16),digit (b.toNat % 16)])

def main : IO Unit := do
  let b := fun n => ofBytes 8320 (sample 1040 n)
  let (ticket,proof) := documents6 ⟨0x0102030405060708,0x1122334455667788⟩
    (sample 1040 19) (b 37) (b 47) (b 57) (b 87)
  IO.println (hex ticket)
  IO.println (hex proof)
