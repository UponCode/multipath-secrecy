import StreamFence

set_option autoImplicit false
open Retry.Receiver Retry.Renewal.Onward.Lifetime.Transition
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/- Public deterministic inputs only. -/
def main : IO Unit := do
  let fixture : Packet := (17,29)
  let t := wireTicket fixture
  let z := toBytes 64 (37 : Receipt)
  unless parseTicket t == some fixture && (parseTicket (t.drop 1)).isNone &&
      (parseTicket (t ++ [0])).isNone && (parseTicket ([0,0,0,12] ++ t.drop 4)).isNone &&
      parseReceipt z == some 37 && (parseReceipt (z.drop 1)).isNone &&
      (parseReceipt (z ++ [0])).isNone do
    throw <| IO.userError "document fixture failed"
  let book := traceGate ⟨0,32⟩ [.check 8 true,.check 9 true,.check 10 true,.check 11 true,
    .fence 12,.reopen,.check 12 true,.check 13 true,.check 13 true,.check 14 true]
  IO.println (String.intercalate "," ((book.1.floor :: book.1.left :: book.2).map toString))
  let payload := (List.range 1024).map (fun n => BitVec.ofNat 8 (n*11 + n/32))
  for piece in pieces 32 payload do
    IO.println (String.intercalate "," (piece.map (fun x => toString x.toNat)))
