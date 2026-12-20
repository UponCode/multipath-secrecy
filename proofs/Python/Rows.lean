import Python.Keep
set_option autoImplicit false

/-!
Encodings and rewriting rules for `site_ledger.witness`.

A site row is what `SELECT epoch,serial,sender,receiver,revoked,owner,stamp,low,high FROM ranges`
returns: a tuple of the nine columns in that order. Each column holds the value of its field of
`SiteRow` by `enc`: `revoked` as a Python bool, `low` and `high` as their numbers. In SQLite
these three are an integer and two 8-byte blobs; the Python code reads them only through the
table leaves `bool(row[4])`, `int.from_bytes(row[7], "big")` and the label test with
`label > row[8]`, whose meanings are `row.revoked`, `row.low` and `row.high`. The fields `pair`
and `spent` of `SiteRow` are not columns of the query: the encoding drops them and decoding sets
them to `0` and `[]`, so a leaf sees only the columns.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

instance encSiteRow : Enc SiteRow := ⟨fun r => .tuple [enc r.epoch, enc r.serial, enc r.sender,
  enc r.receiver, enc r.revoked, enc r.owner, enc r.stamp, enc r.low, enc r.high]⟩

instance decSiteRow : Dec SiteRow := ⟨fun
  | .tuple [a, b, c, d, e, f, g, h, i] => do
    let epoch ← Dec.dec a
    let serial ← Dec.dec b
    let sender ← Dec.dec c
    let receiver ← Dec.dec d
    let revoked ← Dec.dec e
    let owner ← Dec.dec f
    let stamp ← Dec.dec g
    let low ← Dec.dec h
    let high ← Dec.dec i
    pure { pair := 0, low := low, high := high, epoch := epoch, serial := serial,
           sender := sender, receiver := receiver, revoked := revoked, owner := owner,
           stamp := stamp, spent := [] }
  | _ => none⟩

/-- The columns of a row, as the query returns them. -/
def rowCols (r : SiteRow) : SiteRow := { r with pair := 0, spent := [] }

theorem dec_row (r : SiteRow) : (Dec.dec (enc r) : Option SiteRow) = some (rowCols r) := by
  simp only [enc, Dec.dec]
  simp [encNat, rowCols]

/-- Reading a row back gives its columns. -/
@[simp] theorem decM_row (r : SiteRow) : (decM (enc r) : M SiteRow) = pure (rowCols r) := by
  simp [decM, dec_row]

@[simp] theorem rowCols_epoch (r : SiteRow) : (rowCols r).epoch = r.epoch := rfl
@[simp] theorem rowCols_serial (r : SiteRow) : (rowCols r).serial = r.serial := rfl
@[simp] theorem rowCols_sender (r : SiteRow) : (rowCols r).sender = r.sender := rfl
@[simp] theorem rowCols_receiver (r : SiteRow) : (rowCols r).receiver = r.receiver := rfl
@[simp] theorem rowCols_revoked (r : SiteRow) : (rowCols r).revoked = r.revoked := rfl
@[simp] theorem rowCols_owner (r : SiteRow) : (rowCols r).owner = r.owner := rfl
@[simp] theorem rowCols_stamp (r : SiteRow) : (rowCols r).stamp = r.stamp := rfl
@[simp] theorem rowCols_low (r : SiteRow) : (rowCols r).low = r.low := rfl
@[simp] theorem rowCols_high (r : SiteRow) : (rowCols r).high = r.high := rfl

/-- `row is None` on an optional row: a row is a tuple, not `None`. -/
@[simp] theorem cmp_is_none_row (o : Option SiteRow) :
    cmpSem .is_ (enc o) .none = pure o.isNone := by
  cases o <;> rfl

/-- Pairs read back componentwise. -/
instance {α β : Type} [Enc α] [Dec α] [Round α] [Enc β] [Dec β] [Round β] : Round (α × β) :=
  ⟨fun p => by
    show (match Val.tuple [enc p.1, enc p.2] with
      | .tuple [a, b] => (do let x ← Dec.dec a; let y ← Dec.dec b; pure (x, y) : Option (α × β))
      | _ => none) = some p
    simp [Round.round]⟩

/-- A pure continuation after a connection moves into it. -/
@[simp] theorem map_connection {α β : Type} (f : α → β) (m : M α) :
    f <$> connection m = connection (f <$> m) := by
  simp [connection]

theorem connection_congr {α : Type} {m n : M α} (h : m = n) : connection m = connection n := by
  rw [h]

theorem transaction_congr {α : Type} (p : Part) {m n : M α} (h : m = n) :
    transaction p m = transaction p n := by
  rw [h]

/-! Examples: the encoding is not empty and tells rows apart from `None`. -/

example : (enc (some (⟨3, 1, 2, 4, 5, 6, 7, false, 8, 9, []⟩ : SiteRow)) : Val) ≠ .none := by
  simp [enc]

example (r : SiteRow) : (decM (enc r) : M SiteRow) = pure { r with pair := 0, spent := [] } :=
  decM_row r

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
