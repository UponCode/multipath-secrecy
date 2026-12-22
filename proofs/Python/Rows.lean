import Python.Keep
set_option autoImplicit false

/-!
Encodings and rewriting rules for `site_ledger.witness`.

A site row is what `SELECT epoch,serial,sender,receiver,revoked,owner,stamp,low,high FROM ranges`
returns: a tuple of the nine columns in that order. Each column holds the value of its field of
`SiteRow` by `enc`: `revoked` as a Python bool, `owner` as an `OwnerId` (`None` for the number 0,
which is `NULL` in the ledger), `low` and `high` as their numbers. In SQLite
these three are an integer and two 8-byte blobs; the Python code reads them only through the
table leaves `bool(row[4])`, `int.from_bytes(row[7], "big")` and the label test with
`label > row[8]`, whose meanings are `row.revoked`, `row.low` and `row.high`. The fields `pair`
and `spent` of `SiteRow` are not columns of the query: the encoding drops them and decoding sets
them to `0` and `[]`, so a leaf sees only the columns.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- The owner of a pair in the site ledger, as the translation writes it: a number, with 0 for
no owner. Python has `None` for no owner (the default `owner=None` of `witness`, and `NULL` in
the `owner` column after `reserve`) and a text otherwise (`secrets.token_hex(32)`), which is its
number, as for the other texts of the ledger. The encoding is one-to-one on these values: 0 is
`None`, any other number is that `int`. The empty string, which Python never stores as an owner,
has no value here. -/
def OwnerId := Nat

/-- A number of the translation as an owner. -/
def OwnerId.of (n : Nat) : OwnerId := n
/-- An owner as the number of the translation. -/
def OwnerId.n (o : OwnerId) : Nat := o

@[simp] theorem OwnerId.n_of (n : Nat) : (OwnerId.of n).n = n := rfl

/-- An owner as a Python value: `None` for 0, the `int` otherwise. Kept folded, as `encNat`, so
that rewriting works on `enc o`. -/
@[irreducible] def encOwner (o : OwnerId) : Val := if o.n = 0 then .none else .int o.n

instance : Enc OwnerId := ⟨encOwner⟩
instance : Dec OwnerId := ⟨fun
  | .none => some (OwnerId.of 0)
  | .int i => if 0 < i then some (OwnerId.of i.toNat) else none
  | _ => none⟩

theorem enc_owner_def (n : Nat) : (enc (OwnerId.of n) : Val) = if n = 0 then .none else .int n := by
  show encOwner (OwnerId.of n) = _
  unfold encOwner
  rfl

@[simp] theorem enc_owner_zero : (enc (OwnerId.of 0) : Val) = .none := by
  rw [enc_owner_def]
  rfl

/-- An owner read back gives its number. -/
theorem dec_owner (n : Nat) : (Dec.dec (enc (OwnerId.of n)) : Option OwnerId) = some (OwnerId.of n) := by
  rw [enc_owner_def]
  rcases n with _ | k
  · rfl
  · have hp : (0 : Int) < ((k + 1 : Nat) : Int) := by omega
    show (if (0 : Int) < ((k + 1 : Nat) : Int) then some (OwnerId.of ((k + 1 : Nat) : Int).toNat)
      else none) = _
    simp only [hp, ↓reduceIte, Int.toNat_natCast]

instance : Round OwnerId := ⟨fun a => dec_owner a⟩

variable [Stop] in
@[simp] theorem decM_owner (n : Nat) :
    OwnerId.n <$> (decM (enc (OwnerId.of n)) : M OwnerId) = pure n := by
  simp only [decM, dec_owner]
  rfl

variable [Stop] in
/-- `==` on two owners is equality of their numbers: `None == None`, and a text is never `None`. -/
@[simp] theorem cmp_eq_owner (a b : Nat) :
    cmpSem .eq (enc (OwnerId.of a)) (enc (OwnerId.of b)) = pure (decide (a = b)) := by
  rw [enc_owner_def, enc_owner_def]
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · rfl
  · rfl
  · show pure (eqSem (.int ((a + 1 : Nat) : Int)) (.int ((b + 1 : Nat) : Int))) = _
    simp only [eqSem]
    congr 1
    by_cases h : a = b <;> simp [h] <;> omega

variable [Stop] in
@[simp] theorem test_owner (n : Nat) :
    (enc (OwnerId.of n) : Val).test = pure (enc (OwnerId.of n) : Val).truthy := by
  rw [enc_owner_def]
  rcases n with _ | k <;> rfl

/-- `not owner`: Python's truth value of an owner is false exactly for `None`. -/
@[simp] theorem truthy_owner (n : Nat) : (enc (OwnerId.of n) : Val).truthy = (n != 0) := by
  rw [enc_owner_def]
  rcases n with _ | k
  · rfl
  · show (((k + 1 : Nat) : Int) != 0) = _
    simp
    omega

instance encSiteRow : Enc SiteRow := ⟨fun r => .tuple [enc r.epoch, enc r.serial, enc r.sender,
  enc r.receiver, enc r.revoked, enc (OwnerId.of r.owner), enc r.stamp, enc r.low, enc r.high]⟩

instance decSiteRow : Dec SiteRow := ⟨fun
  | .tuple [a, b, c, d, e, f, g, h, i] => do
    let epoch ← Dec.dec a
    let serial ← Dec.dec b
    let sender ← Dec.dec c
    let receiver ← Dec.dec d
    let revoked ← Dec.dec e
    let owner ← OwnerId.n <$> (Dec.dec f : Option OwnerId)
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
  have h : (Dec.dec (enc r) : Option SiteRow) =
      ((Dec.dec (enc r.epoch) : Option Nat).bind fun epoch =>
        (Dec.dec (enc r.serial) : Option Nat).bind fun serial =>
        (Dec.dec (enc r.sender) : Option Nat).bind fun sender =>
        (Dec.dec (enc r.receiver) : Option Nat).bind fun receiver =>
        (Dec.dec (enc r.revoked) : Option Bool).bind fun revoked =>
        (OwnerId.n <$> (Dec.dec (enc (OwnerId.of r.owner)) : Option OwnerId)).bind fun owner =>
        (Dec.dec (enc r.stamp) : Option Nat).bind fun stamp =>
        (Dec.dec (enc r.low) : Option Nat).bind fun low =>
        (Dec.dec (enc r.high) : Option Nat).bind fun high =>
        some (⟨0, low, high, epoch, serial, sender, receiver, revoked, owner, stamp, []⟩ :
          SiteRow)) := rfl
  rw [h]
  simp only [Round.round, Option.bind_some]
  rfl

variable [Stop] in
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

variable [Stop] in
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

variable [Stop] in
example (r : SiteRow) : (decM (enc r) : M SiteRow) = pure { r with pair := 0, spent := [] } :=
  decM_row r

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
