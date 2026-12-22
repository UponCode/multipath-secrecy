import Python.Rows
set_option autoImplicit false

/-!
Python values for the Lean types that the dump of all translated functions (`Python.Ast`)
decodes or returns beyond those of `Python.Enc` and `Python.Rows`. Each instance names the Python value
it stands for and what of it is not represented.

Common to several of them, as in `Python.Enc` for `Status` and in `Python.Rows` for `SiteRow`:
* a frozen dataclass, a dict and an SQLite row are tuples of their fields, keys or columns,
  in their Python order; for a dict only the keys the translation keeps are in the tuple;
* a session label (8 bytes) and the text fields of the policy are their numbers, a store path
  is the handle of its files (`Ref`), as everywhere in the translation;
* an SQLite flag column (an `int`) is a Python `bool`; the code reads it only through leaves.

Two tuples are equal when their elements are, which is how CPython compares two dataclasses of
one class and two rows; a value here is never compared with a value of another class.
`Round` instances are not given here.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The `purpose` keyword of `Endpoint._take_chunk`: the strings `"local"` and `"ticket"`. The
default `"data"` has no `Purpose`; it does not decode. -/
instance : Enc Purpose := ⟨fun | .local => .str "local" | .ticket => .str "ticket"⟩
instance : Dec Purpose := ⟨fun | .str "local" => some .local | .str "ticket" => some .ticket | _ => none⟩

/-- `LocalBatch(LocalRequest(session, generation, names), identifiers, keys)` as the tuple
`((session, generation, names), identifiers, keys)`. The session is its number; an identifier,
the text `"%s-%08x-%02x" % (label.hex(), name, offset)`, is the triple `(label, name, offset)`
of its numbers (by the encoding of pairs, `(label, (name, offset))`), a one-to-one map. -/
instance : Enc Batch := ⟨fun b => .tuple [.tuple [enc b.label, enc b.generation,
  .tuple (b.names.map enc)], .tuple (b.identifiers.map enc), .tuple (b.keys.map enc)]⟩
instance : Dec Batch := ⟨fun
  | .tuple [.tuple [l, g, n], i, k] => do
    let label ← Dec.dec l
    let generation ← Dec.dec g
    let names ← Dec.dec n
    let identifiers ← Dec.dec i
    let keys ← Dec.dec k
    pure { label := label, generation := generation, names := names,
           identifiers := identifiers, keys := keys }
  | _ => none⟩

/-- The row of `Controller._row()`, `SELECT pair,client,purpose,epoch,serial,revoked,label,
sender,receiver FROM binding`: the tuple of these nine columns, whose last two are the fields
`left` and `right`. `revoked` is a Python bool (an `int` in SQLite). The fields `sender`,
`receiver` (the checkpoint), `prior` and `pending` (the history) are not columns of the query:
the encoding drops them and decoding sets them to `0`. -/
instance : Enc Policy := ⟨fun p => .tuple [enc p.pair, enc p.client, enc p.purpose, enc p.epoch,
  enc p.serial, enc p.revoked, enc p.label, enc p.left, enc p.right]⟩
instance : Dec Policy := ⟨fun
  | .tuple [a, b, c, d, e, f, g, h, i] => do
    let pair ← Dec.dec a
    let client ← Dec.dec b
    let purpose ← Dec.dec c
    let epoch ← Dec.dec d
    let serial ← Dec.dec e
    let revoked ← Dec.dec f
    let label ← Dec.dec g
    let left ← Dec.dec h
    let right ← Dec.dec i
    pure { pair := pair, client := client, purpose := purpose, epoch := epoch, serial := serial,
           revoked := revoked, label := label, left := left, right := right, sender := 0,
           receiver := 0, prior := 0, pending := 0 }
  | _ => none⟩

/-- A `StreamPosition` given by a caller. Only a position whose fields are a session label and
two natural numbers has a value here (`.obj (.spot s)`); it decodes to the position with these
fields. A `StreamPosition` with fields of other types has no value in `Val`: no encoding is
given, and decoding another value fails (a `Loose Position` decodes `.obj .other` to `.other`). -/
instance : Dec Position := ⟨fun
  | .obj (.spot s) => some ⟨.val s.session, .val (s.generation : Int), .val (s.name : Int)⟩
  | _ => none⟩

/-- What `recover_prefix` returns: `row[0]`, the saved ACK (bytes), or `frames`, the row
`SELECT first,second FROM recovery`, a tuple of two byte strings. -/
instance : Enc Recovered := ⟨fun | .ack f => .bytes f | .frames a b => .tuple [.bytes a, .bytes b]⟩
instance : Dec Recovered := ⟨fun
  | .bytes f => some (.ack f)
  | .tuple [.bytes a, .bytes b] => some (.frames a b)
  | _ => none⟩

/-- The row `SELECT key, masks, old_session, attempts_left FROM opening`: the tuple of the four
columns; the old session label is its number. The tuple `(key, masks, session)` that
`_new_store` passes to `provision` is another value, which this instance does not read. -/
instance : Enc Opening := ⟨fun o => .tuple [.bytes o.key, .bytes o.masks, enc o.old, enc o.left]⟩
instance : Dec Opening := ⟨fun
  | .tuple [a, b, c, d] => do
    let key ← Dec.dec a
    let masks ← Dec.dec b
    let old ← Dec.dec c
    let left ← Dec.dec d
    pure { key := key, masks := masks, old := old, left := left }
  | _ => none⟩

/-- The dict of `Endpoint._result` (an answer of a rollover step): the tuple of the two keys the
translation keeps, `state` and `document`, in this order. The keys `role`, `identifiers`,
`new_session`, `digest`, `new_store`, `new_anchor` and `depth` are not represented. -/
instance : Enc Answer := ⟨fun a => .tuple [enc a.state, .bytes a.document]⟩
instance : Dec Answer := ⟨fun
  | .tuple [a, b] => do
    let state ← Dec.dec a
    let document ← Dec.dec b
    pure { state := state, document := document }
  | _ => none⟩

@[simp] theorem someM_batch (b : Batch) : (someM (enc b) : M Batch) = decM (enc b) := rfl
@[simp] theorem someM_answer (a : Answer) : (someM (enc a) : M Answer) = decM (enc a) := rfl
/-- `None["state"]` on the result of `hand_over`, which may be `None`: a `TypeError`. -/
@[simp] theorem someM_none {α : Type} [Dec α] : (someM .none : M α) = raise := rfl

/-- A place of a store file, as `provision` gets it (a `pathlib.Path` in Python): the final path is
the handle of its files, as every store path here, and the staging name `staged(path)` is the
pair of the text `"staged"` and that handle. The pair is a representation built from existing
values (no new constructor of `Val`); no dumped code takes it apart, and the leaves that write
the file decode it. The two forms are different values, and neither is `None`. -/
instance : Enc Slot := ⟨fun | .final r => enc r | .staged r => .tuple [.str "staged", enc r]⟩
instance : Dec Slot := ⟨fun
  | .obj (.ref r) => some (.final r)
  | .tuple [.str "staged", .obj (.ref r)] => some (.staged r)
  | _ => none⟩
instance : Round Slot := ⟨fun s => by cases s <;> rfl⟩

/-- The argument `opening=(key, masks, old_session)` of `provision` and `_new_store`, or `None`. -/
def openingVal : Option (Bytes × Bytes × Nat) → Val
  | none => .none
  | some (k, m, s) => .tuple [.bytes k, .bytes m, enc s]

/-- The opening row that `provision` writes for it: Python appends `RECEIPT_ATTEMPTS`, which the
dump reads from the source (8), to the tuple. -/
def openingRow (o : Option (Bytes × Bytes × Nat)) : Option Opening :=
  o.map fun x => ⟨x.1, x.2.1, x.2.2, 8⟩

/-- The role of a transition record: the string `"issuer"` (true) or `"taker"` (false). -/
def issuerText : Bool → String
  | true => "issuer"
  | false => "taker"

/-- The text of a role that `_remember` writes into the transition row, read as the Bool of the
translation (`issuerText`); another value is outside the model. -/
def issuerM : Val → M Bool
  | .str "issuer" => pure true
  | .str "taker" => pure false
  | _ => bad

theorem issuerM_text (b : Bool) : issuerM (.str (issuerText b)) = pure b := by cases b <;> rfl

/-- The dict of `Endpoint._record` (the transition row): the tuple of the four keys the
translation keeps, in dict order: `role` (see `issuerText`), `new_session` (its number),
`document` and `new_store` (the handle of the files at that path). The keys `identifiers`,
`digest` and `new_anchor` are not represented. -/
instance : Enc Handover := ⟨fun h => .tuple [.str (issuerText h.issuer), enc h.next, .bytes h.document,
  enc h.place]⟩
instance : Dec Handover := ⟨fun
  | .tuple [.str r, b, c, d] => do
    let issuer ← (if r = "issuer" then some true else if r = "taker" then some false else none)
    let next ← Dec.dec b
    let document ← Dec.dec c
    let place ← Dec.dec d
    pure { issuer := issuer, next := next, document := document, place := place }
  | _ => none⟩

@[simp] theorem someM_handover (h : Handover) : (someM (enc h) : M Handover) = decM (enc h) := rfl

/-- `issued.request` in `Controller.release`: the `LocalRequest(session, generation, names)` of the
`LocalBatch` `issued`, which `release` passes to `fetch_local`. It is represented by the batch
fields it has: the batch with no identifiers and no keys. Its Python value here is therefore
`((session, generation, names), (), ())` (`Enc Batch`), the value of a `LocalBatch` with empty
identifiers and keys, where CPython passes the `LocalRequest` itself. The dumped `fetch_local`
decodes its argument as a `Batch`, and its type tests of the request are table leaves fixed to
`false`. The translation passes the batch itself (`Core.fetchLocal t9 issued`); `Core.fetchLocal`
reads only the label, generation and names of its argument (`fetchLocal_request`). -/
def requestOf (b : Batch) : Batch := {b with identifiers := [], keys := []}

omit [Stop] in
/-- `Core.fetchLocal` reads only the label, the generation and the names of its argument: on two
batches that agree on these three fields it is the same computation. -/
theorem fetchLocal_fields (s : Ref) (b c : Batch) (hl : b.label = c.label)
    (hg : b.generation = c.generation) (hn : b.names = c.names) :
    Core.fetchLocal s b = Core.fetchLocal s c := by
  unfold Core.fetchLocal
  rw [hl, hg, hn]

omit [Stop] in
/-- The representation `requestOf b` of `b.request` gives `Core.fetchLocal` the computation of the
batch `b` itself: they agree on the label, the generation and the names. -/
theorem fetchLocal_request (s : Ref) (b : Batch) :
    Core.fetchLocal s (requestOf b) = Core.fetchLocal s b :=
  fetchLocal_fields s _ _ rfl rfl rfl

/-- The `with` protocol of `Core` around a block: `__enter__` returns the object, which the dump
binds, and `__exit__` calls `close()`, which closes its endpoint: `closeHandle`, the meaning that
the tables give `ep.close()`. An exception of the block propagates after the close. The
constructor before it runs as Python. -/
def coreBlock {α : Type} (r : Ref) (m : M α) : M α := do
  let out ← cleanup m (closeHandle r)
  closeHandle r
  pure out

omit [Stop] in
/-- The translation's `with Core(...)` block is the constructor, then `coreBlock`. -/
theorem withCore_eq {α : Type} (r : Ref) (body : Ref → M α) :
    withCore r body = (do Core.open r 0; coreBlock r (body r)) := rfl

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
