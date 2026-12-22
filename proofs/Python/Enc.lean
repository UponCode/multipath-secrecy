import Python.Sem
set_option autoImplicit false

/-!
How the typed values of the translation are Python values: `enc` writes a Lean value as a
Python value, and `dec` reads it back, with `none` for a value it does not read. A leaf decodes
its arguments with `decM`, for which such a value is outside the model (`bad` of `Python.Sem`): a
Python operation on it need not raise (a negative `int` where a natural number is expected, for
example). `someM` reads a value of which Python takes a part, where `None` raises. The theorems hold
for every value of the unknown in `bad`, so no run that they describe decodes such a value
(`Python.Supported`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

class Enc (α : Type) where
  enc : α → Val

class Dec (α : Type) where
  dec : Val → Option α

export Enc (enc)

def decM {α : Type} [Dec α] (v : Val) : M α :=
  match Dec.dec v with
  | some a => pure a
  | none => bad

/-- Read a value on which the next Python operation is a subscript, an attribute or an unpacking.
`None` raises there, as in CPython (`None["state"]` and `a, b = None` are a `TypeError`, `None.x` an
`AttributeError`). Any other value that does not decode is outside the model (`bad`), as in `decM`.
The dump writes it only where Python does such an operation on that value
(`NONE_RAISES` of `scripts/python_dump.py`). -/
def someM {α : Type} [Dec α] : Val → M α
  | .none => raise
  | v => decM v

instance : Enc Role := ⟨fun | .alice => .str "alice" | .bob => .str "bob"⟩
instance : Dec Role := ⟨fun | .str "alice" => some .alice | .str "bob" => some .bob | _ => none⟩
instance : Enc Store := ⟨fun s => .obj (.store s)⟩
instance : Dec Store := ⟨fun | .obj (.store s) => some s | _ => none⟩
instance : Enc Request := ⟨fun r => .obj (.request r)⟩
instance : Enc Material := ⟨fun m => .obj (.material m)⟩
instance : Enc Device := ⟨fun d => .obj (.device d)⟩
instance : Dec Device := ⟨fun | .obj (.device d) => some d | _ => none⟩
instance : Enc Spot := ⟨fun s => .obj (.spot s)⟩
instance : Dec Spot := ⟨fun | .obj (.spot s) => some s | _ => none⟩
/-- A status word as the Python string the code writes. The translation maps two strings to
`Word.waitingReceipt`: `"waiting_receipt"` (a state of `status()`) and `"waiting_for_receipt"` (a
result of activation); it is written as the first, so the second is not covered here.
`Word.refused` has no string of its own in the table and is written `"refused"`. -/
def wordText : Word → String
  | .handedOut => "handed_out" | .taken => "taken" | .needsNew => "needs_new_provisioning"
  | .refused => "refused" | .opened => "opened" | .waitingReceipt => "waiting_receipt"
  | .retired => "retired" | .closed => "closed" | .waitingActivation => "waiting_activation"
  | .frozen => "frozen" | .pending => "pending" | .open => "open"
instance : Enc Word := ⟨fun w => .str (wordText w)⟩
instance : Dec Word := ⟨fun
  | .str "handed_out" => some .handedOut | .str "taken" => some .taken
  | .str "needs_new_provisioning" => some .needsNew | .str "refused" => some .refused
  | .str "opened" => some .opened | .str "waiting_receipt" => some .waitingReceipt
  | .str "retired" => some .retired | .str "closed" => some .closed
  | .str "waiting_activation" => some .waitingActivation | .str "frozen" => some .frozen
  | .str "pending" => some .pending | .str "open" => some .open
  | _ => none⟩
instance : Dec Material := ⟨fun | .obj (.material m) => some m | _ => none⟩
instance : Dec Request := ⟨fun | .obj (.request r) => some r | _ => none⟩
/-- A caller argument of an unexpected Python type is an object of no other kind. -/
instance {α : Type} [Enc α] : Enc (Loose α) := ⟨fun | .val a => enc a | .other => .obj .other⟩
instance {α : Type} [Dec α] : Dec (Loose α) :=
  ⟨fun | .obj .other => some .other | v => (Dec.dec v).map .val⟩
/-- A natural number is a Python `int`. Kept folded so that rewriting works on `enc n`. -/
@[irreducible] def encNat (n : Nat) : Val := .int n
instance : Enc Nat := ⟨encNat⟩
instance : Dec Nat := ⟨fun | .int i => if 0 ≤ i then some i.toNat else none | _ => none⟩
instance : Enc Int := ⟨.int⟩
instance : Dec Int := ⟨fun | .int i => some i | _ => none⟩
instance : Enc Bool := ⟨.bool⟩
instance : Dec Bool := ⟨fun | .bool b => some b | _ => none⟩
instance : Enc Unit := ⟨fun _ => .none⟩
instance : Dec Unit := ⟨fun | .none => some () | _ => none⟩
instance : Enc String := ⟨.str⟩
instance : Dec String := ⟨fun | .str s => some s | _ => none⟩
instance : Enc Ref := ⟨fun r => .obj (.ref r)⟩
instance : Dec Ref := ⟨fun | .obj (.ref r) => some r | _ => none⟩
instance (priority := high) : Enc Bytes := ⟨.bytes⟩
instance (priority := high) : Dec Bytes := ⟨fun | .bytes b => some b | _ => none⟩
instance {α : Type} [Enc α] : Enc (List α) := ⟨fun xs => .list (xs.map enc)⟩
/-- A leaf that reads a sequence takes a list or a tuple: Python iterates both alike. -/
instance {α : Type} [Dec α] : Dec (List α) :=
  ⟨fun | .list vs => vs.mapM Dec.dec | .tuple vs => vs.mapM Dec.dec | _ => none⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) := ⟨fun p => .tuple [enc p.1, enc p.2]⟩
instance {α β : Type} [Dec α] [Dec β] : Dec (α × β) :=
  ⟨fun | .tuple [a, b] => do let x ← Dec.dec a; let y ← Dec.dec b; pure (x, y) | _ => none⟩
instance {α : Type} [Enc α] : Enc (Option α) := ⟨fun | none => .none | some a => enc a⟩
instance {α : Type} [Dec α] : Dec (Option α) := ⟨fun | .none => some none | v => (Dec.dec v).map some⟩

/-- `Core.status` returns a dict. Its value here is the tuple of the five keys that the
translation keeps, in this order: state, outstanding, remaining_starts, remaining_answers,
prefix_failed. The other keys are not represented. -/
instance : Enc Status := ⟨fun s => .tuple [enc s.state, enc s.outstanding, enc s.startsLeft,
  enc s.answersLeft, enc s.prefixFailed]⟩
instance : Dec Status := ⟨fun
  | .tuple [a,b,c,d,e] => do
    let a ← Dec.dec a; let b ← Dec.dec b; let c ← Dec.dec c; let d ← Dec.dec d; let e ← Dec.dec e
    pure { state := a, outstanding := b, startsLeft := c, answersLeft := d, prefixFailed := e }
  | _ => none⟩

/-- `d[key]` on the dict that `Core.status` returns. The dict is represented by the tuple of the
five keys that the translation keeps (`Enc Status`), and the subscript reads the component of its
key, which is what Python's subscript of the dict returns. The dump writes it only for these five
keys, so the last test never fails on a dumped program. -/
def statusKey (k : String) : Val → M Val
  | .tuple [a, b, c, d, e] =>
    if k = "state" then pure a else if k = "outstanding" then pure b
    else if k = "remaining_starts" then pure c else if k = "remaining_answers" then pure d
    else if k = "prefix_failed" then pure e else bad
  | _ => bad

/-- `x[i]` on a tuple or a list, for a constant index `i ≥ 0`: the element; an index outside it, or a
value that is not a tuple or a list, is outside the model (`bad`), where CPython raises `IndexError` or
`TypeError`. -/
def itemAt (i : Nat) : Val → M Val
  | .tuple xs | .list xs => match xs[i]? with
    | some v => pure v
    | none => bad
  | _ => bad

/-- Reading back what was written gives the value. -/
class Round (α : Type) [Enc α] [Dec α] : Prop where
  round : ∀ a : α, Dec.dec (enc a) = some a

theorem decM_enc {α : Type} [Enc α] [Dec α] [Round α] (a : α) : decM (enc a) = pure a := by
  simp [decM,Round.round a]

instance : Round Nat := ⟨fun n => by simp [enc,encNat,Dec.dec]⟩
instance : Round Int := ⟨fun _ => rfl⟩
instance : Round Bool := ⟨fun _ => rfl⟩
instance : Round Unit := ⟨fun _ => rfl⟩
instance : Round String := ⟨fun _ => rfl⟩
instance : Round Ref := ⟨fun _ => rfl⟩
instance : Round Bytes := ⟨fun _ => rfl⟩
instance : Round Role := ⟨fun r => by cases r <;> rfl⟩
instance : Round Store := ⟨fun _ => rfl⟩
instance : Round Request := ⟨fun _ => rfl⟩
instance : Round Material := ⟨fun _ => rfl⟩
instance : Round Device := ⟨fun _ => rfl⟩
instance : Round Spot := ⟨fun _ => rfl⟩
instance : Round Word := ⟨fun w => by cases w <;> rfl⟩
instance : Round (Option Spot) := ⟨fun o => by cases o <;> rfl⟩
instance : Round Status := ⟨fun s => by
  obtain ⟨a,b,c,d,e⟩ := s
  show (do
    let a ← Dec.dec (enc a); let b ← Dec.dec (enc b); let c ← Dec.dec (enc c)
    let d ← Dec.dec (enc d); let e ← Dec.dec (enc e)
    pure ({ state := a, outstanding := b, startsLeft := c, answersLeft := d, prefixFailed := e } :
      Status)) = _
  simp only [Round.round]
  rfl⟩
instance : Round (Loose Request) := ⟨fun a => by cases a <;> rfl⟩
instance : Round (Option Nat) := ⟨fun a => by
  cases a with
  | none => rfl
  | some n => simp [enc,encNat,Dec.dec]⟩
instance : Round (Option Bytes) := ⟨fun a => by cases a <;> rfl⟩

omit [Stop] in
theorem mapM_dec_enc {α : Type} [Enc α] [Dec α] [Round α] :
    ∀ xs : List α, (xs.map enc).mapM (Dec.dec (α := α)) = some xs
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons,Round.round x,mapM_dec_enc xs]

instance {α : Type} [Enc α] [Dec α] [Round α] : Round (List α) := ⟨fun xs => mapM_dec_enc xs⟩

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
