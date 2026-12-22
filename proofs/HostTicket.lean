import HostTake
import HostGame

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
# The test of the ticket text in `take_over`

`Endpoint.take_over` first compares the frame with the only ticket that this session can get
(`expected`). Then it decrypts the block and tests its text (`ticketTest`), and tests that the names
are 8, 9 and 10. Here the functions of profile 6 are the ones of `HostGame`.

* `ticket_accepted`: a frame of the length that `parse_frame` accepts and equal to that ticket has the
  names 8, 9, 10 and passes the test. The theorem has no condition on the chunk: a chunk shorter than
  1024 bytes gives a shorter frame, and any longer one a frame of 1044 bytes. CPython's `_ticket`
  raises for every chunk other than one of 1040 bytes; the model does not assume that a store holds
  only such chunks.
* `takeover_refused`: so the checking transaction of `take_over` refuses only for the reasons that
  come before the test or after it: another carrier, a carrier chunk that is not there, another
  frame, or a named chunk that is not there.

Not covered: Python raises where the key part of the chunk has another width than 1024 + 16 bytes
(`xor_bytes`, `tag`); `C.ticket` and `xorBytes` are total.
-/

theorem orTest_false (b : M Bool) : orTest (pure false) b = b := rfl
theorem long_length (n : Nat) : (long n).length = 8 := rfl

/-- A text of the right form passes, whatever zeros follow the names. -/
theorem ticketTest_form (old new : Nat) (z : Bytes) (hz : ∀ x ∈ z, x = 0) :
    ticketTest .bob .alice old new 3 [8,9,10] ([73,67,45,67,84,76,2,5,6,1] ++ long old ++ long new ++
      [3,0,0,0,8,0,0,0,9,0,0,0,10] ++ z) = pure false := by
  have none : (z.any fun x => decide (x ≠ 0)) = false := by
    simp only [List.any_eq_false,decide_eq_true_eq,Decidable.not_not]
    exact hz
  have la := long_length old
  have lb := long_length new
  unfold ticketTest
  generalize long old = a at *
  generalize long new = b at *
  match a, la with
  | [a0,a1,a2,a3,a4,a5,a6,a7], _ =>
  match b, lb with
  | [b0,b1,b2,b3,b4,b5,b6,b7], _ =>
  have pw : decide (([8,9,10] : List Nat).Pairwise (· < ·)) = true := by decide
  simp only [List.cons_append,List.nil_append]
  show orTest (pure (decide ([73,67,45,67,84,76] ≠ ([73,67,45,67,84,76] : Bytes)))) (orTest (pure false)
    (orTest (pure false) (orTest (pure false) (orTest (pure false)
    (orTest (pure (decide ([a0,a1,a2,a3,a4,a5,a6,a7] ≠ [a0,a1,a2,a3,a4,a5,a6,a7])))
    (orTest (pure (decide ([b0,b1,b2,b3,b4,b5,b6,b7] ≠ [b0,b1,b2,b3,b4,b5,b6,b7])))
    (orTest (pure false) (orTest (pure (z.any fun x => decide (x ≠ 0)))
    (orTest (pure (!decide (([8,9,10] : List Nat).Pairwise (· < ·)))) (pure false)))))))))) = pure false
  rw [none,pw]
  simp [orTest_false]

/-- The text of the ticket that names 8, 9 and 10, as the functions of profile 6 write it. -/
def ticketText (old new : Nat) : Bytes :=
  _root_.padded 1024 (_root_.mark ++ [2,5,6,_root_.code .alice] ++ _root_.bigEndian 8 old ++
    _root_.bigEndian 8 new ++ [UInt8.ofNat ([8,9,10] : List Nat).length] ++ [8,9,10].flatMap word)

theorem ticketText_form (old new : Nat) : ticketText old new =
    [73,67,45,67,84,76,2,5,6,1] ++ long old ++ long new ++ [3,0,0,0,8,0,0,0,9,0,0,0,10] ++
      List.replicate 985 0 := by
  unfold ticketText _root_.padded
  congr 1

theorem ticketText_length (old new : Nat) : (ticketText old new).length = 1024 := by
  rw [ticketText_form]
  simp only [List.length_append,long_length,List.length_replicate,List.length_cons,List.length_nil]

theorem ticketTest_text (old new : Nat) :
    ticketTest .bob .alice old new 3 [8,9,10] (ticketText old new) = pure false := by
  rw [ticketText_form]
  exact ticketTest_form old new _ fun x h => (List.mem_replicate.mp h).2

/-- The names that `take_over` reads from the text. -/
def namesOf (text : Bytes) : List Nat :=
  (List.range 3).map fun i => number (slice text (27+4*i) (31+4*i))

theorem namesOf_text (old new : Nat) : namesOf (ticketText old new) = [8,9,10] := by
  rw [ticketText_form]
  have la := long_length old
  have lb := long_length new
  generalize long old = a at *
  generalize long new = b at *
  match a, la with
  | [a0,a1,a2,a3,a4,a5,a6,a7], _ =>
  match b, lb with
  | [b0,b1,b2,b3,b4,b5,b6,b7], _ =>
  generalize List.replicate 985 (0 : UInt8) = z
  rfl

/-- **The expected ticket passes the test of its text.** `ticket` is the ticket of profile 6 for
the carrying chunk, as `take_over` has compared, with the length that `parse_frame` has accepted.
Then the names are 8, 9 and 10, and the test gives `false`: `take_over` does not refuse there. -/
theorem ticket_accepted (dataKey chunk ticket : Bytes) (old new : Nat) (len : ticket.length = 1044)
    (same : _root_.profile6.ticket .alice dataKey old new [8,9,10] 11 chunk = ticket) :
    let text := xorBytes ((ticket.drop 4).take 1024) (chunk.take 1024)
    namesOf text = [8,9,10] ∧ ticketTest .bob .alice old new 3 (namesOf text) text = pure false := by
  have form : ticket = word 11 ++ xorBytes (ticketText old new) (chunk.take 1024) ++
      _root_.toeplitz 1024 dataKey (chunk.drop 1024)
        (xorBytes (ticketText old new) (chunk.take 1024)) := same.symm
  have cut : (chunk.take 1024).length = 1024 := by
    have l := congrArg List.length form
    simp only [List.length_append,Transfer.tag_size,len,xorBytes,List.length_zipWith,
      ticketText_length] at l
    have w : (word 11).length = 4 := rfl
    have top : (chunk.take 1024).length ≤ 1024 := by rw [List.length_take]; omega
    omega
  have eq := (ticketText_length old new).trans cut.symm
  have size : (xorBytes (ticketText old new) (chunk.take 1024)).length = 1024 := by
    rw [xor_length _ _ eq,ticketText_length]
  have text : xorBytes ((ticket.drop 4).take 1024) (chunk.take 1024) = ticketText old new := by
    have d : (ticket.drop 4).take 1024 = xorBytes (ticketText old new) (chunk.take 1024) := by
      rw [form,List.append_assoc,List.drop_append_of_le_length (by decide)]
      show ([] ++ _ : Bytes).take 1024 = _
      rw [List.nil_append,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
    rw [d,Transfer.comm,xor_cancel _ _ eq]
  dsimp only
  rw [text,namesOf_text]
  exact ⟨rfl,ticketTest_text old new⟩

/-- Deleting one row leaves the others. -/
theorem value_without_ne (t : Table) {a b : Nat} (h : b ≠ a) :
    Sql.value (Sql.without t a) b = Sql.value t b := by
  unfold Sql.value Sql.without dictGet dictPop
  induction t with
  | nil => rfl
  | cons x t ih =>
    by_cases e : x.1 = a
    · have n : x.1 ≠ b := fun k => h (k.symm.trans e)
      simp only [List.filter_cons,e,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false,ih,
        List.find?_cons]
      rw [e] at n
      simp [n]
    · simp only [List.filter_cons,ne_eq,e,not_false_eq_true,decide_true,ite_true,List.find?_cons]
      by_cases f : x.1 = b
      · simp [f]
      · simp only [f,decide_false]
        exact ih

/-- Any run satisfies the trivial condition. -/
theorem sat_true {α : Type} (m : M α) (w : World) : Sat m w (fun _ _ => True) Any := by
  intro e
  rcases m e w with ⟨_ | _ | _,_,_⟩ <;> trivial

/-- **Why `take_over` refuses, with the functions of profile 6.** In the world `w` the files of `r`
hold `s`, the handle agrees with it and is Bob's (so that the other side is Alice), and `ticket` has the length that `parse_frame`
accepts. When the checking transaction answers "refused", then the carrier is not 11, or the
carrying chunk is not there, or the frame is not the ticket of this session under that chunk, or
one of the chunks 8, 9 and 10 is not there. The test of the ticket text is never the reason. -/
theorem takeover_refused {w : World} {r : Ref} {s : Store} (hs : w.store r = some s)
    (co : Coherent (w.handle r) s.role s.dev) (ro : (w.handle r).role = .bob) (ticket : Bytes)
    (carrier : Nat) (len : ticket.length = 1044) :
    Sat (takeoverBody _root_.profile6 r .alice ticket 3 carrier (ticket.drop 4)) w
      (fun a _ => a = .inl ⟨.refused,[]⟩ → carrier ≠ 11 ∨ Sql.value s.dev.chunks 11 = none ∨
        (∃ c, Sql.value s.dev.chunks 11 = some c ∧ ticket ≠ Spec.ticket _root_.profile6 s.dev c) ∨
        ∃ i ∈ [8,9,10], Sql.value s.dev.chunks i = none) Any := by
  unfold takeoverBody
  refine sat_ite (fun c => ?_) fun c11 => ?_
  · refine (sat_true _ _).mono (fun _ _ _ _ => .inl ?_) fun _ h => h
    simpa using c
  have c11 : carrier = 11 := by simpa using c11
  subst c11
  refine sat_ite (fun c => absurd c (by decide)) fun _ => ?_
  refine sat_bind ((gives_takeChunk hs 11 .ticket).mono ?_ fun _ h => h)
  rintro chunk v1 ⟨d,ev1,_,_,ex,d1,d2⟩
  have h1 : v1.store r = some {s with dev := d} := by rw [ev1]; simp
  have hh1 : v1.handle = w.handle := by rw [ev1]; rfl
  cases chunk with
  | none => exact (sat_true _ _).mono (fun _ _ _ _ => .inr (.inl ex.symm)) fun _ h => h
  | some c =>
  have v11 := ex.symm
  have d1 := d1 (by simp)
  unfold Endpoint.successor nextLabel
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  refine sat_ite (fun _ => sat_raise trivial) fun more => ?_
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise trivial))
  refine sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_)))
  dsimp only
  refine sat_ite (fun other => ?_) fun same => ?_
  · refine (sat_true _ _).mono (fun _ _ _ _ => .inr (.inr (.inl ⟨c,v11,fun e => ?_⟩))) fun _ h => h
    rw [hh1,co.dataKey,co.label] at other
    simp only [Spec.ticket] at e
    simp [e] at other
  have same : _root_.profile6.ticket .alice (v1.handle r).dataKey (v1.handle r).label
      ((v1.handle r).label + 1) [8,9,10] 11 c = ticket := by simpa using same
  obtain ⟨names,test⟩ := ticket_accepted _ _ _ _ _ len same
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  refine sat_ite (fun _ => sat_raise trivial) fun _ => ?_
  refine sat_bind (sat_attr _ _ (sat_ite (fun _ => sat_pure _ ?_) fun _ => sat_raise trivial))
  change Sat (do
    let t ← (do let old ← attr r Handle.label; let me ← attr r Handle.role
                ticketTest me .alice old ((v1.handle r).label + 1) 3 (namesOf (xorBytes ((ticket.drop 4).take 1024)
                  (c.take 1024))) (xorBytes ((ticket.drop 4).take 1024) (c.take 1024)))
    _) v1 _ Any
  refine sat_bind (sat_bind (sat_attr _ _ (sat_bind (sat_attr _ _ ?_))))
  have role : (v1.handle r).role = .bob := by rw [hh1]; exact ro
  rw [role,test]
  refine sat_pure _ (sat_ite (fun h => absurd h (by decide)) fun _ => ?_)
  refine sat_ite (fun h => absurd names (by simpa [namesOf] using h)) fun _ => ?_
  unfold namesOf at names
  rw [names]
  refine sat_bind ?_
  unfold mapEach mapEach mapEach mapEach
  have chunkAt : ∀ i, Sat (Sql.chunk r i) v1 (fun x v => v = v1 ∧ x = Sql.value d.chunks i) Any :=
    fun i => ask_at _ h1 ⟨rfl,rfl⟩ trivial
  refine sat_bind ((chunkAt 8).mono ?_ fun _ h => h)
  rintro x8 _ ⟨rfl,e8⟩
  refine sat_bind (sat_bind ((chunkAt 9).mono ?_ fun _ h => h))
  rintro x9 v ⟨ev,e9⟩
  subst ev
  refine sat_bind (sat_bind ((chunkAt 10).mono ?_ fun _ h => h))
  rintro x10 v' ⟨ev,e10⟩
  subst ev
  refine sat_bind (sat_pure _ (sat_pure _ (sat_pure _ (sat_pure _ ?_))))
  refine sat_ite (fun gone => ?_) fun _ => ?_
  · refine (sat_true _ _).mono (fun _ _ _ _ => .inr (.inr (.inr ?_))) fun _ h => h
    have back : ∀ i ∈ [8,9,10], Sql.value d.chunks i = none → Sql.value s.dev.chunks i = none := by
      intro i hi h
      have ne : i ≠ 11 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        omega
      rwa [d1,value_without_ne _ ne] at h
    simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,
      Option.isNone_iff_eq_none] at gone
    rcases gone with g | g | g
    · exact ⟨8,by simp,back 8 (by simp) (e8.symm.trans g)⟩
    · exact ⟨9,by simp,back 9 (by simp) (e9.symm.trans g)⟩
    · exact ⟨10,by simp,back 10 (by simp) (e10.symm.trans g)⟩
  · refine sat_bind ((sat_true _ _).mono (fun _ _ _ => ?_) fun _ h => h)
    refine sat_bind ((sat_true _ _).mono (fun _ _ _ => ?_) fun _ h => h)
    refine sat_bind ((sat_true _ _).mono (fun _ _ _ => ?_) fun _ h => h)
    exact sat_pure _ fun h => by cases h

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
