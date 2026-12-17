import ControlBytes

set_option autoImplicit false
namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Lifetime.Transition.Stream
open Direct (adapt showView paint credit put)
variable {X : Type}

/-- One name space per epoch. All values below the first application ID stay private. -/
def exposeEntry (j : Nat) (e : Entry d w) := if j < 12 then put 0 e else e

def shield : {b : Cache d w} → {n : Nat} → Net d w m label b n → Net d w m label b n
  | _, _, .done => .done
  | _, _, .step j a next => .step j a fun u e => shield (next u (exposeEntry j e))

def revise (j : Nat) (x : Chunk d w) (e : Entry d w) :=
  if j < 12 then put x e else e

def rekey : {b : Cache d w} → {n : Nat} → Net d w m label b n →
    (Nat → Chunk d w) → Book d w → Book d w
  | _, _, .done, _, ys => ys
  | _, _, .step _ _ _, _, [] => []
  | _, _, .step j a next, f, (u,e)::ys =>
    (u,revise j (f 0) e) :: (if a.own then
      rekey (next u (exposeEntry j e)) (fun i => f (i+1)) ys
    else rekey (next 0 (exposeEntry j e)) (fun i => f (i+1)) ys)

theorem expose_revise (j : Nat) (x : Chunk d w) (e : Entry d w) :
    exposeEntry j (revise j x e) = exposeEntry j e := by
  by_cases h : j < 12 <;> cases e <;> simp [exposeEntry,revise,put,h]

theorem rekey_twice (P : Net d w m label start r) (f g : Nat → Chunk d w) (ys : Book d w) :
    rekey P f (rekey P g ys) = rekey P f ys := by
  induction P generalizing f g ys with
  | done => rfl
  | step j a next ih =>
    cases ys with
    | nil => rfl
    | cons z ys =>
      obtain ⟨u,e⟩ := z
      have h : revise j (f 0) (revise j (g 0) e) = revise j (f 0) e := by
        by_cases t : j < 12 <;> cases e <;> simp [revise,t,put]
      cases own : a.own <;> simp only [rekey,own,ite_true,Bool.false_eq_true,ite_false,expose_revise,h,ih]

theorem rekey_log (P : Net d w m label start r) (f : Nat → Chunk d w) (ys : Book d w) :
    logOf (shield P) (rekey P f ys) = logOf (shield P) ys := by
  induction P generalizing f ys with
  | done => rfl
  | step j a next ih =>
    cases ys with
    | nil => rfl
    | cons z ys =>
      obtain ⟨u,e⟩ := z
      have h : reply (revise j (f 0) e) = reply e := by
        unfold revise
        split
        · exact Direct.reply_put _ _
        · rfl
      cases own : a.own <;>
        simp only [rekey,shield,logOf,h,own,Bool.false_eq_true,ite_false,ite_true,
          expose_revise,ih]

/-- Replacing a hidden slot does not change any future choice. The second independent
tape is an averaging device. Its head can be exchanged with the first head precisely
when the continuation is insensitive to that head. -/
theorem head (j : Nat) (e : Entry d w) (F : Entry d w → Entry d w → Nat) :
    mass (words (8*d+8*w)) (fun x => mass (words (8*d+8*w)) fun y =>
      F (exposeEntry j (put x e)) (revise j y (put x e))) =
    mass (words (8*d+8*w)) (fun x => mass (words (8*d+8*w)) fun _ =>
      F (exposeEntry j (put x e)) (put x e)) := by
  by_cases h : j < 12
  · rw [mass_swap]
    cases e <;> simp [exposeEntry,revise,put,h]
  · simp [revise,h]

variable (H : Hash d w) (cfg : Config)
def trial (P : Net d w m label start r) (prev : List (Slot w)) (s : State w) (extra : Pool w)
    (xs : Tape (Raw d w) r) (F : Direct.Score d w) (again : Bool) :=
  mass (draws d w r) fun ys =>
    let f := offsets ys
    let z := transcript H cfg (compile (adapt (shield P) f) prev) s extra xs
    let b := paint f z.1
    mass (draws d w r) fun vs => F (if again then rekey P (offsets vs) b else b) z.2

theorem swap_head {T : Type} (ys : List T) (j : Nat) (e : Entry d w)
    (A B : Entry d w → Entry d w → T → Nat) (eq : ∀ u v, mass ys (A u v) = mass ys (B u v)) :
    mass (words (8*d+8*w)) (fun x => mass ys fun xs => mass (words (8*d+8*w)) fun y =>
      A (exposeEntry j (put x e)) (revise j y (put x e)) xs) =
    mass (words (8*d+8*w)) (fun x => mass ys fun xs => mass (words (8*d+8*w)) fun _ =>
      B (exposeEntry j (put x e)) (put x e) xs) := by
  simp only [mass_swap ys (words (8*d+8*w)), eq]
  exact head j e (fun u v => mass ys (B u v))

def drawOne (P : Net d w m label start r) (prev : List (Slot w)) (s : State w)
    (extra : Pool w) (xs : Tape (Raw d w) r) (F : Direct.Score d w) (again : Bool)
    (ys : Ledger.Coins d w r) :=
  let f := offsets ys
  let z := transcript H cfg (compile (adapt (shield P) f) prev) s extra xs
  let b := paint f z.1
  mass (draws d w r) fun vs => F (if again then rekey P (offsets vs) b else b) z.2

theorem move_head (j : Nat) (u : Pad w) (e : Entry d w)
    (next : Entry d w → Net d w m label start r) (prev : List (Slot w))
    (s : State w) (extra : Pool w) (xs : Tape (Raw d w) r) (F : Direct.Score d w)
    (ih : ∀ a G, trial H cfg (next a) prev s extra xs G true =
      trial H cfg (next a) prev s extra xs G false) :
    mass (words (8*d+8*w)) (fun x => mass (draws d w r) fun ys =>
      mass (words (8*d+8*w)) fun y => drawOne H cfg (next (exposeEntry j (put x e)))
        prev s extra xs (Direct.more F u (revise j y (put x e))) true ys) =
    mass (words (8*d+8*w)) (fun x => mass (draws d w r) fun ys =>
      mass (words (8*d+8*w)) fun _ => drawOne H cfg (next (exposeEntry j (put x e)))
        prev s extra xs (Direct.more F u (put x e)) false ys) :=
  swap_head _ j e
    (fun a b => drawOne H cfg (next a) prev s extra xs (Direct.more F u b) true)
    (fun a b => drawOne H cfg (next a) prev s extra xs (Direct.more F u b) false)
    (fun a b => ih a (Direct.more F u b))

theorem shuffle (P : Net d w m label start r) (prev : List (Slot w)) (s : State w)
    (extra : Pool w) (xs : Tape (Raw d w) r) (F : Direct.Score d w) :
    trial H cfg P prev s extra xs F true = trial H cfg P prev s extra xs F false := by
  induction P generalizing prev s extra F with
  | done => cases xs; rfl
  | @step b n j a next ih =>
    cases xs with
    | cons x xs =>
      simp only [trial,draws,mass_tapes,shield,adapt,compile,offsets]
      cases own : a.own with
      | true =>
        cases go : sendable cfg s.checks (names s.masks) (names extra) (ogate j prev) with
        | false =>
          simp only [ite_true,transcript,go,Bool.false_eq_true,ite_false,paint,rekey]
        | true =>
          cases hd : held s (ogate j prev) with
          | true =>
            let i := ogate j prev
            let u := tag H ((maskOf s.masks i).getD 0) x
            let z := Renewal.ideal i s.checks (spend s.masks i) (intact (Post.content (a.batch u)) u) x
            simp only [own,ite_true,transcript,go,hd,paint,rekey,offsets]
            exact move_head H cfg j u (record z.1) (next u) (prev ++ [stamp a u (reply (record z.1))])
              z.2 extra xs F (fun e G => ih u e _ _ _ xs G)
          | false =>
            let i := ogate j prev
            let u := tag H ((maskOf extra i).getD 0) x
            simp only [own,ite_true,transcript,go,hd,Bool.false_eq_true,ite_false,paint,rekey,offsets]
            exact move_head H cfg j u none (next u) (prev ++ [stamp a u none])
              (stall s) (spend extra i) xs F (fun e G => ih u e _ _ _ xs G)
      | false =>
        cases go : probable cfg s.checks (names s.masks) (names extra) j with
        | false =>
          simp only [ite_true,transcript,go,Bool.false_eq_true,ite_false,paint,rekey]
        | true =>
          cases hd : held s j with
          | true =>
            simp only [own,Bool.false_eq_true,ite_false,transcript,go,hd,ite_true,paint,rekey,offsets]
            exact move_head H cfg j 0 none (next 0) (prev ++ [stamp a 0 none])
              ⟨spend s.masks j,count s.checks⟩ ((j,(maskOf s.masks j).getD 0)::extra)
              xs F (fun e G => ih 0 e _ _ _ xs G)
          | false =>
            simp only [own,Bool.false_eq_true,ite_false,transcript,go,hd,ite_true,paint,rekey,offsets]
            exact move_head H cfg j 0 none (next 0) (prev ++ [stamp a 0 none])
              (stall s) extra xs F (fun e G => ih 0 e _ _ _ xs G)

end Lifetime.Transition.Stream
end Retry.Renewal.Onward
