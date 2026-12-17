import Fixture.GameRun
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.HashBridge Counting
open WC (Tape tag)
open Retry.Receiver (maskOf ofBytes)

/-! The other recursions over the fixed plan, one honest send at a time. -/

theorem cast_logOf {n : Nat} {b b' : Returns.Cache 1024 16} (e : b = b')
    (h : Net 1024 16 1 lab24 b n = Net 1024 16 1 lab24 b' n) (P : Net 1024 16 1 lab24 b' n)
    (book : Ledger.Book 1024 16) :
    logOf (shield (h.mpr P)) book = logOf (shield P) book := by
  subst e; rfl

theorem cast_rekey {n : Nat} {b b' : Returns.Cache 1024 16} (e : b = b')
    (h : Net 1024 16 1 lab24 b n = Net 1024 16 1 lab24 b' n) (P : Net 1024 16 1 lab24 b' n)
    (f : Nat → Ledger.Chunk 1024 16) (book : Ledger.Book 1024 16) :
    rekey (h.mpr P) f book = rekey P f book := by
  subst e; rfl

theorem cast_collect {n : Nat} {b b' : Returns.Cache 1024 16} (e : b = b')
    (h : Net 1024 16 1 lab24 b n = Net 1024 16 1 lab24 b' n) (P : Net 1024 16 1 lab24 b' n)
    (book : Ledger.Book 1024 16) (bs : List Bool) :
    collect (h.mpr P) book bs = collect P book bs := by
  subst e; rfl

theorem remaining_send (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31) (y : BitVec 8832) (u : T) :
    Post.remaining ((Live.send (label := lab24) rfl j lo hi y (Post.echoAt j)).batch u) = [] := by
  simp [Live.send,Post.outbound,Post.remaining,Post.Two.remaining,Post.pairBatch,Receiver.drop]

theorem logOf_one {n : Nat} (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31) (S : Live.Schedule n)
    (y : BitVec 8832) (ys : Post.SplitTape n) (u : T) (e : Ledger.Entry 1024 16)
        (book : Ledger.Book 1024 16) :
    logOf (shield (launch (label := lab24) rfl (.step j lo hi (Post.echoAt j) (fun _ _ => S)) (.cons y ys)))
        ((u,e)::book) =
      Post.stamp (Live.send (label := lab24) rfl j lo hi y (Post.echoAt j)) u (Ledger.reply e) ::
        logOf (shield (launch (label := lab24) rfl S ys)) book := by
  rw [launch,shield,logOf]
  simp only [show (Live.send (label := lab24) rfl j lo hi y (Post.echoAt j)).own = true from rfl,ite_true]
  rw [cast_logOf (remaining_send j lo hi y u)]

theorem rekey_one {n : Nat} (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31) (S : Live.Schedule n)
    (y : BitVec 8832) (ys : Post.SplitTape n) (f : Nat → Ledger.Chunk 1024 16) (u : T)
    (e : Ledger.Entry 1024 16) (book : Ledger.Book 1024 16) :
    rekey (launch (label := lab24) rfl (.step j lo hi (Post.echoAt j) (fun _ _ => S)) (.cons y ys)) f ((u,e)::book) =
      (u,revise j (f 0) e) :: rekey (launch (label := lab24) rfl S ys) (fun i => f (i+1)) book := by
  rw [launch,rekey]
  simp only [show (Live.send (label := lab24) rfl j lo hi y (Post.echoAt j)).own = true from rfl,ite_true]
  rw [cast_rekey (remaining_send j lo hi y u)]

theorem collect_one {n : Nat} (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31) (S : Live.Schedule n)
    (y : BitVec 8832) (ys : Post.SplitTape n) (u : T) (e : Ledger.Entry 1024 16)
        (book : Ledger.Book 1024 16)
    (b : Bool) (bs : List Bool) :
    collect (launch (label := lab24) rfl (.step j lo hi (Post.echoAt j) (fun _ _ => S)) (.cons y ys)) ((u,e)::book)
        (b::bs) =
      (if b && decide (j < 12) && e.isSome then (e.map Prod.snd).getD 0 ::
        collect (launch (label := lab24) rfl S ys) book bs
      else collect (launch (label := lab24) rfl S ys) book bs) := by
  rw [launch,collect]
  simp only [show (Live.send (label := lab24) rfl j lo hi y (Post.echoAt j)).own = true from rfl,ite_true]
  rw [cast_collect (remaining_send j lo hi y u)]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
