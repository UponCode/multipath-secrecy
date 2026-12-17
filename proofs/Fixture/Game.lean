import Registry
set_option autoImplicit false

/-!
One honest send of the fixed plan through the game's byte receiver.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.HashBridge Counting
open WC (Tape tag)
open Retry.Receiver (maskOf ofBytes)

abbrev lab24 : Receiver.Bytes := [0,0,0,0,0,0,0,24]
abbrev cfg24 : Cfg := ⟨some 24,true⟩

theorem mask_map {w : Nat} (ms : Table) (g : Bytes → BitVec w) (j : Nat) :
    maskOf (ms.map fun z => (z.1,g z.2)) j = (Sql.value ms j).map g := by
  induction ms with
  | nil => rfl
  | cons z ms ih =>
    obtain ⟨k,b⟩ := z
    by_cases e : k = j
    · subst e; simp [maskOf,Sql.value,dictGet]
    · simp [maskOf,Sql.value,dictGet,e] at ih ⊢; exact ih

theorem xor_back_bv {n : Nat} (a b : BitVec n) : a ^^^ (b ^^^ a) = b := by
  rw [BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The cache index of a plan is a type index only: a cast between equal indices does not
change what the byte receiver computes. -/
theorem cast_run {n : Nat} {b b' : Returns.Cache 1024 16} (e : b = b')
    (h : Net 1024 16 1 lab24 b n = Net 1024 16 1 lab24 b' n) (P : Net 1024 16 1 lab24 b' n)
    (prev : List (Post.Slot 16)) (store : MS) (d : Device) (extra : MS) (xs : Lifetime.RawTape n) :
    runBytes cfg24 (shield (h.mpr P)) prev store d extra xs = runBytes cfg24 (shield P) prev store d extra xs := by
  subst e; rfl

/-- One honest send of the fixed plan through the game's byte receiver. -/
theorem run_one {n : Nat} (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31) (S : Live.Schedule n)
    (v : Draw) (ys : Post.SplitTape n) (prev : List (Post.Slot 16)) (store : MS) (d : Device)
    (xs : Lifetime.RawTape n) (key : Receiver.Bytes) (p : T)
    (hk : key.length = 1104) (rk : d.roundKey = octets key)
    (hp : maskOf store j = some p) (hm : Sql.value d.masks j = some (bytes 16 p))
    (hc : d.checks < 24)
    (hcount : (Returns.names (restore d).masks).count j = 1)
    (hfresh : fresh j prev = true) (hj : j < 16) :
    runBytes cfg24 (shield (launch (label := lab24) rfl (.step j lo hi (Post.echoAt j) (fun _ _ => S))
        (.cons (share v) ys))) prev store d [] (.cons (raw v) xs) =
      let u := tag (Post.wideHash key) p (raw v)
      let z := Spec.receive _root_.profile6 d j (bytes 1088 (raw v)) (bytes 16 u)
      let e := observed z
      let a := Live.send (label := lab24) rfl j lo hi (share v) (Post.echoAt j)
      let out := runBytes cfg24 (shield (launch (label := lab24) rfl S ys))
        (prev ++ [Post.privateRow a u (Ledger.reply e) (raw v)])
            (Post.stage store j (raw v) true) z.2 [] xs
      ((u,e) :: out.1,out.2) := by
  rw [launch,shield,runBytes]
  have og : ogate j prev = j := by simp [ogate,hfresh,hj]
  have send : sendable cfg24 (restore d).checks (Returns.names (restore d).masks)
      (Returns.names (w := 16) []) j = true := by
    simp only [sendable,Returns.names,List.map_nil,List.append_nil,hcount,Receiver.atLimit,
        decide_eq_true_eq]
    refine ⟨lo,hi,trivial,?_⟩
    simp only [restore]; exact decide_eq_false (by omega)
  simp only [og,send]
  have own : (Live.send (label := lab24) rfl j lo hi (share v) (Post.echoAt j)).own = true := rfl
  have gp : (maskOf store j).getD 0 = p := by rw [hp]; rfl
  have ue : ofBytes 128 (unbytes (_root_.profile6.roundTag d.roundKey (bytes 16 p) (bytes 1088 (raw v)))) =
      tag (Post.wideHash key) p (raw v) := sent key hk d rk p (raw v)
  have hold : held (restore d) j = true := by
    have e := mask_map d.masks (fun b => ofBytes 128 (unbytes b)) j
    simp only [held,restore,e,hm,Option.map_some,Option.isSome_some]
  simp only [own,ite_true,gp,ue,move_exact,hold]
  have hz : handle d j (honest v (tag (Post.wideHash key) p (raw v))) =
      Spec.receive _root_.profile6 d j (bytes 1088 (raw v)) (bytes 16 (tag (Post.wideHash key) p (raw v))) := by
    rw [handle,join_eq j hi]
    simp [honest,Receiver.firsts,Receiver.seconds,Multipath.combine,xor_back_bv]
  simp only [hz]
  rw [cast_run (by simp [Live.send,Post.outbound,Post.remaining,Post.Two.remaining,Post.pairBatch,
    Receiver.drop])]
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
