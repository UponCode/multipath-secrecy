import Fixture.Game
set_option autoImplicit false

/-!
The receiver of the game on an honest set: acceptance, the recorded entry and the state after.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.HashBridge Counting
open WC (Tape tag)
open Retry.Receiver (maskOf ofBytes)

/-- The receiver accepts an honest set: its tag is the tag of the stored root mask. -/
theorem accept (d : Device) (j : Nat) (r : HashBridge.R) (key : Receiver.Bytes) (p : T)
    (hk : key.length = 1104) (rk : d.roundKey = octets key) (hf : d.floor < j)
    (hm : Sql.value d.masks j = some (bytes 16 p)) :
    Spec.receive _root_.profile6 d j (bytes 1088 r) (bytes 16 (tag (Post.wideHash key) p r)) =
      (some (word j ++ (Spec.cut (bytes 1088 r)).ack),
        {Spec.grant {d with checks := d.checks + 1, masks := Sql.without d.masks j} j (Spec.cut (bytes 1088 r)) with
          floor := j, recovery := if j < 12 then (j,word j ++ (Spec.cut (bytes 1088 r)).ack,[])::d.recovery
            else d.recovery}) := by
  have t := tag_bytes key hk p r
  rw [← rk] at t
  simp only [Spec.receive,Nat.not_le.mpr hf,ite_false,hm,t,ite_true]

/-- The entry the game records for an accepted honest set. -/
def entryOf (j : Nat) (r : HashBridge.R) : Ledger.Entry 1024 16 :=
  some (unbytes (word j ++ (Spec.cut (bytes 1088 r)).ack),
      ofBytes 8320 (unbytes (Spec.cut (bytes 1088 r)).chunk))

theorem observed_accept (d : Device) (j : Nat) (r : HashBridge.R) (key : Receiver.Bytes) (p : T)
    (hk : key.length = 1104) (rk : d.roundKey = octets key) (hf : d.floor < j)
    (hm : Sql.value d.masks j = some (bytes 16 p)) :
    observed (Spec.receive _root_.profile6 d j (bytes 1088 r) (bytes 16 (tag (Post.wideHash key) p r))) =
      entryOf j r := by
  rw [accept d j r key p hk rk hf hm]
  rfl

/-- The receiver after accepting an honest set under name j. -/
def nextDev (d : Device) (j : Nat) (r : HashBridge.R) : Device :=
  {Spec.grant {d with checks := d.checks + 1, masks := Sql.without d.masks j} j (Spec.cut (bytes 1088 r)) with
    floor := j, recovery := if j < 12 then (j,word j ++ (Spec.cut (bytes 1088 r)).ack,[])::d.recovery
      else d.recovery}

/-- The sender's private row of an honest send. -/
def rowOf (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31) (v : Draw) (key : Receiver.Bytes)
    (p : T) : Post.Slot 16 :=
  Post.privateRow (Live.send (label := lab24) rfl j lo hi (share v) (Post.echoAt j))
    (tag (Post.wideHash key) p (raw v)) (Ledger.reply (entryOf j (raw v))) (raw v)

theorem run_acc {n : Nat} (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31) (S : Live.Schedule n)
    (v : Draw) (ys : Post.SplitTape n) (prev : List (Post.Slot 16)) (store : MS) (d : Device)
    (xs : Lifetime.RawTape n) (key : Receiver.Bytes) (p : T)
    (hk : key.length = 1104) (rk : d.roundKey = octets key)
    (hp : maskOf store j = some p) (hm : Sql.value d.masks j = some (bytes 16 p))
    (hc : d.checks < 24) (hf : d.floor < j)
    (hcount : (Returns.names (restore d).masks).count j = 1)
    (hfresh : fresh j prev = true) (hj : j < 16) :
    runBytes cfg24 (shield (launch (label := lab24) rfl (.step j lo hi (Post.echoAt j) (fun _ _ => S))
        (.cons (share v) ys))) prev store d [] (.cons (raw v) xs) =
      ((tag (Post.wideHash key) p (raw v),entryOf j (raw v)) ::
        (runBytes cfg24 (shield (launch (label := lab24) rfl S ys)) (prev ++ [rowOf j lo hi v key p])
          (Post.stage store j (raw v) true) (nextDev d j (raw v)) [] xs).1,
       (runBytes cfg24 (shield (launch (label := lab24) rfl S ys)) (prev ++ [rowOf j lo hi v key p])
          (Post.stage store j (raw v) true) (nextDev d j (raw v)) [] xs).2) := by
  rw [run_one j lo hi S v ys prev store d xs key p hk rk hp hm hc hcount hfresh hj]
  have a := accept d j (raw v) key p hk rk hf hm
  simp only [a]
  rfl

set_option maxHeartbeats 4000000 in
theorem run_six (dk key : Receiver.Bytes) (hk : key.length = 1104) (m0 m1 m2 m3 m4 m5 m6 m7 : T)
    (v0 v1 v2 v3 v4 v5 : Draw) :
    let pool : MS := [(8,m0),(9,m1),(10,m2),(11,m3),(12,m4),(13,m5),(14,m6),(15,m7)]
    (runBytes cfg24 (shield (launch (label := lab24) rfl Fixture.schedule
        (.cons (share v0) (.cons (share v1) (.cons (share v2) (.cons (share v3) (.cons (share v4)
          (.cons (share v5) .nil)))))))) [] pool (startDevice (dk,key,pool)) []
        (.cons (raw v0) (.cons (raw v1) (.cons (raw v2) (.cons (raw v3) (.cons (raw v4)
          (.cons (raw v5) .nil))))))).1 =
      [(tag (Post.wideHash key) m0 (raw v0),entryOf 8 (raw v0)),
       (tag (Post.wideHash key) m1 (raw v1),entryOf 9 (raw v1)),
       (tag (Post.wideHash key) m2 (raw v2),entryOf 10 (raw v2)),
       (tag (Post.wideHash key) m3 (raw v3),entryOf 11 (raw v3)),
       (tag (Post.wideHash key) m4 (raw v4),entryOf 12 (raw v4)),
       (tag (Post.wideHash key) m5 (raw v5),entryOf 13 (raw v5))] := by
  intro pool
  rw [Fixture.schedule]
  rw [run_acc 8 (by decide) (by decide) _ v0 _ _ _ _ _ key m0 hk ?r0 ?p0 ?m0 ?c0 ?f0 ?n0 ?h0 (by decide)]
  rw [run_acc 9 (by decide) (by decide) _ v1 _ _ _ _ _ key m1 hk ?r1 ?p1 ?m1 ?c1 ?f1 ?n1 ?h1 (by decide)]
  rw [run_acc 10 (by decide) (by decide) _ v2 _ _ _ _ _ key m2 hk ?r2 ?p2 ?m2 ?c2 ?f2 ?n2 ?h2 (by decide)]
  rw [run_acc 11 (by decide) (by decide) _ v3 _ _ _ _ _ key m3 hk ?r3 ?p3 ?m3 ?c3 ?f3 ?n3 ?h3 (by decide)]
  rw [run_acc 12 (by decide) (by decide) _ v4 _ _ _ _ _ key m4 hk ?r4 ?p4 ?m4 ?c4 ?f4 ?n4 ?h4 (by decide)]
  rw [run_acc 13 (by decide) (by decide) _ v5 _ _ _ _ _ key m5 hk ?r5 ?p5 ?m5 ?c5 ?f5 ?n5 ?h5 (by decide)]
  rfl
  all_goals simp [pool,startDevice,nextDev,Spec.grant,Post.stage,Returns.revise,Receiver.spend,
      maskOf,Sql.value,
    dictGet,Sql.without,dictPop,masks,restore,Returns.names,fresh,rowOf,Post.privateRow,Post.stamp,Live.send,
    Post.outbound,Post.publicTag,New.blank]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
