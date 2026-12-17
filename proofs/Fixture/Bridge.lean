import Fixture.GameEpoch
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.HashBridge Counting
open WC (Tape tag)
open Retry.Receiver (maskOf ofBytes)

/-! The host's bytes of one honest send, written as the game writes them. -/

theorem layout_bytes (v : Draw) :
    bytes 2192 v = bytes 1088 (raw v) ++
      (bytes 1088 (Post.openShare (share v)).1 ++ bytes 16 (Post.openShare (share v)).2) := by
  rw [split_bytes 1088 1104 (g := 8704) (w := 8832) v rfl rfl]
  exact congrArg (List.append (bytes 1088 (raw v)))
    (split_bytes 1088 16 (g := 8704) (w := 128) (share v) rfl rfl)

theorem raw_take (v : Draw) : (bytes 2192 v).take 1088 = bytes 1088 (raw v) := by
  rw [layout_bytes]; exact take_first _ _ (bytes_len _ _)

theorem raw_slice (v : Draw) : slice (bytes 2192 v) 0 1088 = bytes 1088 (raw v) := by
  simp only [slice,List.drop_zero,Nat.sub_zero]; exact raw_take v

theorem host_frame (key pad : Bytes) (n : Nat) (v : Draw) :
    (Spec.frames _root_.profile6 key pad n (bytes 2192 v)).1 = HashBridge.frame n 0 (Post.openShare (share v)) := by
  rw [layout_bytes,
      Host.Transfer.layout _ _ _ _ _ _ _ (bytes_len _ _) (bytes_len _ _) (bytes_len _ _),
      HashBridge.frame_eq]

theorem host_answer (n : Nat) (v : Draw) :
    word n ++ (Spec.cut (slice (bytes 2192 v) 0 1088)).ack =
      octets (unbytes (word n ++ (Spec.cut (bytes 1088 (raw v))).ack)) := by
  rw [raw_slice]
  simp [unbytes,octets,Function.comp_def]

theorem host_chunk (v : Draw) :
    (Spec.cut (slice (bytes 2192 v) 0 1088)).chunk = bytes 1040 (blk (raw v)) := by
  rw [raw_slice]
  exact (Execution.encode_back _ _ _ (by simp [Spec.cut,slice,bytes_len]) rfl).symm

theorem blk_val (v : Draw) : blk (raw v) = Fixture.valBlock (bytes 2192 v) := by
  simp only [blk,Fixture.valBlock,Fixture.mat]
  rw [raw_take]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
