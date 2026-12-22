import BCRun.Loop
import BCRun.Gens2
import BCRun.Cells
import BCRun.Keep3
import BCRun.Raw.takeChunk
import BCRun.Raw.released

set_option autoImplicit false

/-! `core._local_batch`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Batch KeyId)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The text of an identifier. -/
def keyV (i : KeyId) : V := textV (idText (labelBytes i.1) i.2.1 i.2.2)

def localV (b : Batch) : V :=
  .obj (.inst .LocalBatch [.obj (.inst .LocalRequest [labelV b.label, nat b.generation, .tup (b.names.map nat)]),
    .tup (b.identifiers.map keyV), .tup (b.keys.map bytesV)])

def localBatch_sc : Scope := ⟨[n!"ep", n!"names", n!"keys", n!"name"], [n!"chunk"], [], localBatch_around.imports⟩

/-- `chunk[i:i+KEY_BYTES]` -/
def pieceAt (b : Bytes) (v : V) : V := match v with | .lit (.int i) => bytesV (Host.slice b i (i + 32)) | _ => noneV

theorem blocks_eq (b : Bytes) :
    ((List.range' 0 ((1024 - 0 + 32 - 1) / 32) 32).map nat).map (pieceAt b) = (Host.pieces b).map bytesV := by
  have : List.range' 0 ((1024 - 0 + 32 - 1) / 32) 32 = (List.range 32).map (32 * ·) := by decide
  rw [this, Host.pieces, List.map_map, List.map_map, List.map_map]; rfl

def localBatch_gen (C : Crypto) (k c : Nat) (b : Bytes) (s : St) (hc : c ≠ k)
    (h : s.cell c = some (.var (some (bytesV b)))) (ns : List Nat) :
    GenOf C .localBatch 0 [.obj (.ref c)] k s (ns.map nat) (pieceAt b) where
  tgt := .name n!"i"
  itr := (.call (.name n!"range") (.cons (.const (.int 0)) (.cons (.attr (.name n!"PILOT_6") n!"block") (.cons (.name n!"KEY_BYTES") .nil))) [] .nil)
  elt := localBatch_0_elt
  cx := localBatch_0_around
  c := localBatch_0_code
  same := localBatch_0_same
  code := rfl
  sc := ⟨[dot0, n!"i"], [], [n!"ep", n!"names", n!"keys", n!"name", n!"chunk"], localBatch_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0, n!"chunk"]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"i" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    have hL : L n!"chunk" = some (.obj (.ref c)) := ha _ (by decide)
    have hx : t.cell c = some (.var (some (bytesV b))) := by rw [hj c hc, h]
    simp only [bc, localBatch_0_elt, ht, hL, hx, pieceAt]

/-- Before the round for the first name of `xs`: `s`, `w` is the start of the function. `k` is 1 when the iterator has
given a name whose round is not over. -/
structure BatchInv (k : Nat) (r : Ref) (a : Adr) (n : Nat) (s : St) (w : World) (names : List Nat)
    (acc : List Bytes) (xs : List Nat) (L : PyBC.Env Obj) (s1 : St) (w1 : World) : Prop where
  live : s1.mode = .live
  ep : L n!"ep" = some (.obj (.ref a.obj))
  namesVar : L n!"names" = some (.tup (names.map nat))
  keys : L n!"keys" = some (.obj (.ref (s.next + 1)))
  chunk : L n!"chunk" = some (.obj (.ref s.next))
  chunkCell : ∃ v, s1.cell s.next = some (.var v)
  keysCell : s1.cell (s.next + 1) = some (.list (acc.map bytesV))
  iter : s1.cell (s.next + 1 + 1) = some (.iter (xs.map nat))
  next : s.next + 3 ≤ s1.next
  post : Post r a n s w s1 w1
  count : acc.length + 32 * (xs.length + k) = 32 * names.length
  room : Room r (32 * names.length) w1
  tally : ∀ k, Tally r k w → Tally r k w1

theorem ids_eq (l : Nat) (names : List Nat) : idTexts (labelBytes l) names = (Host.keyIds l names).map keyV := by
  simp [idTexts, Host.keyIds, keyV, List.map_flatMap, Function.comp_def]

theorem pieces_length (b : Bytes) : (Host.pieces b).length = 32 := by simp [Host.pieces]

theorem raw_localBatch (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (names : List Nat) (hr : Room r (32 * names.length) w) (hn : names ≠ []) :
    Ends q s.txns (Host.localBatch r names) w (supply s.env)
      (fun x v s' w' => v = localV x ∧ (∀ k, Tally r k w → Tally r (k + 32 * names.length) w') ∧ Post r a n s w s' w')
      (fun s' w' => Post r a n s w s' w')
      (call C (d + 2) .localBatch none y [.obj (.ref a.obj), .tup (names.map nat)] [] s) := by
  obtain ⟨m, hm⟩ : ∃ m, names.length < m := ⟨_, Nat.lt_succ_self _⟩
  refine of_tree_shared localBatch_same C (d + 1) .localBatch none rfl y _ _ s localBatch_sc
    [n!"ep", n!"names"] false m rfl rfl (by rfl) rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [localBatch_src, Src.eval, localBatch_body, localBatch_0_gens, h, eo, ec, localBatch_sc]
  simp only [Host.localBatch, tr]
  afterLoop loop_each (enc := nat) (Inv := BatchInv 0 r a n s w names)
    (Mid := fun acc x xs L s1 w1 => BatchInv 1 r a n s w names acc xs L s1 w1)
    (E := fun _ s' w' => Post r a n s w s' w')
    (fun i => ⟨i.live, i.iter⟩) ?adv ?round names m [] _ _ w hm hq ?start
  case adv =>
    intro acc x xs L s1 w1 i
    exact ⟨i.live, i.ep, i.namesVar, i.keys, i.chunk, by simpa only [bc] using i.chunkCell, by simpa only [bc] using i.keysCell,
      by simp only [bc], i.next, i.post.setCell _ _ (by omega) (by simp [Adr.own]; omega), by have := i.count; simp at this ⊢; omega, i.room, i.tally⟩
  case start =>
    refine ⟨h, by simp only [bc], by simp only [bc], by simp only [bc], by simp only [bc], ⟨_, by simp only [bc]; rfl⟩, by simp only [bc],
      by simp only [bc], by simp only [bc]; omega, by posts f, by simp, hr, fun _ => id⟩
  case round =>
    intro acc x xs L1 s1 w1 q1 i
    obtain ⟨h1, i1, i2, i3, i4, ⟨z, i5⟩, i6, i7, i8, p1, i10, i11, i12⟩ := i
    onward p1, e1 f1 fs1
    splits
    · raises .raise, p1
    · calleeL raw_takeChunk q C d _ s1 w1 r a _ h1 q1 f1 e1 x .local
      intro v s2 b w2 h2 q2 ⟨hv, p2⟩ hrun
      subst v
      have i11 := (room_takeChunk r r _ x .local).run hrun i11
      have i12 := fun k t => (tally_takeChunk r k x .local).run hrun (i12 k t)
      have keep : ∀ j, s.next ≤ j → j < s.next + 3 → s2.cell j = s1.cell j := fun j h1 h2 =>
        p2.grow.cells j (by omega) (by simp [Adr.own]; omega)
      have i5 := (keep _ (by omega) (by omega)).trans i5
      have i6 := (keep _ (by omega) (by omega)).trans i6
      have i7 := (keep _ (by omega) (by omega)).trans i7
      have gn := p2.grow.next
      have p3 := p1.next e1 p2
      onward p3, e3 f3 fs3
      cases b with
      | none =>
        simp only [optV]
        go
        raises .raise, (p3.setCell _ _ (by omega) (by simp [Adr.own]; omega))
      | some b =>
        simp only [optV]
        splits
        · raises .raise, (p3.setCell _ _ (by omega) (by simp [Adr.own]; omega))
        have hc : ((s2.setCell s.next (.var (some (.lit (.bytes (encB b)))))).alloc
            (.iter (List.map nat (List.range' 0 ((1024 - 0 + 32 - 1) / 32) 32)))).cell s.next =
              some (.var (some (bytesV b))) := by simp only [bc]
        rw [collect_gen (localBatch_gen C s2.next s.next b _ (by omega) hc _) _ h2 (cell_new _ _)]
        simp only [bc, i6]
        returns (.pure _), ⟨rfl, ?_⟩
        refine ⟨h2, by simp only [bc, i1], by simp only [bc, i2], by simp only [bc, i3], by simp only [bc, i4],
          ⟨_, by simp only [bc]; rfl⟩, by simp only [bc]; rw [blocks_eq, List.map_append], by simp only [bc, i7],
          by simp only [bc]; omega, ?_, ?_, i11, i12⟩
        · have own : ∀ i, s.next ≤ i → i ∉ a.own := fun i hi => by simp [Adr.own]; omega
          exact (((p3.setCell _ _ (by omega) (own _ (by omega))).alloc _).setCell _ _ (by omega) (own _ (by omega))).setCell
            _ _ (by omega) (own _ (by omega))
        · rw [List.length_append, pieces_length]; omega
    · raises .raise, p1
  · intro x fl L1 s1 w1 h1 q1 ⟨hfl, i⟩
    subst fl
    obtain ⟨_, i1, i2, i3, i4, i5, i6, i7, i8, p1, i10, i11, i12⟩ := i
    onward p1, e1 f1 fs1
    have c1 : 1 ≤ names.length := List.length_pos_iff.mpr hn
    simp only [List.length_nil] at i10
    go
    calleeRun raw_released q C d _ s1 w1 r a _ h1 q1 f1 e1 x.length (fun z => by omega) (fun y hy => by have := i11 y hy; omega)
    intro v s2 _ w2 h2 q2 ⟨hv, p2⟩ hrun
    have i6 : s2.cell (s.next + 1) = some (.list (x.map bytesV)) :=
      (p2.grow.cells _ (by omega) (by simp [Adr.own]; omega)).trans i6
    have p3 := p1.next e1 p2
    onward p3, e3 f3 fs3
    go
    returns (.pure _), ⟨by simp only [localV, bc]; rw [ids_eq], fun k t => ?_, p3⟩
    have := released_run hrun (i12 k t)
    rwa [show x.length = 32 * names.length by omega] at this

end BCRun
