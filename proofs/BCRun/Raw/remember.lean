import BCRun.Mark
import BCRun.Lib2

set_option autoImplicit false

/-! `Endpoint._remember`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def remember_sc : Scope := ⟨[n!"self", n!"role", n!"label", n!"identifiers", n!"document", n!"digest", n!"new_store",
  n!"new_anchor"], [], [], Endpoint_remember_around.imports⟩

/-- The role in a record of a transition. -/
@[bc] def issuerV (b : Bool) : V := .lit (.str (if b then n!"issuer" else n!"taker"))

set_option hygiene false in
/-- The end: the intent is deleted and the session is closed. `b` is the role, `z` the store, `m` the change count. -/
local macro "recorded" b:term:max z:ident m:term:max : tactic => `(tactic| (
  go
  here s4 hs
  there w4 hw4
  obtain ⟨x4, k4, hc⟩ : ∃ x4, Stop q (supply s.env) 0 r a n s w s4 w4 ($m + 1) x4 ∧
      x4.dev.record = some ⟨$b, label, doc, p⟩ := by
    subst hs hw4
    exact ⟨{$z with dev := {Host.Store.dev $z with record := some ⟨$b, label, doc, p⟩}},
      ⟨m2, by assumption, by left, by posts f2.putStore, by val [], by val []⟩, rfl⟩
  clear hs hw4 ha
  leave
  resume k4
  try go
  op e5
  tr1 [fs2, hw2]
  go
  here s5 hs
  there w5 hw5
  obtain ⟨x5, k5, hd⟩ : ∃ x5, Stop q (supply s.env) 0 r a n s w s5 w5 ($m + 1 + x4.intent.toList.length) x5 ∧
      x5.dev.record = some ⟨$b, label, doc, p⟩ := by
    subst hs hw5
    refine ⟨{x4 with intent := none}, ⟨m2, by assumption, by left, ?_, by val [], by val []⟩, hc⟩
    rcases hz : x4.intent with _ | z
    · have hx : ({x4 with intent := none} : Host.Store) = x4 := by rw [← hz]
      posts f2.putStore
    · posts f2.putStore
  clear hs hw5 hc
  leave
  resume k5
  try go
  op e6
  tr1 [fs2, hw2]
  go
  returns (.pure _), ⟨rfl, by posts f2.putStore, x,
    {x5 with dev := {x5.dev with closed := true, record := some ⟨$b, label, doc, p⟩}}, rfl, hr, by val [], rfl⟩))

/-- `self._remember(role, label, identifiers, document, digest, new_store, new_anchor)`. The identifiers are the list in
the cell `j`; their joined text and the digest are not in the translation. The record was empty and is not any more. -/
theorem raw_remember (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (issuer : Bool) (label : Nat) (doc hashed : Bytes) (p : Ref) (j : Nat) (ids : List V) (text : Nat)
    (hj : j < s.next) (hjo : j ∉ a.own) (hc : s.cell j = some (.list ids))
    (ht : joinV true n!" " ids = some (.lit (.str text))) (hl : label < 18446744073709551616) :
    Ends q s.txns (Host.Endpoint.remember r issuer label doc p) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w' ∧ ∃ x x', s.world.store r = some x ∧ x.dev.record = none ∧
        s'.world.store r = some x' ∧ x'.dev.record = some ⟨issuer, label, doc, p⟩)
      (fun s' w' => Fell r a n s w s' w')
      (call C (d + 1) .Endpoint_remember none y [.obj (.ref a.obj), issuerV issuer, labelV label, .obj (.ref j), bytesV doc,
        .obj (.digest hashed true), .obj (.path (.store p false)), .obj (.path (.anchor p false))] [] s) := by
  refine of_tree Endpoint_remember_same C d .Endpoint_remember none rfl y _ _ s remember_sc
    [n!"self", n!"role", n!"label", n!"identifiers", n!"document", n!"digest", n!"new_store", n!"new_anchor"]
    false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or] at hjo
  obtain ⟨i1, i2, i3⟩ := hjo
  have := n1.symm
  have := n2.symm
  have := n3.symm
  have fs := f.store
  ev [Endpoint_remember_src, Src.eval, Endpoint_remember_body, h, eo, ec]
  simp only [Host.Endpoint.remember, tr]
  op e1
  rcases hw : s.world.store r with _ | x
  · go
    raises (.bind_raised (.fails (by val [fs, hw]))), (by posts f)
  go
  op e2
  tr1 [fs, hw]
  go
  here s2 hs
  there w2 hw2
  obtain ⟨x2, k2, ha⟩ : ∃ x2, Stop q (supply s.env) 0 r a n s w s2 w2 (n + x.dev.recovery.length) x2 ∧
      x2.dev.record = x.dev.record := by
    subst hs hw2
    refine ⟨{x with dev := {x.dev with recovery := []}}, ⟨h, by assumption, by left, ?_, by val [], by val []⟩, rfl⟩
    rcases Nat.eq_zero_or_pos x.dev.recovery.length with hz | hz
    · have hx : ({x with dev := {x.dev with recovery := []}} : Host.Store) = x := by
        have := List.eq_nil_of_length_eq_zero hz
        rw [← this]
      posts f.putStore
    · posts f.putStore
  clear hs hw2 eo ec ep hp e0 l1 l2 l3 hc
  resume k2
  try go
  op e3
  rcases hr : x.dev.record with _ | z <;> rw [hr] at ha
  rotate_left
  · cases issuer <;>
    · go
      raises (.bind_raised (.fails (by val [fs2, hw2, ha]))), (by posts f2)
  tr1 [fs2, hw2, ha]
  cases issuer
  · recorded false x2 (n + x.dev.recovery.length)
  · recorded true x2 (n + x.dev.recovery.length)

end BCRun
