import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- A `with Core(...)` block followed by a continuation, on both sides: the bodies agree through
`g`, and so do the continuations. -/
theorem coreBlock_bind_congr {α β γ : Type} (r : Ref) (x : M α) (y : M β) (g : β → α)
    (k : α → M γ) (k' : β → M γ) (h : x = g <$> y) (hk : ∀ b, k (g b) = k' b) :
    (coreBlock r x >>= k) = (coreBlock r y >>= k') := by
  unfold coreBlock
  rw [h, ← map_cleanup]
  simp only [bind_assoc, bind_map_left, pure_bind, hk]

/-- The same for a block whose result is mapped. -/
theorem coreBlock_map_congr {α β : Type} (r : Ref) (x : M α) (y : M β) (g : β → α)
    (h : x = g <$> y) : coreBlock r x = g <$> coreBlock r y := by
  unfold coreBlock
  rw [h, ← map_cleanup]
  simp only [map_bind, bind_map_left, map_pure]

/-- The two nested `with Core(...)` blocks of `provision_pair`: on both sides the constructor, then
`coreBlock`; the dump binds the handles to the constants, the translation to the block variables,
which are the same. -/
theorem coreBlock2_bind {γ : Type} (A B : Ref) (label : Nat) (G : Nat × Nat → Nat × Nat → Out)
    (K : Out → M γ) (K' : (Nat × Nat) × (Nat × Nat) → M γ) (hk : ∀ p m, K (G p m) = K' (p, m)) :
    (do Core.open A 0
        let o ← coreBlock A (do
          Core.open B 0
          coreBlock B (do
            let p ← identities A B label 0
            (fun m => G p m) <$> marksOf A B))
        K o) =
    (do Core.open A 0
        let o ← coreBlock A (do
          Core.open B 0
          coreBlock B (do
            let pins ← identities A B label 0
            Prod.mk pins <$> marksOf A B))
        K' o) := by
  apply bind_ext; intro _
  refine coreBlock_bind_congr A _ _ (fun q => G q.1 q.2) K K' ?_ (fun q => hk q.1 q.2)
  simp only [map_bind]
  apply bind_ext; intro _
  refine coreBlock_map_congr B _ _ _ ?_
  simp [map_bind,Functor.map_map]

variable [Stop] in
set_option maxHeartbeats 4000000 in
/-- `provision_pair` as Python runs it equals the translation `provisionPair`, for a label range of
at least one label (`reserve`). The calls of `create` and the constructors of the two
`with Core(...)` blocks run as Python; `__exit__` closes the handle (`coreBlock`). The call of
`site_ledger.witness` is specified for the given registry path, with the default `owner=None`,
which is the owner 0 of the translation (`OwnerId`). -/
theorem provisionPair_sem (C : Crypto) (meth : Methods) (gens : Gens) (root registry : Val) (client : Nat)
    (purpose : Nat) (label : Nat) (limit : Nat) (starts : Nat) (sessions : Nat)
    (hpos : 1 ≤ label + sessions)
    (hc_identities : ∀ (x0 : Ref) (x1 : Ref) (x2 : Nat) (x3 : Nat),
      meth "identities" [enc x0, enc x1, enc x2, enc x3] = enc <$> identities x0 x1 x2 x3)
    (hc_marksOf : ∀ (x0 : Ref) (x1 : Ref), meth "marksOf" [enc x0, enc x1] = enc <$> marksOf x0 x1)
    (hc_create : ∀ (store : Ref) (role : Role) (seed : Bytes)
      (session limit rotationStarts sessionCap : Nat),
      meth "create" [enc store, .obj .other, enc role, enc seed, enc session, enc limit,
        enc rotationStarts, enc sessionCap, .bool true, .bool true] =
      enc <$> create store role seed session limit rotationStarts sessionCap)
    (hc_coreOpen : ∀ (store anchor : Val) (s : Ref) (m : Nat),
      meth "Core.open" [enc s, store, anchor, enc m] = enc <$> Core.open s m)
    (hc_reserve : ∀ (path : Val) (x0 : Nat) (x1 : Nat) (x2 : Nat), 1 ≤ x1 + x2 →
      meth "reserve" [path, enc x0, enc x1, enc x2] = enc <$> reserve x0 x1 x2)
    (hc_witness_none : ∀ (pair : Nat) (marks : Nat × Nat) (initial : Nat),
      meth "witness" [registry, enc pair, enc (0 : Nat), enc (0 : Nat), enc marks, .bool true, .bool false, .none,
        .bool false, .tuple [enc pair], enc initial, .tuple [], .none] =
      enc <$> witness pair 0 0 marks true false 0 false [pair] initial [] none) :
    run meth gens ["root", "client", "purpose", "label", "limit", "starts", "sessions", "registry"]
      (provisionPairAst C)
      [root, enc client, enc purpose, enc label, enc limit, enc starts, enc sessions, registry] =
      enc <$> provisionPair client purpose label limit starts sessions := by
  have hres : ∀ (path : Val) (x0 : Nat), meth "reserve" [path, enc x0, enc label, enc sessions] =
      enc <$> reserve x0 label sessions := fun path x0 => hc_reserve path x0 label sessions hpos
  simp only [enc_ref] at hc_identities hc_marksOf hc_create hc_coreOpen
  simp only [enc_bytes] at hc_create
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Locals.set,loop,Val.truthy,
    provisionPairAst,provisionPair,hc_identities,hc_marksOf,hres,each,hc_create,hc_coreOpen,
    withCore_eq]
  iterate 8 (apply bind_ext; intro _)
  refine coreBlock2_bind _ _ _ _ _ _ ?_
  intro p m
  simp [Locals.set,hc_witness_none]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
