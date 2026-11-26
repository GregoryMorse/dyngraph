module
public import FlatMarkedReturnCoreCompletion

@[expose] public section

/-! Actual shell forbidden shooter rows: BOTH portal bits and pool-to-limbo
matrix rows are restricted, then uniquely extended by zero. -/
namespace ReducibleFlow.Formal
universe u
open Classical

abbrev FlatMarkedForbiddenPoolFactor {C L P : Type u} (portal : C) (forbidden : P → Prop) :=
  {code : FlatMarkedShellFactorCode C L P portal // ∀ p, forbidden p →
    ¬ code.2.2.val p ∧ ∀ l, ¬ code.2.1.snd.snd.val p l}

def flatMarkedForbiddenPoolRestrict {C L P : Type u} (portal : C) (forbidden : P → Prop)
    (factor : FlatMarkedForbiddenPoolFactor (L := L) portal forbidden) :
    FlatMarkedShellFactorCode C L {p // ¬ forbidden p} portal := by
  let code := factor.val
  let cross : RequiredColumns {p // ¬ forbidden p} L (Source code.2.1.fst.val) :=
    ⟨fun p l => code.2.1.snd.snd.val p.val l, by
      intro l source
      obtain ⟨p, edge⟩ := code.2.1.snd.snd.property l source
      have allowed : ¬ forbidden p := fun bad => (factor.property p bad).2 l edge
      exact ⟨⟨p, allowed⟩, edge⟩⟩
  let bits : FlatMarkedPortalBits L {p // ¬ forbidden p} :=
    ⟨fun p => code.2.2.val p.val, by
      intro empty
      obtain ⟨p, picked⟩ := code.2.2.property empty
      have allowed : ¬ forbidden p := fun bad => (factor.property p bad).1 picked
      exact ⟨⟨p, allowed⟩, picked⟩⟩
  exact ⟨code.1, ⟨code.2.1.fst, code.2.1.snd.fst, cross⟩, bits⟩

def flatMarkedForbiddenPoolExtend {C L P : Type u} (portal : C) (forbidden : P → Prop)
    (code : FlatMarkedShellFactorCode C L {p // ¬ forbidden p} portal) :
    FlatMarkedForbiddenPoolFactor (L := L) portal forbidden := by
  let cross : RequiredColumns P L (Source code.2.1.fst.val) :=
    ⟨fun p l => ∃ a : {p // ¬ forbidden p}, a.val = p ∧ code.2.1.snd.snd.val a l, by
      intro l source
      obtain ⟨a, edge⟩ := code.2.1.snd.snd.property l source
      exact ⟨a.val, a, rfl, edge⟩⟩
  let bits : FlatMarkedPortalBits L P :=
    ⟨fun p => ∃ a : {p // ¬ forbidden p}, a.val = p ∧ code.2.2.val a, by
      intro empty
      obtain ⟨a, picked⟩ := code.2.2.property empty
      exact ⟨a.val, a, rfl, picked⟩⟩
  refine ⟨⟨code.1, ⟨code.2.1.fst, code.2.1.snd.fst, cross⟩, bits⟩, ?_⟩
  intro p bad
  constructor
  · rintro ⟨a, same, _⟩
    exact a.property (same.symm ▸ bad)
  · intro l
    rintro ⟨a, same, _⟩
    exact a.property (same.symm ▸ bad)

theorem flat_marked_forbidden_pool_extend_restrict {C L P : Type u} (portal : C) (forbidden : P → Prop)
    (factor : FlatMarkedForbiddenPoolFactor (L := L) portal forbidden) :
    flatMarkedForbiddenPoolExtend portal forbidden (flatMarkedForbiddenPoolRestrict portal forbidden factor) = factor := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          funext p l
          apply propext
          constructor
          · rintro ⟨a, same, edge⟩
            exact same ▸ edge
          · intro edge
            have allowed : ¬ forbidden p := fun bad => (factor.property p bad).2 l edge
            exact ⟨⟨p, allowed⟩, rfl, edge⟩
    · apply Subtype.ext
      funext p
      apply propext
      constructor
      · rintro ⟨a, same, picked⟩
        exact same ▸ picked
      · intro picked
        have allowed : ¬ forbidden p := fun bad => (factor.property p bad).1 picked
        exact ⟨⟨p, allowed⟩, rfl, picked⟩

theorem flat_marked_forbidden_pool_restrict_extend {C L P : Type u} (portal : C) (forbidden : P → Prop)
    (code : FlatMarkedShellFactorCode C L {p // ¬ forbidden p} portal) :
    flatMarkedForbiddenPoolRestrict portal forbidden (flatMarkedForbiddenPoolExtend portal forbidden code) = code := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          funext p l
          apply propext
          constructor
          · rintro ⟨a, same, edge⟩
            exact (Subtype.ext same : a = p) ▸ edge
          · intro edge
            exact ⟨p, rfl, edge⟩
    · apply Subtype.ext
      funext p
      apply propext
      constructor
      · rintro ⟨a, same, picked⟩
        exact (Subtype.ext same : a = p) ▸ picked
      · intro picked
        exact ⟨p, rfl, picked⟩

noncomputable def flatMarkedForbiddenPoolFactorListing {C L P : Type u}
    (cones : FiniteListing C) (limbos : FiniteListing L) (pool : FiniteListing P)
    (portal : C) (forbidden : P → Prop) : FiniteListing (FlatMarkedForbiddenPoolFactor (L := L) portal forbidden) :=
  subtypeListing (flatMarkedShellFactorListing cones limbos pool portal) _

theorem flat_marked_forbidden_pool_WHOLE_factor_count {C L P : Type u}
    (cones : FiniteListing C) (limbos : FiniteListing L) (pool : FiniteListing P) (portal : C) (forbidden : P → Prop) :
    finiteCardinality ⟨flatMarkedForbiddenPoolFactorListing cones limbos pool portal forbidden⟩ =
      finiteCardinality ⟨flatMarkedShellFactorListing cones limbos (subtypeListing pool (fun p => ¬ forbidden p)) portal⟩ :=
  cardinality_bijection _ _ (flatMarkedForbiddenPoolRestrict portal forbidden) (flatMarkedForbiddenPoolExtend portal forbidden)
    (flat_marked_forbidden_pool_extend_restrict portal forbidden) (flat_marked_forbidden_pool_restrict_extend portal forbidden)

theorem flat_marked_forbidden_pool_size {P : Type u} (pool : FiniteListing P) (forbidden : P → Prop) :
    (subtypeListing pool (fun p => ¬ forbidden p)).elements.length =
      pool.elements.length - selectionSize pool.elements forbidden := by
  rw [selection_size_listing]
  have split := selection_size_complement pool.elements forbidden
  omega

theorem flat_marked_forbidden_pool_WHOLE_native_shell_count {L P : Type} (n : Nat)
    (limbos : FiniteListing L) (pool : FiniteListing P) (forbidden : P → Prop) :
    finiteCardinality ⟨flatMarkedForbiddenPoolFactorListing (sumListing unitListing (finListing n))
      limbos pool (.inl ()) forbidden⟩ =
      flatMarkedFixedCoreShellNative (n + 1) limbos.elements.length
        (pool.elements.length - selectionSize pool.elements forbidden) := by
  let allowed := subtypeListing pool (fun p => ¬ forbidden p)
  rw [flat_marked_forbidden_pool_WHOLE_factor_count (sumListing unitListing (finListing n)) limbos pool (.inl ()) forbidden]
  change finiteCardinality ⟨flatMarkedShellFactorListing (sumListing unitListing (finListing n)) limbos allowed (.inl ())⟩ = _
  unfold flatMarkedShellFactorListing
  rw [cardinality_product ⟨flatMarkedConeListing (sumListing unitListing (finListing n)) (.inl ())⟩
    ⟨productListing (flatMarkedLimboListing limbos allowed) (flatMarkedPortalBitsListing (L := L) allowed)⟩,
    cardinality_product ⟨flatMarkedLimboListing limbos allowed⟩ ⟨flatMarkedPortalBitsListing (L := L) allowed⟩,
    flat_marked_cone_native_nat_count n, flat_marked_limbo_general_native_count limbos allowed,
    flat_marked_portal_bits_size_count limbos allowed, flat_marked_forbidden_pool_size pool forbidden]
  unfold flatMarkedFixedCoreShellNative
  exact (Nat.mul_assoc _ _ _).symm

theorem flat_marked_forbidden_pool_WHOLE_degree_native_count {C L P : Type u}
    (cones : FiniteListing C) (limbos : FiniteListing L) (pool : FiniteListing P)
    (portal : C) (forbidden : P → Prop) (j : Nat) :
    finiteCardinality ⟨subtypeListing (flatMarkedForbiddenPoolFactorListing cones limbos pool portal forbidden)
      (fun factor => flatMarkedConePortalDegree cones portal factor.val.1 = j)⟩ =
      (flatMarkedConePortalNative cones.elements.length j).toNat *
        flatMarkedLimboNative limbos.elements.length (pool.elements.length - selectionSize pool.elements forbidden) *
          (2 ^ (pool.elements.length - selectionSize pool.elements forbidden) - if limbos.elements.length = 0 then 1 else 0) := by
  let allowed := subtypeListing pool (fun p => ¬ forbidden p)
  have counted := cardinality_bijection
    ⟨subtypeListing (flatMarkedForbiddenPoolFactorListing cones limbos pool portal forbidden)
      (fun factor => flatMarkedConePortalDegree cones portal factor.val.1 = j)⟩
    ⟨subtypeListing (flatMarkedShellFactorListing cones limbos allowed portal)
      (fun code => flatMarkedConePortalDegree cones portal code.1 = j)⟩
    (fun factor => ⟨flatMarkedForbiddenPoolRestrict portal forbidden factor.val, factor.property⟩)
    (fun code => ⟨flatMarkedForbiddenPoolExtend portal forbidden code.val, code.property⟩)
    (fun factor => Subtype.ext (flat_marked_forbidden_pool_extend_restrict portal forbidden factor.val))
    (fun code => Subtype.ext (flat_marked_forbidden_pool_restrict_extend portal forbidden code.val))
  rw [counted, flat_marked_physical_shell_portal_degree_native_count cones limbos allowed portal j,
    flat_marked_forbidden_pool_size pool forbidden]

end ReducibleFlow.Formal

