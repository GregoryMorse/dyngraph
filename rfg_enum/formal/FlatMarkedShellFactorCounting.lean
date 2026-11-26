module
public import FlatMarkedShellPoolRecovery
public import TaggedPredicateCounting

@[expose] public section

/-! Whole independent one-shell factors on the EXACT permitted pool. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}
open Classical

abbrev FlatMarkedPortalBits (L P : Type u) :=
  {chosen : P → Prop // (∀ _l : L, False) → ∃ p, chosen p}

noncomputable def flatMarkedPortalBitsListing (pool : FiniteListing P) :
    FiniteListing (FlatMarkedPortalBits L P) :=
  subtypeListing (predicateListing pool.elements pool.complete) _

theorem flat_marked_portal_bits_count (pool : FiniteListing P) :
    finiteCardinality ⟨flatMarkedPortalBitsListing (L := L) pool⟩ =
      if ∀ _l : L, False then 2 ^ pool.elements.length - 1 else 2 ^ pool.elements.length := by
  classical
  by_cases empty : ∀ _l : L, False
  · rw [ite_eq_left empty]
    rw [cardinality_bijection _ ⟨nonemptyPredicateListing pool⟩
      (fun bits => ⟨bits.val, bits.property empty⟩)
      (fun bits => ⟨bits.val, fun _ => bits.property⟩)
      (fun _ => rfl) (fun _ => rfl)]
    exact nonempty_predicate_count pool
  · rw [ite_eq_right empty]
    rw [cardinality_bijection _ ⟨predicateListing pool.elements pool.complete⟩
      (fun bits => bits.val) (fun bits => ⟨bits, fun absent => False.elim (empty absent)⟩)
      (fun _ => rfl) (fun _ => rfl)]
    exact cardinality_predicates pool _

noncomputable def flatMarkedConeListing (cones : FiniteListing C) (portal : C) :
    FiniteListing (FlatMarkedConeData C portal) :=
  sigmaListing (subtypeListing (dagraphListing cones) (fun dag => ∀ c, Source dag.val c ↔ c = portal))
    (fun dag => coverPredicateListing cones (Sink dag.val.val))

theorem flat_marked_cone_whole_weighted_count (cones : FiniteListing C) (portal : C) :
    finiteCardinality ⟨flatMarkedConeListing cones portal⟩ =
      ((subtypeListing (dagraphListing cones) (fun dag => ∀ c, Source dag.val c ↔ c = portal)).elements.map
        (fun dag => 2 ^ (cones.elements.length - selectionSize cones.elements (Sink dag.val.val)))).sum := by
  rw [cardinality_sigma
    (subtypeListing (dagraphListing cones) (fun dag => ∀ c, Source dag.val c ↔ c = portal))
    (fun dag => ⟨coverPredicateListing cones (Sink dag.val.val)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro dag _
  exact cover_predicate_count cones (Sink dag.val.val)

abbrev FlatMarkedShellFactorCode (C L P : Type u) (portal : C) :=
  FlatMarkedConeData C portal × (FlatMarkedLimboData L P × FlatMarkedPortalBits L P)

noncomputable def flatMarkedShellFactorListing (cones : FiniteListing C)
    (limbos : FiniteListing L) (pool : FiniteListing P) (portal : C) :
    FiniteListing (FlatMarkedShellFactorCode C L P portal) :=
  productListing (flatMarkedConeListing cones portal)
    (productListing (flatMarkedLimboListing limbos pool) (flatMarkedPortalBitsListing pool))

theorem flat_marked_shell_factor_whole_product_count (cones : FiniteListing C)
    (limbos : FiniteListing L) (pool : FiniteListing P) (portal : C) :
    finiteCardinality ⟨flatMarkedShellFactorListing cones limbos pool portal⟩ =
    finiteCardinality ⟨flatMarkedConeListing cones portal⟩ *
      finiteCardinality ⟨flatMarkedLimboListing limbos pool⟩ *
      (if ∀ _l : L, False then 2 ^ pool.elements.length - 1 else 2 ^ pool.elements.length) := by
  classical
  rw [cardinality_product ⟨flatMarkedConeListing cones portal⟩
    ⟨productListing (flatMarkedLimboListing limbos pool) (flatMarkedPortalBitsListing pool)⟩,
    cardinality_product ⟨flatMarkedLimboListing limbos pool⟩ ⟨flatMarkedPortalBitsListing pool⟩,
    flat_marked_portal_bits_count, Nat.mul_assoc]

theorem flat_marked_shell_factor_source_sink_sum (cones : FiniteListing C)
    (limbos : FiniteListing L) (pool : FiniteListing P) (portal : C) :
    finiteCardinality ⟨flatMarkedShellFactorListing cones limbos pool portal⟩ =
    ((subtypeListing (dagraphListing cones) (fun dag => ∀ c, Source dag.val c ↔ c = portal)).elements.map
      (fun dag => 2 ^ (cones.elements.length - selectionSize cones.elements (Sink dag.val.val)))).sum *
    NatPrefixSum (limbos.elements.length + 1) (fun s => NatPrefixSum (limbos.elements.length + 1)
      (fun t => DAGSourceSinkCount limbos s t * 2 ^ (limbos.elements.length - t) *
        (2 ^ pool.elements.length - 1) ^ s * 2 ^ (pool.elements.length * (limbos.elements.length - s)))) *
    (if ∀ _l : L, False then 2 ^ pool.elements.length - 1 else 2 ^ pool.elements.length) := by
  classical
  rw [flat_marked_shell_factor_whole_product_count cones limbos pool portal,
    flat_marked_cone_whole_weighted_count cones portal, flat_marked_limbo_source_sink_count limbos pool]

theorem flat_marked_portal_bits_size_count (limbos : FiniteListing L) (pool : FiniteListing P) :
    finiteCardinality ⟨flatMarkedPortalBitsListing (L := L) pool⟩ =
      2 ^ pool.elements.length - (if limbos.elements.length = 0 then 1 else 0) := by
  have emptyIff : (∀ _l : L, False) ↔ limbos.elements.length = 0 := by
    constructor
    · intro empty
      cases labels : limbos.elements with
      | nil => rfl
      | cons l labels => exact False.elim (empty l)
    · intro count l
      have member := limbos.complete l
      rw [List.length_eq_zero_iff.mp count] at member
      exact List.not_mem_nil member
  rw [flat_marked_portal_bits_count]
  by_cases empty : limbos.elements.length = 0
  · rw [ite_eq_left (emptyIff.mpr empty), ite_eq_left empty]
  · rw [ite_eq_right (fun all => empty (emptyIff.mp all)), ite_eq_right empty, Nat.sub_zero]

end ReducibleFlow.Formal

