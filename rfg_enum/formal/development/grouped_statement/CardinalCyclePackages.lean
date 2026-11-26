module
public import CardinalCycleModels
public import CardinalInventoryPackages
public import CycleFunctionalPackages
public import ElevenBareUnpointedPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- No rooted cycle-index quantifier or physical assertion is weakened. -/
theorem cardinal_cycle_specification_iff :
    CardinalCycleSpecification ↔ CycleFunctionalSpecification := by
  constructor
  · intro h
    have normal := (cardinal_inventory_law_iff _).mp h.normalization
    refine ⟨h.equations, normal, ?_⟩
    intro first last profile left right
    have firstCount := normal _ (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile) profile
      (numeric_cycle_profile_permutation_inventory profile) first
    have lastCount := normal _ (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile) profile
      (numeric_cycle_profile_permutation_inventory profile) last
    rw [firstCount, lastCount, ite_eq_left left, ite_eq_left right]
  · intro h
    exact ⟨h.equations, (cardinal_inventory_law_iff _).mpr h.normalization⟩

/-- The four bare-series clauses have exactly their former meaning. -/
theorem cardinal_bare_graph_specification_iff :
    CardinalBareGraphSpecification ↔ BareGraphSpecification := by
  constructor
  · intro h
    have normal := (cardinal_inventory_law_iff _).mp h.normalization
    have canonical bound positive q profile :=
      normal _ (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile) profile
        (numeric_cycle_profile_permutation_inventory profile) bound positive q
    refine ⟨h.algebra, normal, canonical, ?_⟩
    intro first last firstPositive lastPositive q profile left right
    rw [canonical first firstPositive q profile, canonical last lastPositive q profile,
      ite_eq_left left, ite_eq_left right]
  · intro h
    exact ⟨h.algebra, (cardinal_inventory_law_iff _).mpr h.normalization⟩

/-- The four signed-block clauses have exactly their former meaning. -/
theorem cardinal_bare_block_specification_iff :
    CardinalBareBlockSpecification ↔ BareBlockSpecification := by
  constructor
  · intro h
    have normal := (cardinal_inventory_law_iff _).mp h.normalization
    have canonical bound positive profile :=
      normal _ (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile) profile
        (numeric_cycle_profile_permutation_inventory profile) bound positive
    refine ⟨cardinal_bare_graph_specification_iff.mp h.series, normal, canonical, ?_⟩
    intro first last firstPositive lastPositive profile left right
    rw [canonical first firstPositive profile, canonical last lastPositive profile,
      ite_eq_left left, ite_eq_left right]
  · intro h
    exact ⟨cardinal_bare_graph_specification_iff.mpr h.series,
      (cardinal_inventory_law_iff _).mpr h.normalization⟩

/-- Arbitrary finite actions and the former canonical action give the same
physical fixed-graph count whenever their complete cycle inventories agree. -/
theorem cardinal_unpointed_fixed_native {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices action=profile.multiplicity) :
    cardinalUnpointedFixed action=cUnpointedFixed profile := by
  rw [c_unpointed_fixed_bridge]
  rw [←election_all_valid_strong_ENTIRE_numeric_profile_model vertices action profile same]
  exact (native_card_eq_nat_card _).symm

/-- All five block-tree fields are equivalent, with the full physical
normalization extended to every finite action. -/
theorem cardinal_block_tree_specification_iff (block : Nat → CycleFunctional) :
    CardinalBlockTreeSpecification block ↔ BlockTreeSpecification block := by
  constructor
  · intro h
    have coefficient := (cardinal_inventory_law_iff _).mp h.coefficient
    have derangement := (cardinal_inventory_law_iff _).mp h.derangement
    refine ⟨h.convergence, ?_, h.compatible, h.specialization, ?_⟩
    · intro bound profile positive within
      exact coefficient _ (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile) profile
        (numeric_cycle_profile_permutation_inventory profile) bound positive within
    · intro bound profile positive within absent
      exact derangement _ (numericCycleProfileVertexListing profile)
        (numericCycleProfilePermutation profile) profile
        (numeric_cycle_profile_permutation_inventory profile) bound positive within absent
  · intro h
    refine ⟨h.convergence, (cardinal_inventory_law_iff _).mpr ?_,
      h.compatible, h.specialization, (cardinal_inventory_law_iff _).mpr ?_⟩
    · intro V vertices action profile same bound positive within
      rw [cardinal_unpointed_fixed_native vertices action profile same]
      exact h.coefficient bound profile positive within
    · intro V vertices action profile same bound positive within absent
      rw [cardinal_unpointed_fixed_native vertices action profile same]
      exact h.derangement bound profile positive within absent

/-- The entire unpointed contract, including all five block-tree fields,
is equivalent, not merely a finite prefix of its numerical outputs. -/
theorem cardinal_bare_unpointed_specification_iff :
    CardinalBareUnpointedSpecification ↔ BareUnpointedSpecification := by
  constructor
  · intro h
    exact ⟨cardinal_bare_block_specification_iff.mp h.blocks,
      (cardinal_block_tree_specification_iff _).mp h.blockTree⟩
  · intro h
    exact ⟨cardinal_bare_block_specification_iff.mpr h.blocks,
      (cardinal_block_tree_specification_iff _).mpr h.blockTree⟩

theorem cardinal_cycle_package : CardinalCycleSpecification :=
  cardinal_cycle_specification_iff.mpr cycle_functional_package

theorem cardinal_bare_unpointed_package : CardinalBareUnpointedSpecification :=
  cardinal_bare_unpointed_specification_iff.mpr bare_unpointed_package

end ReducibleFlow.Statement
