module
public import EquivariantRootedBlockPoolFormula
public import NumericUnitCycleRemoval

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem protected_option_complement_profile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (actualPermutationNumericProfile
      (subtypeListing (optionListing vertices) (fun v => v ≠ none))
      (fixedRootComplementPermutation (protectedOptionLabels permutation) none rfl)).multiplicity =
        (actualPermutationNumericProfile vertices permutation).multiplicity := by
  let labels := someNonrootLabels V
  exact (permutation_orbit_inventory_relabel vertices
    (subtypeListing (optionListing vertices) (fun v => v ≠ none)) labels permutation
    (fixedRootComplementPermutation (protectedOptionLabels permutation) none rfl)
    (fun _ => Subtype.ext rfl)).symm

theorem equivariant_protected_option_pool_numeric_sum {V P : Type}
    (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (finiteCardinality ⟨equivariantPointedPoolComponentsListing pools (optionListing vertices)
      (protectedOptionLabels permutation) none rfl poolPermutation⟩ : Int) =
        numericInventorySum (actualPermutationNumericProfile vertices permutation)
          (fun inventory => (numericEquivariantReachableTable
            (actualPermutationNumericProfile pools poolPermutation)
            (actualPermutationNumericProfile vertices permutation) inventory : Int)) := by
  let oldProfile := actualPermutationNumericProfile
    (subtypeListing (optionListing vertices) (fun v => v ≠ none))
    (fixedRootComplementPermutation (protectedOptionLabels permutation) none rfl)
  let profile := actualPermutationNumericProfile vertices permutation
  let poolProfile := actualPermutationNumericProfile pools poolPermutation
  have same : oldProfile.multiplicity = profile.multiplicity :=
    protected_option_complement_profile vertices permutation
  have actual := equivariant_pointed_pool_numeric_inventory_sum pools poolPermutation
    (optionListing vertices) (protectedOptionLabels permutation) (h := none) rfl
  have numbers : (fun inventory => (numericEquivariantReachableTable poolProfile oldProfile inventory : Int)) =
      (fun inventory => (numericEquivariantReachableTable poolProfile profile inventory : Int)) :=
    funext (fun inventory => congrArg (fun n : Nat => (n : Int))
      (numeric_equivariant_reachable_table_vertex_profile_invariant poolProfile oldProfile profile same inventory))
  change _ = numericInventorySum oldProfile
    (fun inventory => (numericEquivariantReachableTable poolProfile oldProfile inventory : Int)) at actual
  rw [numbers] at actual
  exact actual.trans (numeric_inventory_sum_profile_invariant oldProfile profile same _)

noncomputable def rootedBlockPoolProfile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (block : EquivariantRootedBlock permutation h) : NumericCycleProfile :=
  actualPermutationNumericProfile (subtypeListing vertices block.val.val)
    (rootedBlockPoolPermutation permutation block)

noncomputable def rootedBlockOutsideProfile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (block : EquivariantRootedBlock permutation h) : NumericCycleProfile :=
  actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬ block.val.val v))
    (rootedBlockComplementPermutation permutation block)

theorem rooted_block_region_numeric {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (block : EquivariantRootedBlock permutation h) :
    rootedBlockRegionNumber vertices permutation block =
      numericFixedHeaderTable (numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)) :=
  numeric_unit_cycle_removal_region_model (subtypeListing vertices block.val.val)
    (rootedBlockPoolPermutation permutation block) (rootedBlockPoolProfile vertices permutation block) rfl
    ⟨h, block.val.property⟩ (Subtype.ext fixed)

theorem rooted_block_outside_pool_numeric {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (block : EquivariantRootedBlock permutation h) :
    (rootedBlockOutsidePoolNumber vertices permutation block : Int) =
      numericInventorySum (rootedBlockOutsideProfile vertices permutation block)
        (fun inventory => (numericEquivariantReachableTable (rootedBlockPoolProfile vertices permutation block)
          (rootedBlockOutsideProfile vertices permutation block) inventory : Int)) :=
  equivariant_protected_option_pool_numeric_sum (subtypeListing vertices block.val.val)
    (rootedBlockPoolPermutation permutation block) (subtypeListing vertices (fun v => ¬ block.val.val v))
    (rootedBlockComplementPermutation permutation block)

/-- Literal fixed rooted graphs, now expressed entirely with the W and
complete pooled-A table coefficients. This precedes grouping root blocks
by their non-root cycle subprofile. -/
theorem actual_rooted_fixed_block_numeric_sum {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    ((rootedGraphInvariantListing vertices
      (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.length : Int) =
        ((equivariantRootedBlockListing vertices permutation h).elements.map (fun block =>
          (numericFixedHeaderTable (numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)) : Int) *
            numericInventorySum (rootedBlockOutsideProfile vertices permutation block)
              (fun inventory => (numericEquivariantReachableTable (rootedBlockPoolProfile vertices permutation block)
                (rootedBlockOutsideProfile vertices permutation block) inventory : Int)))).sum := by
  have actual := congrArg (fun n : Nat => (n : Int))
    (actual_rooted_fixed_block_pool_formula vertices permutation h fixed)
  refine actual.trans ((sum_map_nat_cast _ _).symm.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  rw [Int.natCast_mul, rooted_block_region_numeric vertices permutation fixed block,
    rooted_block_outside_pool_numeric vertices permutation block]

end ReducibleFlow.Formal

