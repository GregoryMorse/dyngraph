module
public import NumericEquivariantTableValues

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {X : Type u} {V : Type} {P : Type p}

/-- Every finite permutation supplies a finite numeric input profile;
the bound is derived from its carrier rather than supplied externally. -/
noncomputable def actualPermutationNumericProfile (vertices : FiniteListing X) (permutation : LabelIso X X) :
    NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity := PermutationOrbitInventory vertices permutation
  zero := permutation_orbit_inventory_zero vertices permutation
  outside length above :=
    (congrFun (permutation_orbit_inventory_atlas vertices (permutationOrbitListing vertices permutation) permutation
      (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
      (finitePermutationCycleAtlas vertices permutation)) length).trans
        (cycle_index_inventory_above_size vertices (permutationOrbitListing vertices permutation) permutation
          (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
          (finitePermutationCycleAtlas vertices permutation) length above)

theorem actual_permutation_numeric_profile_inventory (vertices : FiniteListing X) (permutation : LabelIso X X) :
    (actualPermutationNumericProfile vertices permutation).multiplicity = PermutationOrbitInventory vertices permutation := rfl

theorem actual_permutation_numeric_profile_weight (vertices : FiniteListing X) (permutation : LabelIso X X) :
    numericCycleProfileWeight (actualPermutationNumericProfile vertices permutation) = vertices.elements.length := by
  let profile := actualPermutationNumericProfile vertices permutation
  let labels := numericCycleProfileSourceLabels vertices permutation profile rfl
  have length := bijection_listing_length vertices (numericCycleProfileVertexListing profile)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (length.trans (numeric_cycle_profile_vertex_weight profile)).symm

theorem actual_equivariant_block_table_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory =
      numericEquivariantBlockTable (actualPermutationNumericProfile vertices permutation) inventory :=
  numeric_equivariant_block_table_model vertices permutation (actualPermutationNumericProfile vertices permutation) rfl inventory

theorem actual_equivariant_acyclic_table_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantAcyclicInventoryNumber vertices permutation inventory =
      numericEquivariantAcyclicTable (actualPermutationNumericProfile vertices permutation) inventory :=
  numeric_equivariant_acyclic_table_model vertices permutation (actualPermutationNumericProfile vertices permutation) rfl inventory

theorem actual_equivariant_reachable_table_numeric (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory =
      numericEquivariantReachableTable (actualPermutationNumericProfile pools poolPermutation)
        (actualPermutationNumericProfile vertices permutation) inventory :=
  numeric_equivariant_reachable_table_model pools poolPermutation (actualPermutationNumericProfile pools poolPermutation) rfl
    vertices permutation (actualPermutationNumericProfile vertices permutation) rfl inventory

theorem actual_fixed_header_table_numeric (vertices : FiniteListing X) (permutation : LabelIso X X) :
    ActualFixedHeaderRegionNumber vertices permutation = numericFixedHeaderTable (actualPermutationNumericProfile vertices permutation) :=
  numeric_fixed_header_table_model vertices permutation (actualPermutationNumericProfile vertices permutation) rfl

end ReducibleFlow.Formal

