module
public import CycleInventoryConjugacy
public import EquivariantPoolSourceRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type} {X : Type u}

noncomputable def numericCycleProfileSourceLabels (vertices : FiniteListing X) (permutation : LabelIso X X)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    LabelIso X (NumericCycleProfileVertex profile) :=
  actualCycleInventoryConjugacy vertices (numericCycleProfileVertexListing profile) permutation
    (numericCycleProfilePermutation profile) (same.trans (numeric_cycle_profile_permutation_inventory profile).symm)

theorem numeric_cycle_profile_source_labels_commutes (vertices : FiniteListing X) (permutation : LabelIso X X)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) (v : X) :
    (numericCycleProfileSourceLabels vertices permutation profile same).forward (permutation.forward v) =
      (numericCycleProfilePermutation profile).forward ((numericCycleProfileSourceLabels vertices permutation profile same).forward v) :=
  actual_cycle_inventory_conjugacy_commutes vertices (numericCycleProfileVertexListing profile) permutation
    (numericCycleProfilePermutation profile) (same.trans (numeric_cycle_profile_permutation_inventory profile).symm) v

noncomputable def numericEquivariantBlockTable (profile : NumericCycleProfile) (inventory : Nat → Nat) : Nat :=
  EquivariantDecoratedInventoryNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory

noncomputable def numericEquivariantAcyclicTable (profile : NumericCycleProfile) (inventory : Nat → Nat) : Nat :=
  EquivariantAcyclicInventoryNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory

noncomputable def numericEquivariantReachableTable (pools profile : NumericCycleProfile) (inventory : Nat → Nat) : Nat :=
  EquivariantReachableInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory

noncomputable def numericFixedHeaderTable (profile : NumericCycleProfile) : Nat :=
  ActualFixedHeaderRegionNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

theorem numeric_equivariant_block_table_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory = numericEquivariantBlockTable profile inventory :=
  equivariant_decorated_inventory_number_relabel vertices (numericCycleProfileVertexListing profile)
    (numericCycleProfileSourceLabels vertices permutation profile same) permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same) inventory

theorem numeric_equivariant_acyclic_table_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (inventory : Nat → Nat) :
    EquivariantAcyclicInventoryNumber vertices permutation inventory = numericEquivariantAcyclicTable profile inventory :=
  equivariant_acyclic_inventory_number_relabel vertices (numericCycleProfileVertexListing profile)
    (numericCycleProfileSourceLabels vertices permutation profile same) permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same) inventory

theorem numeric_equivariant_reachable_table_vertex_model (pools : NumericCycleProfile)
    (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (inventory : Nat → Nat) :
    EquivariantReachableInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
      vertices permutation inventory = numericEquivariantReachableTable pools profile inventory :=
  equivariant_reachable_inventory_number_relabel (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    vertices (numericCycleProfileVertexListing profile) (numericCycleProfileSourceLabels vertices permutation profile same)
    permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same) inventory

theorem numeric_fixed_header_table_model (vertices : FiniteListing X) (permutation : LabelIso X X)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    ActualFixedHeaderRegionNumber vertices permutation = numericFixedHeaderTable profile :=
  actual_fixed_header_region_number_relabel vertices (numericCycleProfileVertexListing profile)
    (numericCycleProfileSourceLabels vertices permutation profile same) permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same)

/-- The numeric table value is independent of its finite support bound
and of the ordering or naming of cycle copies. -/
theorem numeric_equivariant_block_table_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) (inventory : Nat → Nat) :
    numericEquivariantBlockTable first inventory = numericEquivariantBlockTable second inventory :=
  numeric_equivariant_block_table_model (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first)
    second ((numeric_cycle_profile_permutation_inventory first).trans same) inventory

theorem numeric_equivariant_acyclic_table_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) (inventory : Nat → Nat) :
    numericEquivariantAcyclicTable first inventory = numericEquivariantAcyclicTable second inventory :=
  numeric_equivariant_acyclic_table_model (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first)
    second ((numeric_cycle_profile_permutation_inventory first).trans same) inventory

theorem numeric_equivariant_reachable_table_vertex_profile_invariant (pools first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) (inventory : Nat → Nat) :
    numericEquivariantReachableTable pools first inventory = numericEquivariantReachableTable pools second inventory :=
  numeric_equivariant_reachable_table_vertex_model pools (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first)
    second ((numeric_cycle_profile_permutation_inventory first).trans same) inventory

theorem numeric_fixed_header_table_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    numericFixedHeaderTable first = numericFixedHeaderTable second :=
  numeric_fixed_header_table_model (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first)
    second ((numeric_cycle_profile_permutation_inventory first).trans same)

theorem numeric_equivariant_reachable_table_model {P : Type u}
    (pools : FiniteListing P) (poolPermutation : LabelIso P P) (poolProfile : NumericCycleProfile)
    (samePool : PermutationOrbitInventory pools poolPermutation = poolProfile.multiplicity)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) (inventory : Nat → Nat) :
    EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory =
      numericEquivariantReachableTable poolProfile profile inventory :=
  (equivariant_reachable_inventory_number_pool_relabel pools (numericCycleProfileVertexListing poolProfile)
    (numericCycleProfileSourceLabels pools poolPermutation poolProfile samePool)
    poolPermutation (numericCycleProfilePermutation poolProfile)
    (numeric_cycle_profile_source_labels_commutes pools poolPermutation poolProfile samePool)
    vertices permutation inventory).trans
      (numeric_equivariant_reachable_table_vertex_model poolProfile vertices permutation profile same inventory)

theorem numeric_equivariant_reachable_table_pool_profile_invariant (first second profile : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) (inventory : Nat → Nat) :
    numericEquivariantReachableTable first profile inventory = numericEquivariantReachableTable second profile inventory :=
  numeric_equivariant_reachable_table_model (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first)
    second ((numeric_cycle_profile_permutation_inventory first).trans same)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) profile
    (numeric_cycle_profile_permutation_inventory profile) inventory

theorem numeric_equivariant_reachable_table_profile_invariant (firstPool secondPool first second : NumericCycleProfile)
    (samePool : firstPool.multiplicity = secondPool.multiplicity) (same : first.multiplicity = second.multiplicity)
    (inventory : Nat → Nat) :
    numericEquivariantReachableTable firstPool first inventory = numericEquivariantReachableTable secondPool second inventory :=
  (numeric_equivariant_reachable_table_pool_profile_invariant firstPool secondPool first samePool inventory).trans
    (numeric_equivariant_reachable_table_vertex_profile_invariant secondPool first second same inventory)

end ReducibleFlow.Formal

