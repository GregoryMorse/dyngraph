module
public import EquivariantCoReachSinkAssemblies
public import EquivariantInventoryFiniteSupport
public import EquivariantFixedHeaderInventoryFormula
public import FilteredSigmaCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

abbrev EquivariantCoReachSinkAssemblyPopulation (vertices : FiniteListing V)
    (permutation : LabelIso V V) (poolPermutation : LabelIso P P) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionCoReachSinkAssembly vertices partition poolPermutation)

noncomputable def equivariantCoReachSinkAssemblyPopulationListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantCoReachSinkAssemblyPopulation vertices permutation poolPermutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation)
    (fun partition => equivariantPartitionCoReachSinkAssemblyListing pools vertices partition poolPermutation)

abbrev EquivariantCoReachSinkInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (poolPermutation : LabelIso P P) (inventory : Nat → Nat) :=
  {data : EquivariantCoReachSinkAssemblyPopulation vertices permutation poolPermutation //
    PartitionBlockOrbitInventory vertices data.fst = inventory}

noncomputable def equivariantCoReachSinkInventoryConfigurationListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (poolPermutation : LabelIso P P)
    (inventory : Nat → Nat) :
    FiniteListing (EquivariantCoReachSinkInventoryConfiguration vertices permutation poolPermutation inventory) :=
  subtypeListing (equivariantCoReachSinkAssemblyPopulationListing pools vertices permutation poolPermutation) _

/-- The E-type coefficient is the cardinality of an actual invariant
co-reaching assembly fiber, not a recurrence-defined surrogate. -/
noncomputable def EquivariantCoReachSinkInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory⟩

theorem equivariant_coreach_sink_inventory_partition_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantCoReachSinkInventoryNumber pools poolPermutation vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          finiteCardinality ⟨equivariantPartitionCoReachSinkAssemblyListing pools vertices partition poolPermutation⟩
        else 0)).sum :=
  cardinality_filtered_sigma (equivariantSetPartitionListing vertices permutation)
    (fun partition => equivariantPartitionCoReachSinkAssemblyListing pools vertices partition poolPermutation)
    (fun partition => PartitionBlockOrbitInventory vertices partition = inventory)

theorem equivariant_coreach_sink_inventory_outside_support (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat)
    (outside : inventory ∉ equivariantInventorySupport vertices permutation) :
    EquivariantCoReachSinkInventoryNumber pools poolPermutation vertices permutation inventory = 0 := by
  apply cardinality_empty
  intro data
  exact outside ((equivariant_inventory_mem_support vertices permutation inventory).mpr
    ⟨data.val.fst, data.property⟩)

theorem equivariant_coreach_sink_inventory_tag_fiber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : EquivariantPartitionInventorySupport vertices permutation) :
    ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
      if finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition = inventory then
        (finiteCardinality ⟨equivariantPartitionCoReachSinkAssemblyListing pools vertices partition poolPermutation⟩ : Int)
      else 0)).sum =
      (EquivariantCoReachSinkInventoryNumber pools poolPermutation vertices permutation inventory.val : Int) :=
  (finite_tag_image_fiber_cast (equivariantSetPartitionListing vertices permutation).elements
    (PartitionBlockOrbitInventory vertices)
    (fun partition => finiteCardinality ⟨equivariantPartitionCoReachSinkAssemblyListing pools vertices partition poolPermutation⟩)
    inventory).trans (congrArg (fun n : Nat => (n : Int))
      (equivariant_coreach_sink_inventory_partition_sum pools poolPermutation vertices permutation inventory.val).symm)

/-- Every inventory represented by an invariant partition is summed.
Unsupported inventories are zero by the preceding graph-fiber theorem. -/
theorem equivariant_coreach_sink_assembly_inventory_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (finiteCardinality ⟨equivariantCoReachSinkAssemblyPopulationListing pools vertices permutation poolPermutation⟩ : Int) =
      ((equivariantPartitionInventorySupportListing vertices permutation).elements.map (fun inventory =>
        (EquivariantCoReachSinkInventoryNumber pools poolPermutation vertices permutation inventory.val : Int))).sum := by
  let partitions := equivariantSetPartitionListing vertices permutation
  let weight := fun partition : EquivariantSetPartition permutation =>
    finiteCardinality ⟨equivariantPartitionCoReachSinkAssemblyListing pools vertices partition poolPermutation⟩
  have counted := congrArg (fun n : Nat => (n : Int)) (cardinality_sigma partitions
    (fun partition => ⟨equivariantPartitionCoReachSinkAssemblyListing pools vertices partition poolPermutation⟩)
    ⟨equivariantCoReachSinkAssemblyPopulationListing pools vertices permutation poolPermutation⟩)
  have grouped := integer_weight_sum_over_tag_fibers partitions.elements
    (equivariantPartitionInventorySupportListing vertices permutation)
    (finiteTagImageTag (PartitionBlockOrbitInventory vertices)) (fun partition => (weight partition : Int))
  exact counted.trans ((sum_map_nat_cast partitions.elements weight).symm.trans
    (grouped.trans (congrArg List.sum (List.map_congr_left (fun inventory _ =>
      equivariant_coreach_sink_inventory_tag_fiber pools poolPermutation vertices permutation inventory)))))

theorem equivariant_root_region_coreach_sink_inventory_sum {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) =
      ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun inventory =>
          (EquivariantCoReachSinkInventoryNumber unitListing sourceRootPoolPermutation
            (subtypeListing vertices (fun v => v ≠ h))
            (fixedRootComplementPermutation permutation h fixed) inventory.val : Int))).sum := by
  let complement := subtypeListing vertices (fun v => v ≠ h)
  let induced := fixedRootComplementPermutation permutation h fixed
  have assemblies := (equivariant_root_region_coreach_sink_assembly_sum vertices permutation fixed).trans
    (cardinality_sigma (equivariantSetPartitionListing complement induced)
      (fun partition => ⟨equivariantPartitionCoReachSinkAssemblyListing unitListing complement partition sourceRootPoolPermutation⟩)
      ⟨equivariantCoReachSinkAssemblyPopulationListing unitListing complement induced sourceRootPoolPermutation⟩).symm
  exact (congrArg (fun n : Nat => (n : Int)) assemblies).trans
    (equivariant_coreach_sink_assembly_inventory_sum unitListing sourceRootPoolPermutation complement induced)

end ReducibleFlow.Formal

