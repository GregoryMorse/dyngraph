module
public import MarkedCycleProfileRealization
public import GraphInventoryProfileBurnside

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def cyclePartitionWeight (size : Nat) (multiplicity : Nat → Nat) : Nat :=
  ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val)).sum

abbrev CyclePartition (size : Nat) :=
  {multiplicity : Nat → Nat //
    multiplicity 0 = 0 ∧
      (∀ length, size < length → multiplicity length = 0) ∧
        cyclePartitionWeight size multiplicity = size}

def cyclePartitionNumericProfile (size : Nat) (partition : CyclePartition size) : NumericCycleProfile where
  bound := size
  multiplicity := partition.val
  zero := partition.property.1
  outside := partition.property.2.1

theorem cycle_partition_numeric_profile_weight (size : Nat) (partition : CyclePartition size) :
    numericCycleProfileWeight (cyclePartitionNumericProfile size partition) = size :=
  partition.property.2.2

noncomputable def actualCyclePartition (vertices : FiniteListing V) (permutation : LabelIso V V) :
    CyclePartition vertices.elements.length :=
  let profile := actualPermutationNumericProfile vertices permutation
  ⟨profile.multiplicity, profile.zero, profile.outside,
    actual_permutation_numeric_profile_weight vertices permutation⟩

theorem actual_cycle_partition_inventory (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (actualCyclePartition vertices permutation).val = PermutationOrbitInventory vertices permutation := rfl

noncomputable def rootFixingCycleClassPartitionLabels (vertices : FiniteListing V) (root : V) :
    LabelIso (RootFixingCycleClass vertices root)
      (CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) where
  forward cycleClass := actualCyclePartition (markedComplementListing vertices (fun vertex => vertex = root))
    (markedComplementPermutation
      (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass).val
      (fun vertex => vertex = root)
      (rootFixingMarkedPoints root
        (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass)))
  backward partition := ⟨partition.val,
    realizeRootFixingCycleProfile vertices root (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition),
    realized_root_fixing_cycle_profile_inventory vertices root (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition)⟩
  left_inverse := by
    intro cycleClass
    apply Subtype.ext
    exact finite_tag_image_representative_tag (rootFixingCycleInventory vertices root) cycleClass
  right_inverse := by
    intro partition
    apply Subtype.ext
    exact finite_tag_image_representative_tag (rootFixingCycleInventory vertices root) _

noncomputable def rootExitFixingCycleClassPartitionLabels (vertices : FiniteListing V) (root exit : V) :
    LabelIso (RootExitFixingCycleClass vertices root exit)
      (CyclePartition (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) where
  forward cycleClass := actualCyclePartition
    (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit))
    (markedComplementPermutation
      (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass).val
      (fun vertex => vertex = root ∨ vertex = exit)
      (rootExitFixingMarkedPoints root exit
        (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass)))
  backward partition := ⟨partition.val,
    realizeRootExitFixingCycleProfile vertices root exit (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition),
    realized_root_exit_fixing_cycle_profile_inventory vertices root exit (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition)⟩
  left_inverse := by
    intro cycleClass
    apply Subtype.ext
    exact finite_tag_image_representative_tag (rootExitFixingCycleInventory vertices root exit) cycleClass
  right_inverse := by
    intro partition
    apply Subtype.ext
    exact finite_tag_image_representative_tag (rootExitFixingCycleInventory vertices root exit) _

theorem root_fixing_cycle_classes_exhaust_partitions (vertices : FiniteListing V) (root : V)
    (partition : CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) :
    ∃ cycleClass : RootFixingCycleClass vertices root, cycleClass.val = partition.val :=
  ⟨(rootFixingCycleClassPartitionLabels vertices root).backward partition, rfl⟩

theorem root_exit_fixing_cycle_classes_exhaust_partitions (vertices : FiniteListing V) (root exit : V)
    (partition : CyclePartition
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) :
    ∃ cycleClass : RootExitFixingCycleClass vertices root exit, cycleClass.val = partition.val :=
  ⟨(rootExitFixingCycleClassPartitionLabels vertices root exit).backward partition, rfl⟩

end ReducibleFlow.Formal

