module
public import EquivariantPartitionRestrictions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PartitionSaturated (partition : Setoid V) (selected : V → Prop) : Prop :=
  ∀ a b, partition.r a b → (selected a ↔ selected b)

theorem anchor_orbit_partition_saturated {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) :
    PartitionSaturated partition.val (partitionAnchorOrbitSupport partition anchor) :=
  fun _ _ same => partition_anchor_orbit_saturated partition anchor same

def equivariantPartitionBlockSelection {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    InvariantPredicate (equivariantPartitionBlockPermutation partition) :=
  ⟨Quotient.lift selected.val (fun a b same => propext (saturated a b same)), by
    intro block
    induction block using Quotient.inductionOn with
    | h v => exact selected.property v⟩

theorem partition_anchor_orbit_selected {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) {anchor v : V}
    (anchorSelected : selected.val anchor) (same : partitionAnchorOrbitSupport partition anchor v) :
    selected.val v :=
  (invariant_predicate_constant_on_orbit (equivariantPartitionBlockSelection partition selected saturated) same).mp anchorSelected

theorem selected_partition_orbit_no_crossing {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) {a b : V}
    (first : selected.val a) (second : ¬ selected.val b) :
    ¬ SamePermutationOrbit (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val a) (Quotient.mk partition.val b) :=
  fun same => second (partition_anchor_orbit_selected partition selected saturated first same)

end ReducibleFlow.Formal

