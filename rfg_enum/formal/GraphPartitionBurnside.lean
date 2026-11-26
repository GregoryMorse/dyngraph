module
public import CyclePartitionModels
public import MarkedPermutationClassWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem root_fixing_cycle_partition_size (vertices : FiniteListing V) (root : V) :
    (markedComplementListing vertices (fun vertex => vertex = root)).elements.length =
      vertices.elements.length - 1 :=
  split_root_complement_size vertices root

def rootExitUnmarkedNestedLabels (root exit : V) (away : exit ≠ root) :
    LabelIso {vertex : V // ¬ (vertex = root ∨ vertex = exit)}
      {vertex : {vertex : V // vertex ≠ root} // vertex ≠ ⟨exit, away⟩} where
  forward vertex := ⟨⟨vertex.val, fun same => vertex.property (Or.inl same)⟩,
    fun same => vertex.property (Or.inr (congrArg Subtype.val same))⟩
  backward vertex := ⟨vertex.val.val, fun selected => by
    rcases selected with atRoot | atExit
    · exact vertex.val.property atRoot
    · exact vertex.property (Subtype.ext atExit)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

theorem root_exit_fixing_cycle_partition_size (vertices : FiniteListing V) (root exit : V) (away : exit ≠ root) :
    (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length =
      vertices.elements.length - 2 := by
  let first := subtypeListing vertices (fun vertex => vertex ≠ root)
  let second := subtypeListing first (fun vertex => vertex ≠ (⟨exit, away⟩ : {vertex : V // vertex ≠ root}))
  let labels := rootExitUnmarkedNestedLabels root exit away
  have count := bijection_listing_length
    (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)) second
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have secondSize := split_root_complement_size first (⟨exit, away⟩ : {vertex : V // vertex ≠ root})
  have firstSize := split_root_complement_size vertices root
  change first.elements.length = vertices.elements.length - 1 at firstSize
  change second.elements.length = first.elements.length - 1 at secondSize
  exact count.trans (secondSize.trans (by rw [firstSize, Nat.sub_sub]))

theorem root_fixing_cycle_partition_value (vertices : FiniteListing V) (root : V)
    (cycleClass : RootFixingCycleClass vertices root) :
    ((rootFixingCycleClassPartitionLabels vertices root).forward cycleClass).val = cycleClass.val :=
  finite_tag_image_representative_tag (rootFixingCycleInventory vertices root) cycleClass

theorem root_exit_fixing_cycle_partition_value (vertices : FiniteListing V) (root exit : V)
    (cycleClass : RootExitFixingCycleClass vertices root exit) :
    ((rootExitFixingCycleClassPartitionLabels vertices root exit).forward cycleClass).val = cycleClass.val :=
  finite_tag_image_representative_tag (rootExitFixingCycleInventory vertices root exit) cycleClass

noncomputable def rootFixingCyclePartitionListing (vertices : FiniteListing V) (root : V) :
    FiniteListing (CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) :=
  let labels := rootFixingCycleClassPartitionLabels vertices root
  listingFromCover ((rootFixingCycleClassListing vertices root).elements.map labels.forward)
    (fun partition => List.mem_map.mpr
      ⟨labels.backward partition, (rootFixingCycleClassListing vertices root).complete _, labels.right_inverse partition⟩)

noncomputable def rootExitFixingCyclePartitionListing (vertices : FiniteListing V) (root exit : V) :
    FiniteListing (CyclePartition
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) :=
  let labels := rootExitFixingCycleClassPartitionLabels vertices root exit
  listingFromCover ((rootExitFixingCycleClassListing vertices root exit).elements.map labels.forward)
    (fun partition => List.mem_map.mpr
      ⟨labels.backward partition, (rootExitFixingCycleClassListing vertices root exit).complete _, labels.right_inverse partition⟩)

noncomputable def rootFixingCyclePartitionFixedCount (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop)
    (partition : CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) : Nat :=
  rootFixingCycleClassFixedCount vertices root family
    ((rootFixingCycleClassPartitionLabels vertices root).backward partition)

noncomputable def rootExitFixingCyclePartitionFixedCount (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop)
    (partition : CyclePartition
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) : Nat :=
  rootExitFixingCycleClassFixedCount vertices root exit family
    ((rootExitFixingCycleClassPartitionLabels vertices root exit).backward partition)

theorem rooted_graph_cycle_partition_sum (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) :
    ((rootFixingCycleClassListing vertices root).elements.map (fun cycleClass =>
      rootFixingCycleClassWeight vertices root cycleClass *
        rootFixingCycleClassFixedCount vertices root family cycleClass)).sum =
      ((rootFixingCyclePartitionListing vertices root).elements.map (fun partition =>
        permutationCycleInventoryWeight (markedComplementListing vertices (fun vertex => vertex = root)) partition.val *
          rootFixingCyclePartitionFixedCount vertices root family partition)).sum := by
  let labels := rootFixingCycleClassPartitionLabels vertices root
  apply weighted_sum_relabel (rootFixingCycleClassListing vertices root)
    (rootFixingCyclePartitionListing vertices root) labels
  intro cycleClass
  change rootFixingCycleClassWeight vertices root cycleClass *
      rootFixingCycleClassFixedCount vertices root family cycleClass =
    permutationCycleInventoryWeight (markedComplementListing vertices (fun vertex => vertex = root))
        (labels.forward cycleClass).val *
      rootFixingCycleClassFixedCount vertices root family (labels.backward (labels.forward cycleClass))
  rw [labels.left_inverse, root_fixing_cycle_partition_value, root_fixing_cycle_class_weight]

theorem root_exit_graph_cycle_partition_sum (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) :
    ((rootExitFixingCycleClassListing vertices root exit).elements.map (fun cycleClass =>
      rootExitFixingCycleClassWeight vertices root exit cycleClass *
        rootExitFixingCycleClassFixedCount vertices root exit family cycleClass)).sum =
      ((rootExitFixingCyclePartitionListing vertices root exit).elements.map (fun partition =>
        permutationCycleInventoryWeight
            (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)) partition.val *
          rootExitFixingCyclePartitionFixedCount vertices root exit family partition)).sum := by
  let labels := rootExitFixingCycleClassPartitionLabels vertices root exit
  apply weighted_sum_relabel (rootExitFixingCycleClassListing vertices root exit)
    (rootExitFixingCyclePartitionListing vertices root exit) labels
  intro cycleClass
  change rootExitFixingCycleClassWeight vertices root exit cycleClass *
      rootExitFixingCycleClassFixedCount vertices root exit family cycleClass =
    permutationCycleInventoryWeight
        (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit))
        (labels.forward cycleClass).val *
      rootExitFixingCycleClassFixedCount vertices root exit family (labels.backward (labels.forward cycleClass))
  rw [labels.left_inverse, root_exit_fixing_cycle_partition_value, root_exit_fixing_cycle_class_weight]

theorem rooted_graph_cycle_partition_burnside (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) :
    (rootedGraphFamilyOrbitListing vertices root family).elements.length =
      ((rootFixingCyclePartitionListing vertices root).elements.map (fun partition =>
        permutationCycleInventoryWeight (markedComplementListing vertices (fun vertex => vertex = root)) partition.val *
          rootFixingCyclePartitionFixedCount vertices root family partition)).sum /
            Factorial (vertices.elements.length - 1) := by
  rw [rooted_graph_cycle_class_burnside vertices root family stable,
    rooted_graph_cycle_partition_sum vertices root family]

theorem root_exit_graph_cycle_partition_burnside (vertices : FiniteListing V) (root exit : V) (away : exit ≠ root)
    (family : (V → V → Prop) → Prop) (stable : RootExitRelabelingStable root exit family) :
    (rootExitGraphFamilyOrbitListing vertices root exit family).elements.length =
      ((rootExitFixingCyclePartitionListing vertices root exit).elements.map (fun partition =>
        permutationCycleInventoryWeight
            (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)) partition.val *
          rootExitFixingCyclePartitionFixedCount vertices root exit family partition)).sum /
            Factorial (vertices.elements.length - 2) := by
  rw [root_exit_graph_cycle_class_burnside vertices root exit away family stable,
    root_exit_graph_cycle_partition_sum vertices root exit family]

end ReducibleFlow.Formal

