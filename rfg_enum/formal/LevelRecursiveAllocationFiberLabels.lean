module
public import LevelRefinedSourceExecutableOwnConvolution

@[expose] public section

/-! ORIGINAL signature-allocation fibers have exactly the joined slot
labels and designated roots. Both label maps preserve literal vertices. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

noncomputable def levelRecursiveAllocationIndexed (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) : LevelCompleteIndexedPartition V h marks children ret c :=
  (levelCompleteIndexedAllocationLabels colors).backward allocation

noncomputable def levelRecursiveAllocationRoot (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) :
    LevelPartialRoot (levelRecursiveAllocationIndexed colors allocation).val.partition :=
  levelIndexedPartialRootLabel (levelRecursiveAllocationIndexed colors allocation).val i

theorem level_recursive_allocation_root_value (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) :
    (levelRecursiveAllocationRoot colors allocation i).val = (allocation.val i).root := rfl

theorem level_recursive_allocation_fiber_joined (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) (vertex : V) :
    (levelRecursiveAllocationIndexed colors allocation).val.partition.owner vertex =
      some (levelRecursiveAllocationRoot colors allocation i).val ↔
      levelColoredSlotJoinedLabels (allocation.val i) vertex := by
  let pointed := levelOrderedColoredSlotsJoin colors allocation
  change (levelOrderedSlotPartition pointed.val.val.1 pointed.val.val.2 pointed.val.property).owner vertex =
    some (pointed.val.val.2 i) ↔ pointed.val.val.1 i vertex
  exact level_ordered_slot_partition_fiber_iff pointed.val.val.1 pointed.val.val.2 pointed.val.property i vertex

noncomputable def levelRecursiveAllocationFiberLabels (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) :
    LabelIso (LevelPartialFiber (levelRecursiveAllocationIndexed colors allocation).val.partition
      (levelRecursiveAllocationRoot colors allocation i))
      {vertex : V // levelColoredSlotJoinedLabels (allocation.val i) vertex} where
  forward := fun vertex => ⟨vertex.val, (level_recursive_allocation_fiber_joined colors allocation i vertex.val).mp vertex.property⟩
  backward := fun vertex => ⟨vertex.val, (level_recursive_allocation_fiber_joined colors allocation i vertex.val).mpr vertex.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem level_recursive_allocation_fiber_label_size (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) :
    (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition
      (levelRecursiveAllocationRoot colors allocation i)).elements.length =
      selectionSize listing.elements (levelColoredSlotJoinedLabels (allocation.val i)) := by
  classical
  rw [levelPartialFiberListing, selection_size_listing]
  congr 1
  funext vertex
  exact propext (level_recursive_allocation_fiber_joined colors allocation i vertex)

theorem level_recursive_allocation_fiber_color_size (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) (color : V → Prop) :
    selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition
      (levelRecursiveAllocationRoot colors allocation i)).elements (fun vertex => color vertex.val) =
      selectionSize listing.elements (fun vertex => levelColoredSlotJoinedLabels (allocation.val i) vertex ∧ color vertex) := by
  classical
  have count := contained_selection_size listing
    (S := fun vertex => (levelRecursiveAllocationIndexed colors allocation).val.partition.owner vertex =
      some (levelRecursiveAllocationRoot colors allocation i).val)
    (P := fun vertex => levelColoredSlotJoinedLabels (allocation.val i) vertex ∧ color vertex)
    (fun vertex selected => (level_recursive_allocation_fiber_joined colors allocation i vertex).mpr selected.1)
  have tests : subsetRestriction (fun vertex => (levelRecursiveAllocationIndexed colors allocation).val.partition.owner vertex =
      some (levelRecursiveAllocationRoot colors allocation i).val)
      (fun vertex => levelColoredSlotJoinedLabels (allocation.val i) vertex ∧ color vertex) =
      (fun vertex : LevelPartialFiber (levelRecursiveAllocationIndexed colors allocation).val.partition
        (levelRecursiveAllocationRoot colors allocation i) => color vertex.val) := by
    funext vertex
    exact propext ⟨And.right, fun hit => ⟨(level_recursive_allocation_fiber_joined colors allocation i vertex.val).mp vertex.property, hit⟩⟩
  rw [tests] at count
  exact count

end ReducibleFlow.Formal

