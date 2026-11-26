module
public import LevelRecursiveAllocationFiberLabels

@[expose] public section

/-! Original signature dimensions and root-removed mark/child budgets
are EXACT counts on the actual recursive input fibers. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
open Classical

theorem level_recursive_color_without_root_size (listing : FiniteListing V) (root : V) (color : V → Prop) :
    selectionSize listing.elements (fun vertex => color vertex ∧ vertex ≠ root) =
      selectionSize listing.elements color - bitValue (decide (color root)) := by
  have split := selection_size_test_partition listing.elements color (fun vertex => vertex = root)
  rw [selection_size_at_point] at split
  have tests : (fun vertex => ¬ vertex = root ∧ color vertex) = (fun vertex => color vertex ∧ vertex ≠ root) :=
    funext (fun _ => propext and_comm)
  rw [tests] at split
  omega

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

theorem level_recursive_signature_fiber_size (i : Fin c) :
    (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (levelRecursiveAllocationRoot colors allocation.val i)).elements.length = (signatures i).size := by
  rw [level_recursive_allocation_fiber_label_size]
  exact (allocation.property i).2

theorem level_recursive_signature_mark_size (i : Fin c) :
    selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (levelRecursiveAllocationRoot colors allocation.val i)).elements (fun vertex => marks vertex.val) = (signatures i).markCount := by
  rw [level_recursive_allocation_fiber_color_size]
  have tests : (fun vertex => levelColoredSlotJoinedLabels (allocation.val.val i) vertex ∧ marks vertex) =
      (allocation.val.val i).markLabels :=
    funext (fun vertex => propext (level_colored_slot_join_marked colors (allocation.val.val i) vertex))
  rw [tests]
  exact (allocation.property i).1.markSize

theorem level_recursive_signature_child_size (i : Fin c) :
    selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (levelRecursiveAllocationRoot colors allocation.val i)).elements (fun vertex => children vertex.val) = (signatures i).childCount := by
  rw [level_recursive_allocation_fiber_color_size]
  have tests : (fun vertex => levelColoredSlotJoinedLabels (allocation.val.val i) vertex ∧ children vertex) =
      (allocation.val.val i).childLabels :=
    funext (fun vertex => propext (level_colored_slot_join_child colors (allocation.val.val i) vertex))
  rw [tests]
  exact (allocation.property i).1.childSize

theorem level_recursive_signature_root_mark (i : Fin c) :
    marks (levelRecursiveAllocationRoot colors allocation.val i).val ↔ (signatures i).rootColor = .mark := by
  rw [level_recursive_allocation_root_value]
  have rootColor := level_slot_root_color_unique colors (allocation.val.val i) (signatures i).rootColor
    (allocation.property i).1.rootColor
  rw [← rootColor]
  change marks (allocation.val.val i).root ↔ levelSlotSelectedColor (allocation.val.val i) (allocation.val.val i).root = .mark
  have selected := level_slot_selected_color_iff colors (allocation.val.val i) (allocation.val.val i).root
    (allocation.val.val i).rootSelected .mark
  have joined := (levelColoredSlotJoin colors (allocation.val.val i)).property.rootMember
  exact ⟨fun hit => selected.mpr ((level_colored_slot_join_marked colors (allocation.val.val i) _).mp ⟨joined, hit⟩),
    fun hit => (allocation.val.val i).markContained _ (selected.mp hit)⟩

theorem level_recursive_signature_root_child (i : Fin c) :
    children (levelRecursiveAllocationRoot colors allocation.val i).val ↔ (signatures i).rootColor = .child := by
  rw [level_recursive_allocation_root_value]
  have rootColor := level_slot_root_color_unique colors (allocation.val.val i) (signatures i).rootColor
    (allocation.property i).1.rootColor
  rw [← rootColor]
  change children (allocation.val.val i).root ↔ levelSlotSelectedColor (allocation.val.val i) (allocation.val.val i).root = .child
  have selected := level_slot_selected_color_iff colors (allocation.val.val i) (allocation.val.val i).root
    (allocation.val.val i).rootSelected .child
  have joined := (levelColoredSlotJoin colors (allocation.val.val i)).property.rootMember
  exact ⟨fun hit => selected.mpr ((level_colored_slot_join_child colors (allocation.val.val i) _).mp ⟨joined, hit⟩),
    fun hit => (allocation.val.val i).childContained _ (selected.mp hit)⟩

theorem level_recursive_signature_removed_mark_size (i : Fin c) :
    selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (levelRecursiveAllocationRoot colors allocation.val i)).elements (fun vertex => marks vertex.val ∧
        vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i)) =
      (signatures i).markCount - bitValue (decide ((signatures i).rootColor = .mark)) := by
  rw [level_recursive_color_without_root_size, level_recursive_signature_mark_size listing colors signatures allocation i]
  apply congrArg (fun flag => (signatures i).markCount - bitValue flag)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact level_recursive_signature_root_mark listing colors signatures allocation i

theorem level_recursive_signature_removed_child_size (i : Fin c) :
    selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (levelRecursiveAllocationRoot colors allocation.val i)).elements (fun vertex => children vertex.val ∧
        vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i)) =
      (signatures i).childCount - bitValue (decide ((signatures i).rootColor = .child)) := by
  rw [level_recursive_color_without_root_size, level_recursive_signature_child_size listing colors signatures allocation i]
  apply congrArg (fun flag => (signatures i).childCount - bitValue flag)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact level_recursive_signature_root_child listing colors signatures allocation i

include listing colors allocation in
theorem level_recursive_signature_size_positive (i : Fin c) : 0 < (signatures i).size := by
  rw [← level_recursive_signature_fiber_size listing colors signatures allocation i]
  exact level_recursive_fiber_size_positive listing _ _

include colors allocation in
theorem level_recursive_signature_size_bound (i : Fin c) : (signatures i).size ≤ listing.elements.length - 1 := by
  rw [← level_recursive_signature_fiber_size listing colors signatures allocation i]
  exact level_recursive_fiber_size_bound listing _ _

include colors allocation in
theorem level_recursive_signature_size_strict_decrease (i : Fin c) :
    (signatures i).size - 1 < listing.elements.length - 1 := by
  rw [← level_recursive_signature_fiber_size listing colors signatures allocation i]
  exact level_recursive_local_key_strict_decrease listing _ _

end ReducibleFlow.Formal

