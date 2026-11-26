module
public import LevelOrderedSlotSizeBounds

@[expose] public section

/-! Original ordered source allocations satisfy the exact executable
coverage/return guard and all genuine parent/recursive size bounds. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)

local notation "Ordered" => LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected

theorem level_marked_ordered_allocation_numeric_guard (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    levelOrderedSlotBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
      ((finListing c).elements.map (fun i => selectionSize listing.elements
        ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i).markLabels))
      ((finListing c).elements.map (fun i => selectionSize listing.elements
        ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i).childLabels))
      ((finListing c).elements.map (fun i =>
        ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i).absorbed)) = true := by
  let allocation := levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered
  have valid := (level_ordered_slot_complete_numeric_guard_iff
    (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered) listing allocation.val).mp
    ⟨allocation.property.1, allocation.property.2⟩
  exact valid.2

theorem level_marked_ordered_allocation_return_budget (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    levelOrderedSlotAbsorbedCount
      (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val ≤ bitValue ret.isSome :=
  (level_ordered_slot_joined_numeric_disjoint_iff
    (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val
    (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered)).mp
    (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).property.1 |>.2

theorem level_marked_ordered_allocation_slot_count_bound (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    c ≤ listing.elements.length - 1 :=
  level_ordered_slot_count_bound (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered)
    listing (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val
    (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).property.1

theorem level_marked_ordered_allocation_recursive_size (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) (i : Fin c) :
    (levelPartialFiberListing listing ordered.fst.val.fst
      (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).elements.length - 1 <
        listing.elements.length - 1 := by
  have decreases := level_ordered_slot_recursive_size_decreases
    (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered) listing
    (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val
    (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).property.1 i
  rw [level_marked_ordered_color_allocation_slot listing h marks children ret c selected disjoint ordered i,
    level_marked_ordered_slot_joined_size listing h marks children ret c selected disjoint ordered i] at decreases
  exact decreases

end ReducibleFlow.Formal

