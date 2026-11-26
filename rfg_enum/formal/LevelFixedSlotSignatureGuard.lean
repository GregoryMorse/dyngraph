module
public import LevelFixedSlotArrayCounts

@[expose] public section

/-! The original global coverage/return guard is constant on every
fixed-signature family, by its actual slot count and bit fields. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

def levelSlotSignatureBudgetGuard (mu chi : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Bool :=
  levelOrderedSlotBudgetGuard mu chi present (signatures.map LevelSlotSignature.markCount)
    (signatures.map LevelSlotSignature.childCount) (signatures.map LevelSlotSignature.absorbed)

theorem level_fixed_slot_array_budget_guard (listing : FiniteListing V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (array : LevelFixedSlotArray listing h marks children ret markPool childPool fillerPool signatures)
    (mu chi : Nat) (present : Bool) :
    levelOrderedSlotBudgetGuard mu chi present
      ((finListing signatures.length).elements.map (fun i => selectionSize listing.elements (array.val i).markLabels))
      ((finListing signatures.length).elements.map (fun i => selectionSize listing.elements (array.val i).childLabels))
      ((finListing signatures.length).elements.map (fun i => (array.val i).absorbed)) =
    levelSlotSignatureBudgetGuard mu chi present signatures := by
  have marked : (finListing signatures.length).elements.map (fun i => selectionSize listing.elements (array.val i).markLabels) =
      signatures.map LevelSlotSignature.markCount := by
    calc
      _ = List.ofFn (fun i : Fin signatures.length => signatures[i.val].markCount) := by
        simp only [finListing, List.finRange, List.map_ofFn, Function.comp_def]
        exact congrArg List.ofFn (funext fun i => (array.property.1 i).1.markSize)
      _ = _ := by
        simpa only [List.map_ofFn, Function.comp_def] using
          congrArg (List.map LevelSlotSignature.markCount) (List.ofFn_getElem (xs := signatures))
  have child : (finListing signatures.length).elements.map (fun i => selectionSize listing.elements (array.val i).childLabels) =
      signatures.map LevelSlotSignature.childCount := by
    calc
      _ = List.ofFn (fun i : Fin signatures.length => signatures[i.val].childCount) := by
        simp only [finListing, List.finRange, List.map_ofFn, Function.comp_def]
        exact congrArg List.ofFn (funext fun i => (array.property.1 i).1.childSize)
      _ = _ := by
        simpa only [List.map_ofFn, Function.comp_def] using
          congrArg (List.map LevelSlotSignature.childCount) (List.ofFn_getElem (xs := signatures))
  have flags : (finListing signatures.length).elements.map (fun i => (array.val i).absorbed) =
      signatures.map LevelSlotSignature.absorbed := by
    calc
      _ = List.ofFn (fun i : Fin signatures.length => signatures[i.val].absorbed) := by
        simp only [finListing, List.finRange, List.map_ofFn, Function.comp_def]
        exact congrArg List.ofFn (funext fun i => (array.property.1 i).1.returnFlag)
      _ = _ := by
        simpa only [List.map_ofFn, Function.comp_def] using
          congrArg (List.map LevelSlotSignature.absorbed) (List.ofFn_getElem (xs := signatures))
  rw [marked, child, flags]
  rfl

theorem level_fixed_slot_array_complete_guard_iff (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (signatures : List LevelSlotSignature)
    (array : LevelFixedSlotArray listing h marks children ret marks children
      (LevelOrdinaryFiller h marks children ret) signatures) :
    (LevelOrderedSlotJoinedDisjoint array.val ∧
      LevelOrderedSlotSeedCoverage (fun i => levelColoredSlotJoinedLabels (array.val i)) marks children) ↔
    levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children)
      ret.isSome signatures = true := by
  rw [level_ordered_slot_complete_numeric_guard_iff colors listing array.val,
    level_fixed_slot_array_budget_guard listing marks children (LevelOrdinaryFiller h marks children ret) signatures array]
  exact ⟨fun complete => complete.2, fun guarded => ⟨array.property.2, guarded⟩⟩

end ReducibleFlow.Formal

