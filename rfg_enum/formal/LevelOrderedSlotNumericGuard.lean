module
public import LevelOrderedSlotColorExhaustion

@[expose] public section

/-! An executable source-allocation guard, proved equivalent to complete
original mark/child coverage and physical-return disjointness. This is
not an applied clarification of the manuscript's printed master range. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

def levelOrderedSlotBudgetGuard (mu chi : Nat) (present : Bool)
    (markCounts childCounts : List Nat) (absorbed : List Bool) : Bool :=
  decide (markCounts.sum = mu) && decide (childCounts.sum = chi) &&
    decide ((absorbed.map bitValue).sum ≤ bitValue present)

theorem level_ordered_slot_budget_guard_iff (mu chi : Nat) (present : Bool)
    (markCounts childCounts : List Nat) (absorbed : List Bool) :
    levelOrderedSlotBudgetGuard mu chi present markCounts childCounts absorbed = true ↔
    markCounts.sum = mu ∧ childCounts.sum = chi ∧ (absorbed.map bitValue).sum ≤ bitValue present := by
  simp [levelOrderedSlotBudgetGuard, and_assoc]

variable (colors : LevelSlotColorSpec h marks children ret) (listing : FiniteListing V)
  (data : Fin c → LevelColoredSlotData h marks children ret)

include colors in
theorem level_ordered_slot_complete_numeric_guard_iff :
    (LevelOrderedSlotJoinedDisjoint data ∧
      LevelOrderedSlotSeedCoverage (fun i => levelColoredSlotJoinedLabels (data i)) marks children) ↔
    LevelOrderedSlotColorDisjoint data ∧
    levelOrderedSlotBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
      ((finListing c).elements.map (fun i => selectionSize listing.elements (data i).markLabels))
      ((finListing c).elements.map (fun i => selectionSize listing.elements (data i).childLabels))
      ((finListing c).elements.map (fun i => (data i).absorbed)) = true := by
  rw [level_ordered_slot_budget_guard_iff]
  have flags : (((finListing c).elements.map (fun i => (data i).absorbed)).map bitValue).sum =
      levelOrderedSlotAbsorbedCount data := by rw [List.map_map]; rfl
  rw [flags]
  constructor
  · rintro ⟨joined, covered⟩
    have disjoint := level_ordered_slot_joined_color_disjoint data joined
    have counts := (level_ordered_slot_seed_exhaustion_iff colors listing data disjoint).mp covered
    exact ⟨disjoint, counts.1.symm, counts.2.symm,
      (level_ordered_slot_joined_numeric_disjoint_iff data colors).mp joined |>.2⟩
  · rintro ⟨disjoint, marked, child, returns⟩
    exact ⟨(level_ordered_slot_joined_numeric_disjoint_iff data colors).mpr ⟨disjoint, returns⟩,
      (level_ordered_slot_seed_exhaustion_iff colors listing data disjoint).mpr ⟨marked.symm, child.symm⟩⟩

end ReducibleFlow.Formal

