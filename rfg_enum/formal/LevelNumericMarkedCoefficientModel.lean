module
public import LevelMarkedCanonicalInputLabels

@[expose] public section

/-! Canonical numeric coefficients count the FULL ORIGINAL graph family.
These mathematical counts specify recursive inputs; they are not a native evaluator. -/
namespace ReducibleFlow.Formal

noncomputable def levelNumericMarkedCoefficient (dimension markBudget childBudget : Nat) (returned : Bool)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) : Nat :=
  if markBudget + childBudget + bitValue returned ≤ dimension then
    finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing dimension markBudget childBudget returned)
        (levelNumericInputEntry dimension markBudget childBudget returned)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn dimension markBudget childBudget returned))
      (fun graph => levelActualRefinedKeySelection (levelNumericInputListing dimension markBudget childBudget returned)
        (levelNumericInputEntry dimension markBudget childBudget returned) LevelNumericInputChild
        (levelNumericInputReturn dimension markBudget childBudget returned) entryKey childHistogram returnIn graph.val)⟩
  else 0

theorem level_numeric_marked_coefficient_wrong_budget (dimension markBudget childBudget : Nat) (returned : Bool)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
    (outside : dimension < markBudget + childBudget + bitValue returned) :
    levelNumericMarkedCoefficient dimension markBudget childBudget returned entryKey childHistogram returnIn = 0 := by
  rw [levelNumericMarkedCoefficient, ite_eq_right (by omega)]

universe u
variable {V : Type u}

noncomputable def levelMarkedCanonicalGraphLabels (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) :
    LabelIso (LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelMarkedFlatGraph
        (LevelNumericInputVertex (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
        (levelNumericInputEntry (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)) :=
  levelMarkedFlatGraphRelabelLabels listing
    (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
    (levelMarkedCanonicalInputLabels listing colors).val h
    (levelNumericInputEntry (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
    (fun vertex => marks vertex ∨ children vertex) (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex) ret
    (levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
    (level_marked_canonical_input_entry listing colors)
    (fun vertex => or_congr (level_marked_canonical_input_marks listing colors vertex) (level_marked_canonical_input_children listing colors vertex))
    (level_marked_canonical_input_return listing colors)

theorem level_marked_input_coefficient_count (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (fun graph => levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn graph.val)⟩ =
      levelNumericMarkedCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome entryKey childHistogram returnIn := by
  rw [levelNumericMarkedCoefficient, ite_eq_left (level_marked_input_numeric_guard listing colors)]
  exact level_marked_flat_selected_count_relabel listing
    (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
    (levelMarkedCanonicalInputLabels listing colors).val h
    (levelNumericInputEntry (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
    (fun vertex => marks vertex ∨ children vertex) (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex) ret
    (levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
    (level_marked_canonical_input_entry listing colors)
    (fun vertex => or_congr (level_marked_canonical_input_marks listing colors vertex) (level_marked_canonical_input_children listing colors vertex))
    (level_marked_canonical_input_return listing colors) children LevelNumericInputChild
    (level_marked_canonical_input_children listing colors) entryKey childHistogram returnIn

end ReducibleFlow.Formal

