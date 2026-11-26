module
public import LevelNumericInputCarrier

@[expose] public section

/-! BOTH original-input/canonical-numeric-carrier label maps are built
from exact color counts. Entry, marks, children and physical return are preserved. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
open Classical

theorem level_marked_input_color_fiber_size (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (color : LevelNumericInputColor) :
    (tagFiberListing listing (levelMarkedInputColor h marks children ret) color).elements.length =
      levelNumericInputPopulation (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome color := by
  change (subtypeListing listing (fun vertex => levelMarkedInputColor h marks children ret vertex = color)).elements.length = _
  rw [selection_size_listing]
  cases color with
  | inl flag =>
      cases flag with
      | false =>
          have tests : (fun vertex => levelMarkedInputColor h marks children ret vertex = .inl false) = (fun vertex => vertex = h) :=
            funext (fun vertex => propext (level_marked_input_color_entry h marks children ret vertex))
          rw [tests]
          have single := selection_size_at_point listing h (fun _ => True)
          simpa only [levelNumericInputPopulation, and_true, decide_true, bitValue] using single
      | true =>
          have tests : (fun vertex => levelMarkedInputColor h marks children ret vertex = .inl true) = (fun vertex => ret = some vertex) :=
            funext (fun vertex => propext (level_marked_input_color_return colors vertex))
          rw [tests]
          exact level_optional_return_label_count listing ret
  | inr value =>
      cases value with
      | none =>
          have tests : (fun vertex => levelMarkedInputColor h marks children ret vertex = .inr none) = LevelOrdinaryFiller h marks children ret :=
            funext (fun vertex => propext (level_marked_input_color_filler h marks children ret vertex))
          rw [tests]
          exact level_marked_input_filler_budget listing colors
      | some flag =>
          cases flag with
          | false =>
              have tests : (fun vertex => levelMarkedInputColor h marks children ret vertex = .inr (some false)) = marks :=
                funext (fun vertex => propext (level_marked_input_color_mark colors vertex))
              rw [tests]
              rfl
          | true =>
              have tests : (fun vertex => levelMarkedInputColor h marks children ret vertex = .inr (some true)) = children :=
                funext (fun vertex => propext (level_marked_input_color_child colors vertex))
              rw [tests]
              rfl

noncomputable def levelMarkedCanonicalInputLabels (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) :
    ColoredLabelIso (levelMarkedInputColor h marks children ret)
      (fun vertex : LevelNumericInputVertex (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome => vertex.fst) :=
  equalColorSizeLabels listing (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks)
    (selectionSize listing.elements children) ret.isSome) (levelMarkedInputColor h marks children ret) (fun vertex => vertex.fst)
    (fun color => (level_marked_input_color_fiber_size listing colors color).trans
      (level_numeric_input_color_fiber_size _ _ _ _ color).symm)

theorem level_marked_canonical_input_entry (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) :
    (levelMarkedCanonicalInputLabels listing colors).val.forward h =
      levelNumericInputEntry (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome := by
  apply level_numeric_input_entry_unique
  exact ((levelMarkedCanonicalInputLabels listing colors).property h).trans
    ((level_marked_input_color_entry h marks children ret h).mpr rfl)

theorem level_marked_canonical_input_marks (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (vertex : V) :
    LevelNumericInputMark ((levelMarkedCanonicalInputLabels listing colors).val.forward vertex) ↔ marks vertex := by
  change ((levelMarkedCanonicalInputLabels listing colors).val.forward vertex).fst = .inr (some false) ↔ marks vertex
  have coordinate : ((levelMarkedCanonicalInputLabels listing colors).val.forward vertex).fst =
      levelMarkedInputColor h marks children ret vertex := (levelMarkedCanonicalInputLabels listing colors).property vertex
  rw [coordinate]
  exact level_marked_input_color_mark colors vertex

theorem level_marked_canonical_input_children (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (vertex : V) :
    LevelNumericInputChild ((levelMarkedCanonicalInputLabels listing colors).val.forward vertex) ↔ children vertex := by
  change ((levelMarkedCanonicalInputLabels listing colors).val.forward vertex).fst = .inr (some true) ↔ children vertex
  have coordinate : ((levelMarkedCanonicalInputLabels listing colors).val.forward vertex).fst =
      levelMarkedInputColor h marks children ret vertex := (levelMarkedCanonicalInputLabels listing colors).property vertex
  rw [coordinate]
  exact level_marked_input_color_child colors vertex

theorem level_marked_canonical_input_return (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) :
    ret.map (levelMarkedCanonicalInputLabels listing colors).val.forward =
      levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome := by
  cases ret with
  | none => rfl
  | some vertex =>
      apply Eq.symm
      apply (level_numeric_input_return_color _ _ _ true _).mpr
      exact ((levelMarkedCanonicalInputLabels listing colors).property vertex).trans
        ((level_marked_input_color_return colors vertex).mpr rfl)

end ReducibleFlow.Formal

