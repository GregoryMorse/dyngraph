module
public import LevelMarkedFiniteKeyFiberRelabeling

@[expose] public section

/-! Five exact ORIGINAL recursive input colors: entry, physical return,
marks, children and ordinary fillers. Their budgets are derived from input data. -/
namespace ReducibleFlow.Formal

abbrev LevelNumericInputColor := Sum Bool (Option Bool)

universe u
variable {V : Type u}
open Classical

noncomputable def levelMarkedInputColor (h : V) (marks children : V → Prop) (ret : Option V) (vertex : V) : LevelNumericInputColor :=
  if vertex = h then .inl false else if ret = some vertex then .inl true else
    if marks vertex then .inr (some false) else if children vertex then .inr (some true) else .inr none

theorem level_marked_input_color_entry (h : V) (marks children : V → Prop) (ret : Option V) (vertex : V) :
    levelMarkedInputColor h marks children ret vertex = .inl false ↔ vertex = h := by
  by_cases entry : vertex = h <;> by_cases returned : ret = some vertex <;>
    by_cases marked : marks vertex <;> by_cases child : children vertex <;>
    simp [levelMarkedInputColor, entry, returned, marked, child]

theorem level_marked_input_color_return {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (vertex : V) :
    levelMarkedInputColor h marks children ret vertex = .inl true ↔ ret = some vertex := by
  by_cases entry : vertex = h
  · subst vertex
    have nonreturn : ret ≠ some h := fun returned => (colors.properReturn h returned).1 rfl
    simp [levelMarkedInputColor, nonreturn]
  · by_cases returned : ret = some vertex <;> by_cases marked : marks vertex <;> by_cases child : children vertex <;>
      simp [levelMarkedInputColor, entry, returned, marked, child]

theorem level_marked_input_color_mark {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (vertex : V) :
    levelMarkedInputColor h marks children ret vertex = .inr (some false) ↔ marks vertex := by
  by_cases marked : marks vertex
  · have nonentry := colors.markNonroot vertex marked
    have nonreturn : ret ≠ some vertex := fun returned => (colors.properReturn vertex returned).2.1 marked
    simp [levelMarkedInputColor, marked, nonentry, nonreturn]
  · by_cases entry : vertex = h <;> by_cases returned : ret = some vertex <;> by_cases child : children vertex <;>
      simp_all [levelMarkedInputColor]

theorem level_marked_input_color_child {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (vertex : V) :
    levelMarkedInputColor h marks children ret vertex = .inr (some true) ↔ children vertex := by
  by_cases child : children vertex
  · have nonentry := colors.childNonroot vertex child
    have nonreturn : ret ≠ some vertex := fun returned => (colors.properReturn vertex returned).2.2 child
    have nonmark : ¬ marks vertex := fun marked => colors.disjoint vertex marked child
    simp [levelMarkedInputColor, child, nonentry, nonreturn, nonmark]
  · by_cases entry : vertex = h <;> by_cases returned : ret = some vertex <;> by_cases marked : marks vertex <;>
      simp_all [levelMarkedInputColor]

theorem level_marked_input_color_filler (h : V) (marks children : V → Prop) (ret : Option V) (vertex : V) :
    levelMarkedInputColor h marks children ret vertex = .inr none ↔ LevelOrdinaryFiller h marks children ret vertex := by
  by_cases entry : vertex = h <;> by_cases returned : ret = some vertex <;>
    by_cases marked : marks vertex <;> by_cases child : children vertex <;>
    simp [levelMarkedInputColor, LevelOrdinaryFiller, entry, returned, marked, child]

theorem level_marked_input_label_budget (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) :
    listing.elements.length - 1 = selectionSize listing.elements marks + selectionSize listing.elements children + bitValue ret.isSome +
      selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) := by
  have full := level_disjoint_colored_label_size listing.elements marks children (fun vertex => ret = some vertex)
    colors.disjoint (fun vertex returned => (colors.properReturn vertex returned).2)
  rw [level_optional_return_label_count] at full
  let uncolored := fun vertex => ¬ marks vertex ∧ ¬ children vertex ∧ ¬ ret = some vertex
  have split := selection_size_test_partition listing.elements uncolored (fun vertex => vertex = h)
  have atEntry : uncolored h := ⟨fun marked => colors.markNonroot h marked rfl,
    fun child => colors.childNonroot h child rfl, fun returned => (colors.properReturn h returned).1 rfl⟩
  have pointTest : (fun vertex => vertex = h ∧ uncolored vertex) = (fun vertex => vertex = h) := by
    funext vertex
    exact propext ⟨And.left, fun same => ⟨same, same.symm ▸ atEntry⟩⟩
  rw [pointTest] at split
  have single := selection_size_at_point listing h (fun _ => True)
  have one : selectionSize listing.elements (fun vertex => vertex = h) = 1 := by
    simpa only [and_true, decide_true, bitValue] using single
  rw [one] at split
  have outside : (fun vertex => ¬ vertex = h ∧ uncolored vertex) = LevelOrdinaryFiller h marks children ret := rfl
  rw [outside] at split
  change listing.elements.length = selectionSize listing.elements marks + selectionSize listing.elements children + bitValue ret.isSome +
    selectionSize listing.elements uncolored at full
  omega

theorem level_marked_input_filler_budget (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) :
    selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) = listing.elements.length - 1 -
      selectionSize listing.elements marks - selectionSize listing.elements children - bitValue ret.isSome := by
  have budget := level_marked_input_label_budget listing colors
  omega

theorem level_marked_input_numeric_guard (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) :
    selectionSize listing.elements marks + selectionSize listing.elements children + bitValue ret.isSome ≤ listing.elements.length - 1 := by
  have budget := level_marked_input_label_budget listing colors
  omega

end ReducibleFlow.Formal

