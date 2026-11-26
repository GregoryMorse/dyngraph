module
public import LevelNamedCanonicalInputLabels

@[expose] public section

/-! BOTH entire arbitrary-input/canonical graph maps align EACH supplied
named child and preserve its FULL getters, all spec clauses and literal q. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelNamedCanonicalGraphLabels (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    LabelIso (LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelCanonicalChildWordGraph (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome) :=
  levelMarkedFlatGraphRelabelLabels listing
    (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome) (levelNamedCanonicalInputLabels listing colors indexing)
    h (levelNumericInputEntry (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome)
    (fun vertex => marks vertex ∨ children vertex) (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    ret (levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome)
    (level_named_canonical_input_entry listing colors indexing)
    (fun vertex => or_congr (level_named_canonical_input_marks listing colors indexing vertex)
      (level_named_canonical_input_children listing colors indexing vertex))
    (level_named_canonical_input_return listing colors indexing)

theorem level_named_canonical_graph_child_getters (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret)
    (child : Fin (selectionSize listing.elements children)) :
    (bipartiteOutDegree (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome)
      ((levelNamedCanonicalGraphLabels listing colors indexing).forward graph).val
      (levelNumericChildVertex (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome child),
      levelActualReturnShot ((levelNamedCanonicalGraphLabels listing colors indexing).forward graph).val
        (levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome)
        (levelNumericChildVertex (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome child)) =
            (bipartiteOutDegree listing graph.val (indexing.forward child).val,
              levelActualReturnShot graph.val ret (indexing.forward child).val) := by
  let labels := levelNamedCanonicalInputLabels listing colors indexing
  let iso := transportedRelationIso labels graph.val
  have degree := level_actual_full_degree_iso listing
    (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome) iso (indexing.forward child).val
  change bipartiteOutDegree (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks)
    (selectionSize listing.elements children) ret.isSome)
    ((levelNamedCanonicalGraphLabels listing colors indexing).forward graph).val
    (labels.forward (indexing.forward child).val) = _ at degree
  rw [level_named_canonical_input_child] at degree
  have shot := level_actual_return_shot_iso iso ret (indexing.forward child).val
  change levelActualReturnShot ((levelNamedCanonicalGraphLabels listing colors indexing).forward graph).val
    (ret.map labels.forward) (labels.forward (indexing.forward child).val) = _ at shot
  rw [level_named_canonical_input_return, level_named_canonical_input_child] at shot
  exact Prod.ext degree shot

theorem level_named_canonical_graph_return_getter (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret) :
    levelActualReturnInDegree (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome)
      ((levelNamedCanonicalGraphLabels listing colors indexing).forward graph).val
      (levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome) = levelActualReturnInDegree listing graph.val ret :=
  level_marked_graph_relabel_return_key listing
    (levelNumericInputListing (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome) (levelNamedCanonicalInputLabels listing colors indexing)
    h (levelNumericInputEntry (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome)
    (fun vertex => marks vertex ∨ children vertex) (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    ret (levelNumericInputReturn (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome)
    (level_named_canonical_input_entry listing colors indexing)
    (fun vertex => or_congr (level_named_canonical_input_marks listing colors indexing vertex)
      (level_named_canonical_input_children listing colors indexing vertex))
    (level_named_canonical_input_return listing colors indexing) graph

end ReducibleFlow.Formal

