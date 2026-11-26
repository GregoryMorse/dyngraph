module
public import LevelNamedReturnCoordinateCoefficients

@[expose] public section

/-! Every original graph has its unique converted named key. The
complete source/key fibers count the entire paper M and tower M-hat. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelActualNamedReturnCoordinateInputKey (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (hardReturn : Bool) (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1) :=
  let full := levelActualNamedChildInputKey listing indexing graph
  (levelChildWordWithoutReturn full.1,
    ⟨if hardReturn then full.2.val - levelChildDegreeWordShots full.1 else full.2.val, by
      cases hardReturn with
      | false => exact full.2.isLt
      | true => exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) full.2.isLt⟩)

theorem level_actual_named_return_coordinate_child_getters (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (hardReturn : Bool) (graph : LevelMarkedFlatGraph V h seeds ret)
    (child : Fin (selectionSize listing.elements children)) :
    (((levelActualNamedReturnCoordinateInputKey listing indexing hardReturn graph).1 child).1.val,
      ((levelActualNamedReturnCoordinateInputKey listing indexing hardReturn graph).1 child).2) =
        (levelActualNonReturnDegree listing graph.val ret (indexing.forward child).val,
          levelActualReturnShot graph.val ret (indexing.forward child).val) := by
  apply Prod.ext
  · change bipartiteOutDegree listing graph.val (indexing.forward child).val -
      bitValue (levelActualReturnShot graph.val ret (indexing.forward child).val) = _
    have split := level_actual_out_degree_split listing graph.val ret (indexing.forward child).val
    omega
  · rfl

theorem level_actual_named_return_coordinate_return_getter (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (hardReturn : Bool) (graph : LevelMarkedFlatGraph V h seeds ret) :
    (levelActualNamedReturnCoordinateInputKey listing indexing hardReturn graph).2.val =
      (if hardReturn then levelActualHardReturnInDegree listing children graph.val ret
        else levelActualReturnInDegree listing graph.val ret) := by
  have selected := (level_actual_named_child_input_key_selection listing indexing graph
    (levelActualNamedChildInputKey listing indexing graph)).mp rfl
  have shots := level_named_child_return_shots_selected listing indexing
    (levelActualNamedChildInputKey listing indexing graph).1
    (levelActualNamedChildInputKey listing indexing graph).2.val graph selected
  cases hardReturn with
  | false => rfl
  | true =>
    change levelActualReturnInDegree listing graph.val ret -
      levelChildDegreeWordShots (levelActualNamedChildInputKey listing indexing graph).1 = _
    rw [← shots]
    exact (level_actual_hard_return_coordinate listing indexing graph.val ret).symm

theorem level_actual_named_return_coordinate_input_selection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (hardReturn : Bool) (graph : LevelMarkedFlatGraph V h seeds ret)
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :
    levelActualNamedReturnCoordinateInputKey listing indexing hardReturn graph = key ↔
      LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn key.1 key.2.val graph := by
  constructor
  · intro same
    refine ⟨?_, ?_⟩
    · intro child
      exact (level_actual_named_return_coordinate_child_getters listing indexing hardReturn graph child).symm.trans
        (congrArg (fun value => ((value.1 child).1.val, (value.1 child).2)) same)
    · exact (level_actual_named_return_coordinate_return_getter listing indexing hardReturn graph).symm.trans
        (congrArg (fun value => value.2.val) same)
  · rintro ⟨children, returned⟩
    apply Prod.ext
    · funext child
      have getters := (level_actual_named_return_coordinate_child_getters listing indexing hardReturn graph child).trans
        (children child)
      exact Prod.ext (Fin.ext (congrArg (fun value : Nat × Bool => value.1) getters))
        (congrArg (fun value : Nat × Bool => value.2) getters)
    · exact Fin.ext ((level_actual_named_return_coordinate_return_getter listing indexing hardReturn graph).trans returned)

abbrev LevelNamedReturnCoordinateInputFiber (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (hardReturn : Bool)
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :=
  {graph : LevelMarkedFlatGraph V h seeds ret // levelActualNamedReturnCoordinateInputKey listing indexing hardReturn graph = key}

noncomputable def levelNamedReturnCoordinateInputFiberListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (hardReturn : Bool)
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :
    FiniteListing (LevelNamedReturnCoordinateInputFiber listing h seeds children ret indexing hardReturn key) :=
  subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) _

noncomputable def levelNamedReturnCoordinateInputCompleteLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (hardReturn : Bool) :
    LabelIso (LevelMarkedFlatGraph V h seeds ret)
      (Sigma (LevelNamedReturnCoordinateInputFiber listing h seeds children ret indexing hardReturn)) where
  forward := fun graph => ⟨levelActualNamedReturnCoordinateInputKey listing indexing hardReturn graph, ⟨graph, rfl⟩⟩
  backward := fun graph => graph.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨key, graph, same⟩
    cases same
    rfl

theorem level_named_return_coordinate_complete_source_sum (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (hardReturn : Bool) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h seeds ret⟩ =
      ((levelReturnNativeNamedKeyListing (listing.elements.length - 1) (selectionSize listing.elements children)).elements.map
        (fun key => finiteCardinality ⟨levelNamedReturnCoordinateInputFiberListing listing h seeds children ret indexing hardReturn key⟩)).sum := by
  let keys := levelReturnNativeNamedKeyListing (listing.elements.length - 1) (selectionSize listing.elements children)
  let fibers := levelNamedReturnCoordinateInputFiberListing listing h seeds children ret indexing hardReturn
  let labels := levelNamedReturnCoordinateInputCompleteLabels listing h seeds children ret indexing hardReturn
  have counted := cardinality_bijection ⟨levelMarkedFlatGraphListing listing h seeds ret⟩
    ⟨sigmaListing keys fibers⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (cardinality_sigma keys (fun key => ⟨fibers key⟩) ⟨sigmaListing keys fibers⟩)

noncomputable def levelNamedReturnCoordinateFiberGetterLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (hardReturn : Bool)
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :
    LabelIso (LevelNamedReturnCoordinateInputFiber listing h seeds children ret indexing hardReturn key)
      {graph : LevelMarkedFlatGraph V h seeds ret //
        LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn key.1 key.2.val graph} where
  forward := fun graph => ⟨graph.val,
    (level_actual_named_return_coordinate_input_selection listing indexing hardReturn graph.val key).mp graph.property⟩
  backward := fun graph => ⟨graph.val,
    (level_actual_named_return_coordinate_input_selection listing indexing hardReturn graph.val key).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_named_return_coordinate_fiber_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) (hardReturn : Bool)
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :
    finiteCardinality ⟨levelNamedReturnCoordinateInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex)
      children ret indexing hardReturn key⟩ =
        levelNativeNamedReturnCoordinateCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome hardReturn key.1 key.2.val := by
  let labels := levelNamedReturnCoordinateFiberGetterLabels listing h
    (fun vertex => marks vertex ∨ children vertex) children ret indexing hardReturn key
  have counted := cardinality_bijection
    ⟨levelNamedReturnCoordinateInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex)
      children ret indexing hardReturn key⟩
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn key.1 key.2.val)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_named_return_coordinate_input_native_count listing colors indexing hardReturn key.1 key.2.val)

end ReducibleFlow.Formal

