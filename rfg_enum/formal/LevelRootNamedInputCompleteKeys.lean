module
public import LevelNamedInputNativeTotals

@[expose] public section

/-! Root levels use the ORIGINAL degree-only named key. BOTH complete
source/unique degree-word-fiber maps include every original graph once. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelActualRootChildDegreeInputKey (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} (graph : LevelMarkedFlatGraph V h seeds none) :
    Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1) :=
  fun child => (levelActualNamedChildInputKey listing indexing graph).1 child |>.1

theorem level_actual_root_child_degree_input_key_selection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} (graph : LevelMarkedFlatGraph V h seeds none)
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1)) :
    levelActualRootChildDegreeInputKey listing indexing graph = degrees ↔
      LevelRootNamedChildInputSelection listing indexing degrees graph := by
  constructor
  · intro same child
    exact congrArg Fin.val (congrFun same child)
  · intro selected
    funext child
    exact Fin.ext (selected child)

abbrev LevelRootNamedInputKeyFiber (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1)) :=
  {graph : LevelMarkedFlatGraph V h seeds none // levelActualRootChildDegreeInputKey listing indexing graph = degrees}

noncomputable def levelRootNamedInputKeyFiberListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1)) :
    FiniteListing (LevelRootNamedInputKeyFiber listing h seeds children indexing degrees) :=
  subtypeListing (levelMarkedFlatGraphListing listing h seeds none) _

noncomputable def levelRootNamedInputCompleteKeyListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    FiniteListing (Sigma (LevelRootNamedInputKeyFiber listing h seeds children indexing)) :=
  sigmaListing (levelRootNativeDegreeWordListing listing.elements.length (selectionSize listing.elements children))
    (levelRootNamedInputKeyFiberListing listing h seeds children indexing)

noncomputable def levelRootNamedInputCompleteKeyLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    LabelIso (LevelMarkedFlatGraph V h seeds none) (Sigma (LevelRootNamedInputKeyFiber listing h seeds children indexing)) where
  forward := fun graph => ⟨levelActualRootChildDegreeInputKey listing indexing graph, ⟨graph, rfl⟩⟩
  backward := fun indexed => indexed.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨degrees, graph, same⟩
    cases same
    rfl

noncomputable def levelRootNamedInputKeyGetterLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (degrees : Fin (selectionSize listing.elements children) → Fin (listing.elements.length - 1 + 1)) :
    LabelIso (LevelRootNamedInputKeyFiber listing h seeds children indexing degrees)
      {graph : LevelMarkedFlatGraph V h seeds none // LevelRootNamedChildInputSelection listing indexing degrees graph} where
  forward := fun graph => ⟨graph.val, (level_actual_root_child_degree_input_key_selection listing indexing graph.val degrees).mp graph.property⟩
  backward := fun graph => ⟨graph.val, (level_actual_root_child_degree_input_key_selection listing indexing graph.val degrees).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_root_named_input_complete_key_sum (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h seeds none⟩ =
      ((levelRootNativeDegreeWordListing listing.elements.length (selectionSize listing.elements children)).elements.map
        (fun degrees => finiteCardinality ⟨levelRootNamedInputKeyFiberListing listing h seeds children indexing degrees⟩)).sum := by
  let labels := levelRootNamedInputCompleteKeyLabels listing h seeds children indexing
  have source := cardinality_bijection ⟨levelMarkedFlatGraphListing listing h seeds none⟩
    ⟨levelRootNamedInputCompleteKeyListing listing h seeds children indexing⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact source.trans (cardinality_sigma
    (levelRootNativeDegreeWordListing listing.elements.length (selectionSize listing.elements children))
    (fun degrees => ⟨levelRootNamedInputKeyFiberListing listing h seeds children indexing degrees⟩)
    ⟨levelRootNamedInputCompleteKeyListing listing h seeds children indexing⟩)

end ReducibleFlow.Formal

