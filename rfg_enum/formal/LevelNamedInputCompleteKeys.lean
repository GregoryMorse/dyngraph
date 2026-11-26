module
public import LevelNamedRootReturnInputBridges

@[expose] public section

/-! Every ORIGINAL labeled input graph has its complete bounded named key.
BOTH original graph/unique named-key-fiber maps give the whole source sum. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelActualNamedChildInputKey (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1) :=
  (fun child =>
    (⟨bipartiteOutDegree listing graph.val (indexing.forward child).val,
      Nat.lt_succ_of_le (level_loopless_full_degree_bound listing graph.val graph.property.loopless _)⟩,
      levelActualReturnShot graph.val ret (indexing.forward child).val),
    ⟨levelActualReturnInDegree listing graph.val ret,
      Nat.lt_succ_of_le (level_loopless_return_indegree_bound listing graph.val graph.property.loopless ret)⟩)

theorem level_actual_named_child_input_key_selection (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret)
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :
    levelActualNamedChildInputKey listing indexing graph = key ↔
      LevelNamedChildInputSelection listing indexing ret key.1 key.2.val graph := by
  constructor
  · intro same
    refine ⟨?_, congrArg (fun value => value.2.val) same⟩
    intro child
    exact congrArg (fun value => ((value.1 child).1.val, (value.1 child).2)) same
  · rintro ⟨children, returned⟩
    apply Prod.ext
    · funext child
      apply Prod.ext
      · apply Fin.ext
        exact congrArg (fun value : Nat × Bool => value.1) (children child)
      · exact congrArg (fun value : Nat × Bool => value.2) (children child)
    · exact Fin.ext returned

abbrev LevelNamedInputKeyFiber (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :=
  {graph : LevelMarkedFlatGraph V h seeds ret // levelActualNamedChildInputKey listing indexing graph = key}

noncomputable def levelNamedInputKeyFiberListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1)) :
    FiniteListing (LevelNamedInputKeyFiber listing h seeds children ret indexing key) :=
  subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) _

noncomputable def levelNamedInputCompleteKeyListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    FiniteListing (Sigma (LevelNamedInputKeyFiber listing h seeds children ret indexing)) :=
  sigmaListing (levelReturnNativeNamedKeyListing (listing.elements.length - 1) (selectionSize listing.elements children))
    (levelNamedInputKeyFiberListing listing h seeds children ret indexing)

noncomputable def levelNamedInputCompleteKeyLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    LabelIso (LevelMarkedFlatGraph V h seeds ret) (Sigma (LevelNamedInputKeyFiber listing h seeds children ret indexing)) where
  forward := fun graph => ⟨levelActualNamedChildInputKey listing indexing graph, ⟨graph, rfl⟩⟩
  backward := fun indexed => indexed.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨key, graph, same⟩
    cases same
    rfl

theorem level_named_input_complete_key_sum (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h seeds ret⟩ =
      ((levelReturnNativeNamedKeyListing (listing.elements.length - 1) (selectionSize listing.elements children)).elements.map
        (fun key => finiteCardinality ⟨levelNamedInputKeyFiberListing listing h seeds children ret indexing key⟩)).sum := by
  let labels := levelNamedInputCompleteKeyLabels listing h seeds children ret indexing
  have source := cardinality_bijection ⟨levelMarkedFlatGraphListing listing h seeds ret⟩
    ⟨levelNamedInputCompleteKeyListing listing h seeds children ret indexing⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact source.trans (cardinality_sigma
    (levelReturnNativeNamedKeyListing (listing.elements.length - 1) (selectionSize listing.elements children))
    (fun key => ⟨levelNamedInputKeyFiberListing listing h seeds children ret indexing key⟩)
    ⟨levelNamedInputCompleteKeyListing listing h seeds children ret indexing⟩)

end ReducibleFlow.Formal

