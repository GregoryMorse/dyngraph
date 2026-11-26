module
public import LevelReducedReturnKeyCoordinates

@[expose] public section

/-! Reduced Python G queries count the ENTIRE original getter-selected
family. Both key restoration and graph-fiber maps retain the actual graph. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelActualReducedReturnInputKey (listing : FiniteListing V) (h : V) (children : V → Prop)
    (ret : Option V) (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children) :=
  levelFiniteRefinedReducedReturnKey (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless)

def LevelReducedReturnInputSelection (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))
    (E : V → V → Prop) : Prop :=
  (bipartiteOutDegree listing E h, levelActualReturnShot E ret h) = levelFiniteRefinedEntry key ∧
    (∀ tag, levelActualChildKeyHistogram listing E ret children tag = levelFiniteRefinedHistogram key tag) ∧
      levelActualReducedReturnInDegree listing h children E ret = levelFiniteRefinedReturn key

theorem level_actual_reduced_return_input_selection (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    levelActualReducedReturnInputKey listing h children ret graph = key ↔
      LevelReducedReturnInputSelection listing h children ret key graph.val := by
  have entry := level_actual_finite_refined_entry listing h children ret graph.val graph.property.loopless
  have histogram := level_actual_finite_refined_histogram listing h children ret graph.val graph.property.loopless
  have returned := level_actual_finite_refined_reduced_return_getter listing h nonroot indexing graph
  change levelFiniteRefinedEntry (levelActualReducedReturnInputKey listing h children ret graph) = _ at entry
  change ∀ tag, levelFiniteRefinedHistogram (levelActualReducedReturnInputKey listing h children ret graph) tag = _ at histogram
  constructor
  · intro same
    refine ⟨entry.symm.trans (congrArg levelFiniteRefinedEntry same), ?_,
      returned.symm.trans (congrArg levelFiniteRefinedReturn same)⟩
    intro tag
    exact (histogram tag).symm.trans (congrArg (fun value => levelFiniteRefinedHistogram value tag) same)
  · rintro ⟨entryKey, histogramKey, returnKey⟩
    apply level_finite_refined_key_lift_injective
    · exact entry.trans entryKey
    · intro tag
      exact (histogram tag).trans (histogramKey tag)
    · exact returned.trans returnKey

theorem level_actual_reduced_return_input_supported (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelFiniteRefinedReducedReturnSupport (levelActualReducedReturnInputKey listing h children ret graph) :=
  level_finite_refined_reduce_return_support _ (level_actual_finite_refined_full_return_support listing h nonroot indexing graph)

theorem level_actual_reduced_return_restore_selection (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))
    (supported : LevelFiniteRefinedReducedReturnSupport key) :
    levelActualReducedReturnInputKey listing h children ret graph = key ↔
      levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless =
        levelFiniteRefinedRestoredReturnKey key supported := by
  constructor
  · intro same
    have actualSupport := level_actual_finite_refined_full_return_support listing h nonroot indexing graph
    have restored := (level_finite_refined_restore_reduce_return
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) actualSupport).symm
    apply restored.trans
    change levelFiniteRefinedRestoredReturnKey (levelActualReducedReturnInputKey listing h children ret graph) _ = _
    cases same
    rfl
  · intro same
    exact (congrArg levelFiniteRefinedReducedReturnKey same).trans (level_finite_refined_reduce_restore_return key supported)

abbrev LevelReducedReturnInputFiber (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :=
  {graph : LevelMarkedFlatGraph V h seeds ret // levelActualReducedReturnInputKey listing h children ret graph = key}

noncomputable def levelReducedReturnInputFiberListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    FiniteListing (LevelReducedReturnInputFiber listing h seeds children ret key) :=
  subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) _

noncomputable def levelReducedReturnInputFiberLabels (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (seeds : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))
    (supported : LevelFiniteRefinedReducedReturnSupport key) :
    LabelIso (LevelReducedReturnInputFiber listing h seeds children ret key)
      (LevelMarkedFiniteKeyFiber listing h seeds children ret (levelFiniteRefinedRestoredReturnKey key supported)) where
  forward := fun graph => ⟨graph.val,
    (level_actual_reduced_return_restore_selection listing h nonroot indexing graph.val key supported).mp graph.property⟩
  backward := fun graph => ⟨graph.val,
    (level_actual_reduced_return_restore_selection listing h nonroot indexing graph.val key supported).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_reduced_return_input_fiber_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨levelReducedReturnInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret key⟩ =
      levelRefinedNativeReducedReturnCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome key := by
  have nonroot : ¬ children h := fun child => colors.childNonroot h child rfl
  by_cases supported : LevelFiniteRefinedReducedReturnSupport key
  · let labels := levelReducedReturnInputFiberLabels listing h nonroot indexing
      (fun vertex => marks vertex ∨ children vertex) ret key supported
    have counted := cardinality_bijection
      ⟨levelReducedReturnInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret key⟩
      ⟨levelMarkedFiniteKeyFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret
        (levelFiniteRefinedRestoredReturnKey key supported)⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    rw [level_refined_native_reduced_return_supported _ _ _ _ _ supported]
    exact counted.trans (level_marked_finite_key_native_coefficient_count listing colors _)
  · rw [level_refined_native_reduced_return_unsupported _ _ _ _ _ supported]
    apply cardinality_empty
    intro graph
    have actualSupport := level_actual_reduced_return_input_supported listing h nonroot indexing graph.val
    exact supported (graph.property ▸ actualSupport)

noncomputable def levelReducedReturnInputGetterLabels (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (seeds : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    LabelIso {graph : LevelMarkedFlatGraph V h seeds ret // LevelReducedReturnInputSelection listing h children ret key graph.val}
      (LevelReducedReturnInputFiber listing h seeds children ret key) where
  forward := fun graph => ⟨graph.val, (level_actual_reduced_return_input_selection listing h nonroot indexing graph.val key).mpr graph.property⟩
  backward := fun graph => ⟨graph.val, (level_actual_reduced_return_input_selection listing h nonroot indexing graph.val key).mp graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_reduced_return_input_getter_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (fun graph => LevelReducedReturnInputSelection listing h children ret key graph.val)⟩ =
        levelRefinedNativeReducedReturnCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome key := by
  let labels := levelReducedReturnInputGetterLabels listing h (fun child => colors.childNonroot h child rfl) indexing
    (fun vertex => marks vertex ∨ children vertex) ret key
  have counted := cardinality_bijection
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (fun graph => LevelReducedReturnInputSelection listing h children ret key graph.val)⟩
    ⟨levelReducedReturnInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret key⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_reduced_return_input_fiber_native_count listing colors indexing key)

end ReducibleFlow.Formal

