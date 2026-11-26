module
public import LevelActualFiniteRefinedKeys

@[expose] public section

/-! BOTH exact original marked-graph/finite-key-fiber inverse maps.
The complete key support counts every original graph exactly once. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelMarkedFiniteKeyFiber (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :=
  {graph : LevelMarkedFlatGraph V h seeds ret // levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless = key}

noncomputable def levelMarkedFiniteKeyFiberListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    FiniteListing (LevelMarkedFiniteKeyFiber listing h seeds children ret key) :=
  subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) _

noncomputable def levelMarkedFiniteKeyGraphListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V) :
    FiniteListing (Sigma (LevelMarkedFiniteKeyFiber listing h seeds children ret)) :=
  sigmaListing (levelFiniteRefinedKeyListing (listing.elements.length - 1) (selectionSize listing.elements children))
    (levelMarkedFiniteKeyFiberListing listing h seeds children ret)

noncomputable def levelMarkedFiniteKeyLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V) :
    LabelIso (LevelMarkedFlatGraph V h seeds ret) (Sigma (LevelMarkedFiniteKeyFiber listing h seeds children ret)) where
  forward := fun graph => ⟨levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless, ⟨graph, rfl⟩⟩
  backward := fun indexed => indexed.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨key, graph, equal⟩
    cases equal
    rfl

theorem level_marked_finite_key_selection (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))
    (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless = key ↔
    levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry key)
      (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key) graph.val :=
  (level_actual_finite_refined_selection listing h children ret graph.val graph.property.loopless key).symm

theorem level_marked_finite_key_count_sum (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h seeds ret⟩ =
      ((levelFiniteRefinedKeyListing (listing.elements.length - 1) (selectionSize listing.elements children)).elements.map (fun key =>
        finiteCardinality ⟨levelMarkedFiniteKeyFiberListing listing h seeds children ret key⟩)).sum := by
  let labels := levelMarkedFiniteKeyLabels listing h seeds children ret
  have indexed := cardinality_bijection ⟨levelMarkedFlatGraphListing listing h seeds ret⟩
    ⟨levelMarkedFiniteKeyGraphListing listing h seeds children ret⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact indexed.trans (cardinality_sigma
    (levelFiniteRefinedKeyListing (listing.elements.length - 1) (selectionSize listing.elements children))
    (fun key => ⟨levelMarkedFiniteKeyFiberListing listing h seeds children ret key⟩)
    ⟨levelMarkedFiniteKeyGraphListing listing h seeds children ret⟩)

end ReducibleFlow.Formal

