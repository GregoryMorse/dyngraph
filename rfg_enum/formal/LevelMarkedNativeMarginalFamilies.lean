module
public import LevelRefinedNativeTables

@[expose] public section

/-! BOTH complete ORIGINAL selected-source/selected-key-fiber maps.
Every matching graph occurs once, with no assumed marginal invariance. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelMarkedSelectedKeyGraph (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (selected : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children) → Bool) :=
  {graph : LevelMarkedFlatGraph V h seeds ret //
    selected (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) = true}

noncomputable def levelMarkedSelectedKeyGraphListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (selected : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children) → Bool) :
    FiniteListing (LevelMarkedSelectedKeyGraph listing h seeds children ret selected) :=
  subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) _

noncomputable def levelMarkedSelectedKeyFiberListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (selected : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children) → Bool) :
    FiniteListing (Sigma (fun key : {key : LevelFiniteRefinedKey (listing.elements.length - 1)
      (selectionSize listing.elements children) // selected key = true} =>
        LevelMarkedFiniteKeyFiber listing h seeds children ret key.val)) :=
  sigmaListing (subtypeListing (levelFiniteRefinedKeyExecutableListing (listing.elements.length - 1)
    (selectionSize listing.elements children)) (fun key => selected key = true))
    (fun key => levelMarkedFiniteKeyFiberListing listing h seeds children ret key.val)

noncomputable def levelMarkedSelectedKeyFiberLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (selected : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children) → Bool) :
    LabelIso (LevelMarkedSelectedKeyGraph listing h seeds children ret selected)
      (Sigma (fun key : {key : LevelFiniteRefinedKey (listing.elements.length - 1)
        (selectionSize listing.elements children) // selected key = true} =>
          LevelMarkedFiniteKeyFiber listing h seeds children ret key.val)) where
  forward := fun graph =>
    ⟨⟨levelActualFiniteRefinedKey listing h children ret graph.val.val graph.val.property.loopless, graph.property⟩,
      ⟨graph.val, rfl⟩⟩
  backward := fun indexed => ⟨indexed.snd.val, (congrArg selected indexed.snd.property).trans indexed.fst.property⟩
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨⟨key, chosen⟩, graph, same⟩
    cases same
    rfl

theorem level_marked_selected_key_fiber_count (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (selected : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children) → Bool) :
    finiteCardinality ⟨levelMarkedSelectedKeyGraphListing listing h seeds children ret selected⟩ =
      ((subtypeListing (levelFiniteRefinedKeyExecutableListing (listing.elements.length - 1)
        (selectionSize listing.elements children)) (fun key => selected key = true)).elements.map
          (fun key => finiteCardinality ⟨levelMarkedFiniteKeyFiberListing listing h seeds children ret key.val⟩)).sum := by
  let labels := levelMarkedSelectedKeyFiberLabels listing h seeds children ret selected
  have pairs := cardinality_bijection ⟨levelMarkedSelectedKeyGraphListing listing h seeds children ret selected⟩
    ⟨levelMarkedSelectedKeyFiberListing listing h seeds children ret selected⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact pairs.trans (cardinality_sigma
    (subtypeListing (levelFiniteRefinedKeyExecutableListing (listing.elements.length - 1)
      (selectionSize listing.elements children)) (fun key => selected key = true))
    (fun key => ⟨levelMarkedFiniteKeyFiberListing listing h seeds children ret key.val⟩)
    ⟨levelMarkedSelectedKeyFiberListing listing h seeds children ret selected⟩)

end ReducibleFlow.Formal

