module
public import LevelFiniteRefinedKeyMaps

@[expose] public section

/-! Every ORIGINAL loopless graph input has its complete finite key.
Lifting recovers ALL graph getters and every natural-number histogram tag. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelActualFiniteRefinedKey (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (E : V → V → Prop) (loopless : Loopless E) :
    LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children) :=
  levelCompressRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)
    (bipartiteOutDegree listing E h, levelActualReturnShot E ret h)
    (levelActualChildKeyHistogram listing E ret children) (levelActualReturnInDegree listing E ret)
    (level_loopless_full_degree_bound listing E loopless h)
    (level_actual_child_histogram_bound listing E ret children)
    (level_loopless_return_indegree_bound listing E loopless ret)

theorem level_actual_finite_refined_entry (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (E : V → V → Prop) (loopless : Loopless E) :
    levelFiniteRefinedEntry (levelActualFiniteRefinedKey listing h children ret E loopless) =
      (bipartiteOutDegree listing E h, levelActualReturnShot E ret h) := rfl

theorem level_actual_finite_refined_return (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (E : V → V → Prop) (loopless : Loopless E) :
    levelFiniteRefinedReturn (levelActualFiniteRefinedKey listing h children ret E loopless) = levelActualReturnInDegree listing E ret := rfl

theorem level_actual_finite_refined_histogram (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (E : V → V → Prop) (loopless : Loopless E) (tag : Nat × Bool) :
    levelFiniteRefinedHistogram (levelActualFiniteRefinedKey listing h children ret E loopless) tag =
      levelActualChildKeyHistogram listing E ret children tag :=
  level_compress_refined_histogram (listing.elements.length - 1) (selectionSize listing.elements children)
    (bipartiteOutDegree listing E h, levelActualReturnShot E ret h)
    (levelActualChildKeyHistogram listing E ret children) (levelActualReturnInDegree listing E ret)
    (level_loopless_full_degree_bound listing E loopless h) (level_actual_child_histogram_bound listing E ret children)
    (level_loopless_return_indegree_bound listing E loopless ret)
    (level_loopless_child_histogram_support listing E loopless ret children) tag

theorem level_actual_finite_refined_selection (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (E : V → V → Prop) (loopless : Loopless E)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key) E ↔
      levelActualFiniteRefinedKey listing h children ret E loopless = key := by
  constructor
  · rintro ⟨entry, histogram, returned⟩
    apply level_finite_refined_key_lift_injective
    · rw [level_actual_finite_refined_entry]
      exact entry
    · intro tag
      rw [level_actual_finite_refined_histogram]
      exact histogram tag
    · rw [level_actual_finite_refined_return]
      exact returned
  · intro equal
    refine ⟨?_, ?_, ?_⟩
    · exact (level_actual_finite_refined_entry listing h children ret E loopless).symm.trans (congrArg levelFiniteRefinedEntry equal)
    · intro tag
      exact (level_actual_finite_refined_histogram listing h children ret E loopless tag).symm.trans
        (congrArg (fun value => levelFiniteRefinedHistogram value tag) equal)
    · exact (level_actual_finite_refined_return listing h children ret E loopless).symm.trans (congrArg levelFiniteRefinedReturn equal)

end ReducibleFlow.Formal

