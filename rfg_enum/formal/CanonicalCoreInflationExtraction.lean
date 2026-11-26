module
public import CanonicalCoreInflationFrame

@[expose] public section

/-! The ORIGINAL graph supplies the independent inflation data in its
actual safe canonical frame. Full graph reconstruction retains every
physical internal and crossing edge; no canonical geometry is an oracle. -/
namespace ReducibleFlow.Formal

universe u

theorem canonical_original_fiber_hu (state : MarkedStrongState.{u})
    (q : CanonicalMarkedCoreVertex state) :
    HUreducible (inside state.relation (fun a => canonicalMarkedCoreVertex state a = q))
      ((canonicalOriginalInflationFrame state).entry q) := by
  classical
  let frame := canonicalOriginalInflationFrame state
  by_cases slot : CanonicalInflatablePosition (canonicalMarkedCleanCore state) q
  · obtain ⟨region, image⟩ := canonical_inflatable_position_maximum state q slot
    have predicateEq : (fun a => canonicalMarkedCoreVertex state a = q) = region.val.1 := by
      funext a
      apply propext
      rw [← image]
      exact canonical_marked_core_entry_fiber state region.val.1 region.val.2 a region.property
    have visible : CanonicalCoreVisible state region.val.2 := by
      intro other member
      have same := canonical_clean_region_overlap_eq state region other region.val.2
        (canonical_core_region_entry_in state region) member
      exact congrArg (fun R : CanonicalCleanRegion state => R.val.2) same
    have entryEq : frame.entry q = region.val.2 := by
      rw [← image]
      change canonicalCoreRepresentative state region.val.2 = region.val.2
      exact canonical_core_representative_fixes_visible state region.val.2 visible
    rw [predicateEq, entryEq]
    exact canonical_clean_region_hu state region
  · refine ⟨fun _ _ => False, (fun _ _ impossible => False.elim impossible),
      (fun _ _ impossible => False.elim impossible), ?_⟩
    intro a b edge _
    exact Or.inl (frame.noninflatable_singleton q slot b edge.2.1)

theorem canonical_original_cross_entry (state : MarkedStrongState.{u})
    (a b : state.carrier) (edge : state.relation a b)
    (different : canonicalMarkedCoreVertex state a ≠ canonicalMarkedCoreVertex state b) :
    b = (canonicalOriginalInflationFrame state).entry (canonicalMarkedCoreVertex state b) := by
  classical
  let frame := canonicalOriginalInflationFrame state
  let q := canonicalMarkedCoreVertex state b
  by_cases slot : CanonicalInflatablePosition (canonicalMarkedCleanCore state) q
  · obtain ⟨region, image⟩ := canonical_inflatable_position_maximum state q slot
    have member := (canonical_marked_core_entry_fiber state region.val.1 region.val.2 b
      region.property).mp image.symm
    have outside : ¬ region.val.1 a := by
      intro memberA
      exact different ((canonical_marked_core_collapses_to_entry state region.val.1
        region.val.2 a region.property memberA).trans image)
    have target : b = region.val.2 := (maximalMarkedCleanBlock state region.val.1 region.val.2
      region.property).commonEntry a b outside member edge
    have visible : CanonicalCoreVisible state region.val.2 := by
      intro other member
      have same := canonical_clean_region_overlap_eq state region other region.val.2
        (canonical_core_region_entry_in state region) member
      exact congrArg (fun R : CanonicalCleanRegion state => R.val.2) same
    have entryEq : frame.entry q = region.val.2 := by
      rw [← image]
      change canonicalCoreRepresentative state region.val.2 = region.val.2
      exact canonical_core_representative_fixes_visible state region.val.2 visible
    exact target.trans entryEq.symm
  · exact frame.noninflatable_singleton q slot b rfl

noncomputable def canonicalOriginalInflationGraph (state : MarkedStrongState.{u})
    (loopless : ∀ a, ¬ state.relation a a) :
    SingleEntryInflationGraph (canonicalMarkedCoreRelation state)
      (canonicalOriginalInflationFrame state).label (canonicalOriginalInflationFrame state).entry :=
  ⟨state.relation, loopless, canonical_marked_core_strong_fibers state,
    canonical_original_fiber_hu state, canonical_original_cross_entry state, rfl⟩

noncomputable def canonicalOriginalInflationData (state : MarkedStrongState.{u})
    (loopless : ∀ a, ¬ state.relation a a) :
    SingleEntryInflationData (canonicalMarkedCoreRelation state)
      (canonicalOriginalInflationFrame state).label (canonicalOriginalInflationFrame state).entry :=
  singleEntryInflationGraphToData (canonicalOriginalInflationFrame state).entry_in
    (canonicalOriginalInflationGraph state loopless)

/-- Every original graph is reconstructed exactly in the actual safe
frame, including all labels/internal edges/nonempty outgoing subsets. -/
theorem canonical_original_inflation_reconstructs (state : MarkedStrongState.{u})
    (loopless : ∀ a, ¬ state.relation a a) :
    singleEntryInflationRelation (canonicalOriginalInflationData state loopless) = state.relation := by
  have result := single_entry_inflation_graph_roundtrip
    (canonicalOriginalInflationFrame state).entry_in (canonicalOriginalInflationFrame state).core_loopless
    (canonicalOriginalInflationGraph state loopless)
  exact congrArg Subtype.val result

end ReducibleFlow.Formal

