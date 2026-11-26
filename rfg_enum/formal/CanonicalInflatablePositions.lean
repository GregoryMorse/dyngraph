module
public import SingleEntryInflationBijection

@[expose] public section

/-! Literal singleton-clean hierarchy positions and their EXACT original
maximal-region preimages in the canonical core.  No arbitrary unmarked
vertex is silently declared inflatable. -/
namespace ReducibleFlow.Formal

universe u

def CanonicalInflatablePosition (core : MarkedStrongState.{u}) (q : core.carrier) : Prop :=
  q ≠ core.header ∧ ¬ core.marks q ∧
    HierarchyDescent core.relation (fun _ => True) core.header (fun r => r = q) q

def CoreSelfcoreShape (core : MarkedStrongState.{u}) : Prop :=
  ∀ T b, HierarchyDescent core.relation (fun _ => True) core.header T b →
    ¬ T core.header → (∀ q, T q → ¬ core.marks q) → ∃ q, T = fun r => r = q

theorem canonical_core_selfcore_shape (state : MarkedStrongState.{u}) :
    CoreSelfcoreShape (canonicalMarkedCleanCore state) :=
  canonical_core_proper_clean_region_singleton state

theorem canonical_maximum_entry_inflatable (state : MarkedStrongState.{u})
    (region : CanonicalCleanRegion state) :
    CanonicalInflatablePosition (canonicalMarkedCleanCore state)
      (canonicalMarkedCoreVertex state region.val.2) := by
  have member := canonical_core_region_entry_in state region
  have different : canonicalMarkedCoreVertex state region.val.2 ≠
      canonicalMarkedCoreVertex state state.header := by
    intro same
    exact region.property.1.2.1 ((canonical_marked_core_entry_fiber state region.val.1
      region.val.2 state.header region.property).mp same.symm)
  have unmarked : ¬ (canonicalMarkedCleanCore state).marks (canonicalMarkedCoreVertex state region.val.2) :=
    fun marked => region.property.1.2.2 region.val.2 member
      ((canonical_marked_core_physical_mark_iff state region.val.2).mp marked)
  have descent := canonical_core_hierarchy_descent_forward state region.val.1 region.val.2
    region.property.1.1
  rw [canonical_core_hierarchy_node_singleton state region.val.1 region.val.2
    region.property.1.1 region member] at descent
  exact ⟨different, unmarked, descent⟩

/-- Every genuine core singleton-clean position has an ORIGINAL maximal
M-free region preimage.  This is the reverse position interface. -/
theorem canonical_inflatable_position_maximum (state : MarkedStrongState.{u})
    (q : CanonicalMarkedCoreVertex state)
    (position : CanonicalInflatablePosition (canonicalMarkedCleanCore state) q) :
    ∃ region : CanonicalCleanRegion state, canonicalMarkedCoreVertex state region.val.2 = q := by
  obtain ⟨S, e, descent, imageEq, entryEq⟩ := canonical_core_hierarchy_descent_backward state
    (fun r => r = q) q position.2.2
  have proper : ¬ S state.header := by
    intro member
    have bad : canonicalMarkedCoreVertex state state.header = q := by
      have original : imageSet (canonicalMarkedCoreVertex state) S
          (canonicalMarkedCoreVertex state state.header) := ⟨state.header, member, rfl⟩
      rw [imageEq] at original
      exact original
    exact position.1 bad.symm
  have clean : ∀ v, S v → ¬ state.marks v := by
    intro v member marked
    have image : canonicalMarkedCoreVertex state v = q := by
      have original : imageSet (canonicalMarkedCoreVertex state) S
          (canonicalMarkedCoreVertex state v) := ⟨v, member, rfl⟩
      rw [imageEq] at original
      exact original
    exact position.2.1 ⟨v, marked, image⟩
  obtain ⟨T, b, maximal, contains⟩ := marked_maximal_clean_region_extension state S e
    ⟨descent, proper, clean⟩
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  let region : CanonicalCleanRegion state := ⟨(T, b), maximal⟩
  have collapsed := canonical_marked_core_collapses_to_entry state T b e maximal
    (contains e (descent_header_in hierarchy descent))
  exact ⟨region, collapsed.symm.trans entryEq⟩

theorem canonical_maximum_entry_injective (state : MarkedStrongState.{u})
    (first second : CanonicalCleanRegion state)
    (same : canonicalMarkedCoreVertex state first.val.2 = canonicalMarkedCoreVertex state second.val.2) :
    first = second := by
  have member := (canonical_marked_core_entry_fiber state second.val.1 second.val.2
    first.val.2 second.property).mp same
  exact canonical_clean_region_overlap_eq state first second first.val.2
    (canonical_core_region_entry_in state first) member

/-- The position and original region correspond uniquely, retaining the
full region and the actual entry, not merely its vertex count. -/
theorem canonical_inflatable_position_unique_maximum (state : MarkedStrongState.{u})
    (q : CanonicalMarkedCoreVertex state)
    (position : CanonicalInflatablePosition (canonicalMarkedCleanCore state) q) :
    ∃ region : CanonicalCleanRegion state, canonicalMarkedCoreVertex state region.val.2 = q ∧
      ∀ other : CanonicalCleanRegion state, canonicalMarkedCoreVertex state other.val.2 = q → other = region := by
  obtain ⟨region, image⟩ := canonical_inflatable_position_maximum state q position
  exact ⟨region, image, fun other otherImage => canonical_maximum_entry_injective state other region
    (otherImage.trans image.symm)⟩

noncomputable def canonicalMaximumPositionLabels (state : MarkedStrongState.{u}) :
    LabelIso (CanonicalCleanRegion state)
      {q // CanonicalInflatablePosition (canonicalMarkedCleanCore state) q} where
  forward region := ⟨canonicalMarkedCoreVertex state region.val.2,
    canonical_maximum_entry_inflatable state region⟩
  backward position := Classical.choose (canonical_inflatable_position_maximum state position.val position.property)
  left_inverse := by
    intro region
    apply canonical_maximum_entry_injective state
    exact Classical.choose_spec (canonical_inflatable_position_maximum state
      (canonicalMarkedCoreVertex state region.val.2) (canonical_maximum_entry_inflatable state region))
  right_inverse := by
    intro position
    exact Subtype.ext (Classical.choose_spec
      (canonical_inflatable_position_maximum state position.val position.property))

end ReducibleFlow.Formal

