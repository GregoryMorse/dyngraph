module
public import CanonicalInflatablePositions

@[expose] public section

/-! Inflation frames restricted to the ACTUAL singleton-clean hierarchy
positions.  Other fibers, including the header and physical marks, are
singletons. Assembled validity is derived from independent graph cells. -/
namespace ReducibleFlow.Formal

universe u v

structure CanonicalCoreInflationFrame (core : MarkedStrongState.{u}) (V : Type v) where
  vertices : FiniteListing V
  label : V → core.carrier
  entry : core.carrier → V
  entry_in : ∀ q, label (entry q) = q
  noninflatable_singleton : ∀ q, ¬ CanonicalInflatablePosition core q →
    ∀ a, label a = q → a = entry q
  core_loopless : ∀ q, ¬ core.relation q q
  core_shape : CoreSelfcoreShape core

theorem canonical_inflation_frame_header_singleton {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (a : V)
    (member : frame.label a = core.header) : a = frame.entry core.header :=
  frame.noninflatable_singleton core.header (fun position => position.1 rfl) a member

theorem canonical_inflation_frame_mark_singleton {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (q : core.carrier) (marked : core.marks q)
    (a : V) (member : frame.label a = q) : a = frame.entry q :=
  frame.noninflatable_singleton q (fun position => position.2.1 marked) a member

noncomputable def CanonicalCoreInflationFrame.inflated {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) : MarkedStrongState.{v} where
  carrier := V
  vertices := frame.vertices
  relation := singleEntryInflationRelation data
  header := frame.entry core.header
  marks := fun a => core.marks (frame.label a)
  strong := single_entry_inflation_strong data frame.entry_in frame.core_loopless core.strong
  headerValid := by
    apply single_entry_inflation_reducible data frame.vertices frame.entry_in frame.core_loopless core.strong
    · intro a member
      have labelEq : frame.label a = core.header := member.trans (frame.entry_in core.header)
      exact canonical_inflation_frame_header_singleton frame a labelEq
    · simpa only [frame.entry_in core.header] using core.headerValid

theorem canonical_inflation_frame_entry_mark_iff {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) (q : core.carrier) :
    (frame.inflated data).marks (frame.entry q) ↔ core.marks q := by
  change core.marks (frame.label (frame.entry q)) ↔ core.marks q
  rw [frame.entry_in]

theorem canonical_inflation_frame_mark_root_validity_iff {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (a : V) (marked : core.marks (frame.label a)) :
    T1T2Collapse (frame.inflated data).relation a ↔ T1T2Collapse core.relation (frame.label a) := by
  apply single_entry_inflation_root_validity_iff data frame.vertices frame.entry_in frame.core_loopless core.strong
  intro b same
  have first := canonical_inflation_frame_mark_singleton frame (frame.label a) marked a rfl
  have second := canonical_inflation_frame_mark_singleton frame (frame.label a) marked b same
  exact second.trans first.symm

theorem canonical_inflation_frame_joint_validity_iff {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    core.AllMarksValid ↔ (frame.inflated data).AllMarksValid := by
  constructor
  · intro valid a marked
    exact (canonical_inflation_frame_mark_root_validity_iff frame data a marked).mpr
      (valid (frame.label a) marked)
  · intro valid q marked
    have original := valid (frame.entry q) ((canonical_inflation_frame_entry_mark_iff frame data q).mpr marked)
    have recovered := (canonical_inflation_frame_mark_root_validity_iff frame data (frame.entry q)
      ((canonical_inflation_frame_entry_mark_iff frame data q).mpr marked)).mp original
    simpa only [frame.entry_in q] using recovered

/-- Every original graph's actual canonical collapse supplies the safe
frame, retaining the precise original physical entries and all labels. -/
noncomputable def canonicalOriginalInflationFrame (state : MarkedStrongState.{u}) :
    CanonicalCoreInflationFrame (canonicalMarkedCleanCore state) state.carrier where
  vertices := state.vertices
  label := canonicalMarkedCoreVertex state
  entry q := ((canonicalCoreEntryLabels state).forward q).val
  entry_in q := (canonicalCoreEntryLabels state).left_inverse q
  noninflatable_singleton := by
    intro q absent a aq
    have outside : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e → ¬ S a := by
      intro S e maximal member
      have same := canonical_marked_core_collapses_to_entry state S e a maximal member
      have image : canonicalMarkedCoreVertex state e = q := same.symm.trans aq
      exact absent (image ▸ canonical_maximum_entry_inflatable state ⟨(S, e), maximal⟩)
    have entryImage : canonicalMarkedCoreVertex state ((canonicalCoreEntryLabels state).forward q).val = q :=
      (canonicalCoreEntryLabels state).left_inverse q
    exact (canonical_marked_core_retained_fiber state a
      ((canonicalCoreEntryLabels state).forward q).val outside).mp (aq.trans entryImage.symm)
  core_loopless q := fun edge => edge.1 rfl
  core_shape := canonical_core_selfcore_shape state

end ReducibleFlow.Formal

