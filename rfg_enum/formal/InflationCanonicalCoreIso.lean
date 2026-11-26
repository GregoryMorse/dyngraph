module
public import InflationMaximalCleanRegions

@[expose] public section

/-! The ACTUAL canonical quotient of every independently inflated safe
frame is the supplied core, including graph edges, header, physical marks
and surviving physical entry labels. -/
namespace ReducibleFlow.Formal

universe u v

theorem inflation_frame_canonical_same_fiber_iff
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) (a b : V) :
    canonicalCleanSameFiber (frame.inflated data) a b ↔ frame.label a = frame.label b := by
  constructor
  · rintro (same | ⟨S, e, maximal, first, second⟩)
    · exact congrArg frame.label same
    · have identified := inflation_frame_maximal_clean_region_identification frame data S e maximal
      rw [identified.2.1] at first second
      exact first.trans second.symm
  · intro same
    by_cases position : CanonicalInflatablePosition core (frame.label a)
    · exact Or.inr ⟨(fun x => frame.label x = frame.label a), frame.entry (frame.label a),
        inflation_frame_position_is_maximal_clean_region frame data (frame.label a) position,
        rfl, same.symm⟩
    · have first := frame.noninflatable_singleton (frame.label a) position a rfl
      have second := frame.noninflatable_singleton (frame.label a) position b same.symm
      exact Or.inl (first.trans second.symm)

noncomputable def inflationCanonicalCoreLabels
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    LabelIso (CanonicalMarkedCoreVertex (frame.inflated data)) core.carrier where
  forward := Quotient.lift frame.label (by
    intro a b same
    exact (inflation_frame_canonical_same_fiber_iff frame data a b).mp same)
  backward q := canonicalMarkedCoreVertex (frame.inflated data) (frame.entry q)
  left_inverse := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      exact (canonical_marked_core_vertex_eq_iff (frame.inflated data) (frame.entry (frame.label a)) a).mpr
        ((inflation_frame_canonical_same_fiber_iff frame data (frame.entry (frame.label a)) a).mpr
          (frame.entry_in (frame.label a)))
  right_inverse := frame.entry_in

theorem inflation_canonical_core_label_vertex
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) (a : V) :
    (inflationCanonicalCoreLabels frame data).forward
      (canonicalMarkedCoreVertex (frame.inflated data) a) = frame.label a := rfl

theorem inflation_canonical_core_edges_iff
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (q r : CanonicalMarkedCoreVertex (frame.inflated data)) :
    canonicalMarkedCoreRelation (frame.inflated data) q r ↔
      core.relation ((inflationCanonicalCoreLabels frame data).forward q)
        ((inflationCanonicalCoreLabels frame data).forward r) := by
  obtain ⟨a, aq⟩ := canonical_marked_core_vertex_onto (frame.inflated data) q
  obtain ⟨b, br⟩ := canonical_marked_core_vertex_onto (frame.inflated data) r
  rw [← aq, ← br]
  change canonicalMarkedCoreRelation (frame.inflated data)
    (canonicalMarkedCoreVertex (frame.inflated data) a) (canonicalMarkedCoreVertex (frame.inflated data) b) ↔
      core.relation (frame.label a) (frame.label b)
  have same : ∀ a b, canonicalMarkedCoreVertex (frame.inflated data) a =
      canonicalMarkedCoreVertex (frame.inflated data) b ↔ frame.label a = frame.label b := by
    intro a b
    exact (canonical_marked_core_vertex_eq_iff (frame.inflated data) a b).trans
      (inflation_frame_canonical_same_fiber_iff frame data a b)
  rw [← single_entry_inflation_quotient data frame.entry_in frame.core_loopless]
  change (_ ≠ _ ∧ ∃ x y, _ = _ ∧ _ = _ ∧ singleEntryInflationRelation data x y) ↔
    (frame.label a ≠ frame.label b ∧ ∃ x y, frame.label x = frame.label a ∧
      frame.label y = frame.label b ∧ singleEntryInflationRelation data x y)
  constructor
  · rintro ⟨different, x, y, first, second, edge⟩
    exact ⟨fun eq => different ((same a b).mpr eq), x, y,
      (same x a).mp first, (same y b).mp second, edge⟩
  · rintro ⟨different, x, y, first, second, edge⟩
    exact ⟨fun eq => different ((same a b).mp eq), x, y,
      (same x a).mpr first, (same y b).mpr second, edge⟩

noncomputable def inflationCanonicalCoreGraphIso
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    GraphIso (canonicalMarkedCoreRelation (frame.inflated data)) core.relation where
  forward := (inflationCanonicalCoreLabels frame data).forward
  backward := (inflationCanonicalCoreLabels frame data).backward
  left_inverse := (inflationCanonicalCoreLabels frame data).left_inverse
  right_inverse := (inflationCanonicalCoreLabels frame data).right_inverse
  edge_iff := inflation_canonical_core_edges_iff frame data

theorem inflation_canonical_core_header
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    (inflationCanonicalCoreLabels frame data).forward
      (canonicalMarkedCleanCore (frame.inflated data)).header = core.header :=
  frame.entry_in core.header

theorem inflation_canonical_core_marks_iff
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (q : CanonicalMarkedCoreVertex (frame.inflated data)) :
    (canonicalMarkedCleanCore (frame.inflated data)).marks q ↔
      core.marks ((inflationCanonicalCoreLabels frame data).forward q) := by
  obtain ⟨a, aq⟩ := canonical_marked_core_vertex_onto (frame.inflated data) q
  rw [← aq]
  exact canonical_marked_core_physical_mark_iff (frame.inflated data) a

theorem inflation_frame_entry_visible
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) (q : core.carrier) :
    CanonicalCoreVisible (frame.inflated data) (frame.entry q) := by
  intro region member
  have identified := inflation_frame_maximal_clean_region_identification frame data
    region.val.1 region.val.2 region.property
  rw [identified.2.1] at member
  have same : q = frame.label region.val.2 := (frame.entry_in q).symm.trans member
  exact (congrArg frame.entry same).trans identified.2.2.symm

/-- The quotient's actual physical-entry selector returns precisely the
supplied entry of the original vertex's cell, at EVERY surviving label. -/
theorem inflation_canonical_core_physical_entry
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) (a : V) :
    ((canonicalCoreEntryLabels (frame.inflated data)).forward
      (canonicalMarkedCoreVertex (frame.inflated data) a)).val = frame.entry (frame.label a) := by
  let original := frame.inflated data
  let representative := (canonicalCoreEntryLabels original).forward (canonicalMarkedCoreVertex original a)
  apply canonical_core_visible_vertex_injective original representative.val (frame.entry (frame.label a))
    representative.property (inflation_frame_entry_visible frame data (frame.label a))
  have first : canonicalMarkedCoreVertex original representative.val = canonicalMarkedCoreVertex original a :=
    (canonicalCoreEntryLabels original).left_inverse (canonicalMarkedCoreVertex original a)
  have second : canonicalMarkedCoreVertex original (frame.entry (frame.label a)) = canonicalMarkedCoreVertex original a :=
    (canonical_marked_core_vertex_eq_iff original (frame.entry (frame.label a)) a).mpr
      ((inflation_frame_canonical_same_fiber_iff frame data (frame.entry (frame.label a)) a).mpr
        (frame.entry_in (frame.label a)))
  exact first.trans second.symm

end ReducibleFlow.Formal

