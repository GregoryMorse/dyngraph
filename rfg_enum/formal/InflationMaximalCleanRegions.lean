module
public import InflationHierarchyProjection

@[expose] public section

/-! Every proper mark-free region of an independently inflated safe
frame lies in exactly one allowed cell. Consequently its actual maximal
mark-free regions are precisely the whole allowed cells. -/
namespace ReducibleFlow.Formal

universe u v

theorem inflation_frame_clean_region_covered
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (S : V → Prop) (e : V)
    (region : MarkedCleanHierarchyRegion (frame.inflated data) S e) :
    CanonicalInflatablePosition core (frame.label e) ∧
      ∀ a, S a → frame.label a = frame.label e := by
  let inflated := frame.inflated data
  have hierarchy := (hierarchy_characterization inflated.vertices.elements inflated.vertices.complete
    (inflated.strong inflated.header)).mp inflated.headerValid
  have flow : FlowOn inflated.relation (fun _ => True) inflated.header := by
    intro a _
    rw [inside_true_eq]
    exact inflated.strong inflated.header a
  by_cases position : CanonicalInflatablePosition core (frame.label e)
  · have cell := inflation_frame_position_is_clean_region frame data (frame.label e) position
    exact ⟨position, (hierarchy_descent_header_membership_iff hierarchy flow region.1 cell.1).mp rfl⟩
  · obtain ⟨P, p, descent, regionEq, entryEq⟩ :=
      inflation_frame_exterior_hierarchy_projection frame data S e region.1 position
    have proper : ¬ P core.header := by
      intro member
      apply region.2.1
      change S (frame.entry core.header)
      rw [regionEq]
      simpa only [frame.entry_in] using member
    have clean : ∀ q, P q → ¬ core.marks q := by
      intro q member marked
      have physicalMember : S (frame.entry q) := by
        rw [regionEq]
        simpa only [frame.entry_in] using member
      exact region.2.2 (frame.entry q) physicalMember
        ((canonical_inflation_frame_entry_mark_iff frame data q).mpr marked)
    obtain ⟨q, singleton⟩ := frame.core_shape P p descent proper clean
    have coreHierarchy := (hierarchy_characterization core.vertices.elements core.vertices.complete
      (core.strong core.header)).mp core.headerValid
    have headerIn := descent_header_in coreHierarchy descent
    have same : p = q := by simpa only [singleton] using headerIn
    have nodeEq : P = (fun r => r = p) := by rw [singleton, ← same]
    have headerDifferent : p ≠ core.header := fun eq => proper (eq ▸ headerIn)
    have actualPosition : CanonicalInflatablePosition core p :=
      ⟨headerDifferent, clean p headerIn, nodeEq ▸ descent⟩
    apply False.elim
    apply position
    simpa only [entryEq, frame.entry_in] using actualPosition

/-- No strictly larger clean region contains an allowed full cell. This
is maximality of the ACTUAL assembled graph, derived from its hierarchy. -/
theorem inflation_frame_position_is_maximal_clean_region
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (q : core.carrier) (position : CanonicalInflatablePosition core q) :
    MaximalMarkedCleanHierarchyRegion (frame.inflated data)
      (fun a => frame.label a = q) (frame.entry q) := by
  refine ⟨inflation_frame_position_is_clean_region frame data q position, ?_⟩
  intro S e region contains
  have covered := inflation_frame_clean_region_covered frame data S e region
  have same : q = frame.label e := (frame.entry_in q).symm.trans
    (covered.2 (frame.entry q) (contains (frame.entry q) (frame.entry_in q)))
  funext a
  apply propext
  exact ⟨contains a, fun member => (covered.2 a member).trans same.symm⟩

/-- Every actual maximal clean region is an ENTIRE supplied cell with
its precise physical entry. No other maxima appear during inflation. -/
theorem inflation_frame_maximal_clean_region_identification
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (S : V → Prop) (e : V)
    (maximal : MaximalMarkedCleanHierarchyRegion (frame.inflated data) S e) :
    CanonicalInflatablePosition core (frame.label e) ∧
      S = (fun a => frame.label a = frame.label e) ∧ e = frame.entry (frame.label e) := by
  have covered := inflation_frame_clean_region_covered frame data S e maximal.1
  have cell := inflation_frame_position_is_maximal_clean_region frame data (frame.label e) covered.1
  have regionEq := maximal.2 _ _ cell.1 covered.2
  have hierarchy := (hierarchy_characterization (frame.inflated data).vertices.elements
    (frame.inflated data).vertices.complete
    ((frame.inflated data).strong (frame.inflated data).header)).mp (frame.inflated data).headerValid
  have oldEntryIn := descent_header_in hierarchy maximal.1.1
  have entryEq : e = frame.entry (frame.label e) := by
    have otherCertificate := descent_hierarchy hierarchy cell.1.1
    have ownCertificate := descent_hierarchy hierarchy maximal.1.1
    rw [regionEq] at ownCertificate oldEntryIn
    exact common_entry_unique cell.1.2.1 oldEntryIn ((frame.inflated data).strong _ _)
      (entry_from_child ownCertificate) (entry_from_child otherCertificate)
  exact ⟨covered.1, regionEq, entryEq⟩

noncomputable def inflationMaximumPositionLabels
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) :
    LabelIso (CanonicalCleanRegion (frame.inflated data))
      {q // CanonicalInflatablePosition core q} where
  forward region := ⟨frame.label region.val.2,
    (inflation_frame_maximal_clean_region_identification frame data
      region.val.1 region.val.2 region.property).1⟩
  backward q := ⟨((fun a => frame.label a = q.val), frame.entry q.val),
    inflation_frame_position_is_maximal_clean_region frame data q.val q.property⟩
  left_inverse := by
    intro region
    have identified := inflation_frame_maximal_clean_region_identification frame data
      region.val.1 region.val.2 region.property
    apply Subtype.ext
    exact Prod.ext identified.2.1.symm identified.2.2.symm
  right_inverse := by
    intro q
    exact Subtype.ext (frame.entry_in q.val)

end ReducibleFlow.Formal

