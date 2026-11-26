module
public import InflationHierarchyLift

@[expose] public section

/-! Whole original hierarchy nodes whose headers lie outside inflatable
cells project to genuine core nodes. This excludes extra exterior clean
regions without assuming maximality of the assembled cells. -/
namespace ReducibleFlow.Formal

universe u v

theorem inflation_frame_exterior_hierarchy_projection
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (S : V → Prop) (e : V)
    (descent : HierarchyDescent (singleEntryInflationRelation data)
      (fun _ => True) (frame.entry core.header) S e)
    (absent : ¬ CanonicalInflatablePosition core (frame.label e)) :
    ∃ P p, HierarchyDescent core.relation (fun _ => True) core.header P p ∧
      S = (fun a => P (frame.label a)) ∧ e = frame.entry p := by
  let inflated := frame.inflated data
  have hierarchy := (hierarchy_characterization inflated.vertices.elements inflated.vertices.complete
    (inflated.strong inflated.header)).mp inflated.headerValid
  change EntryHierarchy (singleEntryInflationRelation data) (fun _ => True)
    (frame.entry core.header) at hierarchy
  have flow : FlowOn (singleEntryInflationRelation data) (fun _ => True) (frame.entry core.header) := by
    intro a _
    rw [inside_true_eq]
    exact inflated.strong inflated.header a
  have coreHierarchy := (hierarchy_characterization core.vertices.elements core.vertices.complete
    (core.strong core.header)).mp core.headerValid
  revert absent
  induction descent with
  | self => intro _; exact ⟨(fun _ => True), core.header, .self, rfl, rfl⟩
  | @child S s t e parent member different childEntry childCertificate ih =>
    intro absent
    by_cases parentPosition : CanonicalInflatablePosition core (frame.label s)
    · have cell := inflation_frame_position_is_clean_region frame data (frame.label s) parentPosition
      have contained := (hierarchy_descent_header_membership_iff hierarchy flow parent cell.1).mp rfl
      have entryImage : frame.label e = frame.label s := contained e childEntry.1
      exact False.elim (absent (entryImage ▸ parentPosition))
    · obtain ⟨P, p, coreParent, regionEq, headerEq⟩ := ih parentPosition
      have parentAbsent : ¬ CanonicalInflatablePosition core p := by
        intro position
        apply parentPosition
        simpa only [headerEq, frame.entry_in p] using position
      have singleton := frame.noninflatable_singleton p parentAbsent
      rw [regionEq] at member childEntry childCertificate
      rw [headerEq] at different childEntry childCertificate
      have targetDifferent : frame.label t ≠ p :=
        fun same => different (singleton t same)
      have oldParent : EntryHierarchy (singleEntryInflationRelation data)
          (fun a => P (frame.label a)) (frame.entry p) := by
        rw [← regionEq, ← headerEq]
        exact descent_hierarchy hierarchy parent
      have newParent := descent_hierarchy coreHierarchy coreParent
      cases newParent with
      | node rootIn parentEntry header headerIn children =>
        have coreChild := children (frame.label t) member targetDifferent
        have coreEntry := headerIn (frame.label t) member targetDifferent
        have coreGlobal := child_region_global_scc parentEntry member
        have oldGlobal := child_region_global_scc (entry_from_child oldParent) member
        have childEq : ChildRegion (singleEntryInflationRelation data)
            (fun a => P (frame.label a)) (frame.entry p) t =
            (fun a => ChildRegion core.relation P p (frame.label t) (frame.label a)) := by
          rw [coreGlobal, oldGlobal]
          funext a
          apply propext
          exact inflation_frame_deleted_scc_iff frame data p singleton t a
        have physicalEntry : ChildRegion (singleEntryInflationRelation data)
            (fun a => P (frame.label a)) (frame.entry p) t (frame.entry (header (frame.label t))) := by
          rw [childEq]
          simpa only [frame.entry_in] using coreEntry
        have ports : ∀ a b, ¬ ChildRegion (singleEntryInflationRelation data)
            (fun a => P (frame.label a)) (frame.entry p) t a →
            ChildRegion (singleEntryInflationRelation data)
              (fun a => P (frame.label a)) (frame.entry p) t b →
            singleEntryInflationRelation data a b → b = frame.entry (header (frame.label t)) := by
          intro a b outside insideB edge
          rw [childEq] at outside insideB
          have separated : frame.label a ≠ frame.label b := by
            intro same
            apply outside
            simpa only [same] using insideB
          have outerEdge : core.relation (frame.label a) (frame.label b) := by
            rcases edge with internal | crossed
            · exact False.elim (separated (data.internal_supported a b internal))
            · exact data.outgoing_supported a (frame.label b) crossed.2.2
          have target := (entry_from_child coreChild) (frame.label a) (frame.label b) outside insideB outerEdge
          exact (single_entry_inflation_common_entry data a b separated edge).trans (congrArg frame.entry target)
        have entryEq : frame.entry (header (frame.label t)) = e :=
          common_entry_unique (fun h => h.2.1 rfl) physicalEntry (inflated.strong _ _)
            ports (entry_from_child childCertificate)
        refine ⟨ChildRegion core.relation P p (frame.label t), header (frame.label t),
          .child coreParent member targetDifferent coreEntry coreChild, ?_, entryEq.symm⟩
        rw [regionEq, headerEq]
        exact childEq

end ReducibleFlow.Formal

