module
public import CanonicalCoreHierarchyRegions

@[expose] public section

/-! Every actual original hierarchy node maps to a genuine node of the
simultaneous canonical core hierarchy.  Descendants inside a contracted
maximal region map to its same singleton, rather than fictitious children. -/
namespace ReducibleFlow.Formal

universe u

theorem canonical_core_hierarchy_descent_forward (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (e : state.carrier)
    (descent : HierarchyDescent state.relation (fun _ => True) state.header S e) :
    HierarchyDescent (canonicalMarkedCoreRelation state) (fun _ => True)
      (canonicalMarkedCoreVertex state state.header)
      (imageSet (canonicalMarkedCoreVertex state) S) (canonicalMarkedCoreVertex state e) := by
  classical
  have originalHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  let core := canonicalMarkedCleanCore state
  have coreHierarchy := (hierarchy_characterization core.vertices.elements core.vertices.complete
    (core.strong core.header)).mp core.headerValid
  change EntryHierarchy (canonicalMarkedCoreRelation state) (fun _ => True)
    (canonicalMarkedCoreVertex state state.header) at coreHierarchy
  induction descent with
  | self =>
    have full : imageSet (canonicalMarkedCoreVertex state) (fun _ => True) = fun _ => True := by
      funext q
      apply propext
      constructor
      · exact fun _ => True.intro
      · intro _
        obtain ⟨v, image⟩ := canonical_marked_core_vertex_onto state q
        exact ⟨v, True.intro, image⟩
    rw [full]
    exact .self
  | @child P p t e parent member different oldEntry oldCertificate ih =>
    by_cases collapsed : ∃ region : CanonicalCleanRegion state, region.val.1 p
    · obtain ⟨region, containsHeader⟩ := collapsed
      have subset := (hierarchy_descent_header_membership_iff originalHierarchy
        (fun v _ => by simpa only [inside_true_eq] using state.strong state.header v)
        parent region.property.1.1).mp containsHeader
      have containsEntry := subset e oldEntry.1
      have childDescent : HierarchyDescent state.relation (fun _ => True) state.header
          (ChildRegion state.relation P p t) e :=
        .child parent member different oldEntry oldCertificate
      have parentImage := canonical_core_hierarchy_node_singleton state P p parent region containsHeader
      have childImage := canonical_core_hierarchy_node_singleton state
        (ChildRegion state.relation P p t) e childDescent region containsEntry
      have imagesSame := childImage.trans parentImage.symm
      have headersSame := (canonical_marked_core_collapses_to_entry state region.val.1
        region.val.2 e region.property containsEntry).trans
        (canonical_marked_core_collapses_to_entry state region.val.1
          region.val.2 p region.property containsHeader).symm
      rw [imagesSame, headersSame]
      exact ih
    · have exterior : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 p :=
        fun region member => collapsed ⟨region, member⟩
      have retained : ∀ T f, MaximalMarkedCleanHierarchyRegion state T f → ¬ T p :=
        fun T f maximal => exterior ⟨(T, f), maximal⟩
      have newDifferent : canonicalMarkedCoreVertex state t ≠ canonicalMarkedCoreVertex state p := by
        intro same
        exact different ((canonical_marked_core_retained_fiber state p t retained).mp same.symm).symm
      have oldParent := descent_hierarchy originalHierarchy parent
      have oldGlobal := child_region_global_scc (entry_from_child oldParent) member
      have oldChildEntry := entry_from_child oldCertificate
      rw [oldGlobal] at oldChildEntry
      have newParent := descent_hierarchy coreHierarchy ih
      cases newParent with
      | node rootIn parentEntry header headerIn children =>
        have newMember : imageSet (canonicalMarkedCoreVertex state) P (canonicalMarkedCoreVertex state t) :=
          ⟨t, member, rfl⟩
        have newGlobal := child_region_global_scc parentEntry newMember
        have regionEq : imageSet (canonicalMarkedCoreVertex state) (ChildRegion state.relation P p t) =
            ChildRegion (canonicalMarkedCoreRelation state)
              (imageSet (canonicalMarkedCoreVertex state) P)
              (canonicalMarkedCoreVertex state p) (canonicalMarkedCoreVertex state t) := by
          rw [oldGlobal, canonical_core_deleted_scc_image state p t exterior, ← newGlobal]
        have newEntry : ChildRegion (canonicalMarkedCoreRelation state)
            (imageSet (canonicalMarkedCoreVertex state) P)
            (canonicalMarkedCoreVertex state p) (canonicalMarkedCoreVertex state t)
            (canonicalMarkedCoreVertex state e) := regionEq ▸ ⟨e, oldEntry, rfl⟩
        have realEntry := canonical_core_deleted_scc_common_entry state p t e exterior oldChildEntry
        have newCommonEntry : ∀ q r, ¬ ChildRegion (canonicalMarkedCoreRelation state)
            (imageSet (canonicalMarkedCoreVertex state) P) (canonicalMarkedCoreVertex state p)
            (canonicalMarkedCoreVertex state t) q →
            ChildRegion (canonicalMarkedCoreRelation state) (imageSet (canonicalMarkedCoreVertex state) P)
              (canonicalMarkedCoreVertex state p) (canonicalMarkedCoreVertex state t) r →
            canonicalMarkedCoreRelation state q r → r = canonicalMarkedCoreVertex state e := by
          rw [newGlobal]
          exact realEntry
        have chosen := children (canonicalMarkedCoreVertex state t) newMember newDifferent
        have entryEq : canonicalMarkedCoreVertex state e = header (canonicalMarkedCoreVertex state t) :=
          common_entry_unique (fun h => h.2.1 rfl) newEntry (core.strong _ _)
            newCommonEntry (entry_from_child chosen)
        rw [← entryEq] at chosen
        rw [regionEq]
        exact .child ih newMember newDifferent newEntry chosen

end ReducibleFlow.Formal

