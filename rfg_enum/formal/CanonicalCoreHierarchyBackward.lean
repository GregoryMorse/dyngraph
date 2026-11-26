module
public import CanonicalCoreHierarchyForward

@[expose] public section

/-! Recover every genuine core hierarchy node from the ORIGINAL hierarchy,
and derive that every proper clean core region is a singleton. -/
namespace ReducibleFlow.Formal

universe u

theorem canonical_core_hierarchy_descent_backward (state : MarkedStrongState.{u})
    (T : CanonicalMarkedCoreVertex state → Prop) (b : CanonicalMarkedCoreVertex state)
    (descent : HierarchyDescent (canonicalMarkedCoreRelation state) (fun _ => True)
      (canonicalMarkedCoreVertex state state.header) T b) :
    ∃ S e, HierarchyDescent state.relation (fun _ => True) state.header S e ∧
      imageSet (canonicalMarkedCoreVertex state) S = T ∧ canonicalMarkedCoreVertex state e = b := by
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
    refine ⟨fun _ => True, state.header, .self, ?_, rfl⟩
    funext q
    apply propext
    constructor
    · exact fun _ => True.intro
    · intro _
      obtain ⟨v, image⟩ := canonical_marked_core_vertex_onto state q
      exact ⟨v, True.intro, image⟩
  | @child P p t e parent member different headerIn certificate ih =>
    obtain ⟨S, b, oldParentDescent, imageEq, rootEq⟩ := ih
    rw [← imageEq] at member headerIn certificate ⊢
    rw [← rootEq] at different headerIn certificate ⊢
    by_cases collapsed : ∃ region : CanonicalCleanRegion state, region.val.1 b
    · obtain ⟨region, hb⟩ := collapsed
      have singleton := canonical_core_hierarchy_node_singleton state S b oldParentDescent region hb
      have tEq : t = canonicalMarkedCoreVertex state region.val.2 := by
        rw [singleton] at member
        exact member
      have bEq := canonical_marked_core_collapses_to_entry state region.val.1 region.val.2 b
        region.property hb
      exact False.elim (different (tEq.trans bEq.symm))
    · have exterior : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 b :=
        fun region member => collapsed ⟨region, member⟩
      obtain ⟨a, ha, imageT⟩ := member
      have aNe : a ≠ b := fun same => different (imageT.symm.trans (congrArg (canonicalMarkedCoreVertex state) same))
      have oldParent := descent_hierarchy originalHierarchy oldParentDescent
      cases oldParent with
      | node oldRootIn oldEntry oldHeader oldHeaderIn oldChildren =>
        let U := ChildRegion state.relation S b a
        let c := oldHeader a
        have oldChildEntry : U c := oldHeaderIn a ha aNe
        have oldChildCertificate : EntryHierarchy state.relation U c := oldChildren a ha aNe
        have oldChildDescent : HierarchyDescent state.relation (fun _ => True) state.header U c :=
          .child oldParentDescent ha aNe oldChildEntry oldChildCertificate
        have newParent := descent_hierarchy coreHierarchy
          (canonical_core_hierarchy_descent_forward state S b oldParentDescent)
        have newMember : imageSet (canonicalMarkedCoreVertex state) S t := ⟨a, ha, imageT⟩
        have newGlobal := child_region_global_scc (entry_from_child newParent) newMember
        have oldGlobal : U = DeletedSCC state.relation b a := child_region_global_scc oldEntry ha
        have regionEq : imageSet (canonicalMarkedCoreVertex state) U =
            ChildRegion (canonicalMarkedCoreRelation state) (imageSet (canonicalMarkedCoreVertex state) S)
              (canonicalMarkedCoreVertex state b) t := by
          rw [oldGlobal, canonical_core_deleted_scc_image state b a exterior, imageT, ← newGlobal]
        have mappedChild := descent_hierarchy coreHierarchy
          (canonical_core_hierarchy_descent_forward state U c oldChildDescent)
        rw [regionEq] at mappedChild
        have newEntry : ChildRegion (canonicalMarkedCoreRelation state)
            (imageSet (canonicalMarkedCoreVertex state) S) (canonicalMarkedCoreVertex state b) t
            (canonicalMarkedCoreVertex state c) := regionEq ▸ ⟨c, oldChildEntry, rfl⟩
        have entryEq : canonicalMarkedCoreVertex state c = e :=
          common_entry_unique (fun h => h.2.1 rfl) newEntry (core.strong _ _)
            (entry_from_child mappedChild) (entry_from_child certificate)
        exact ⟨U, c, oldChildDescent, regionEq, entryEq⟩

/-- The actual simultaneous core has no proper fat mark-free h-region.
This is derived from BOTH hierarchy maps and full maximal selection, not
assumed as a grammar hypothesis. -/
theorem canonical_core_proper_clean_region_singleton (state : MarkedStrongState.{u})
    (T : CanonicalMarkedCoreVertex state → Prop) (b : CanonicalMarkedCoreVertex state)
    (descent : HierarchyDescent (canonicalMarkedCoreRelation state) (fun _ => True)
      (canonicalMarkedCoreVertex state state.header) T b)
    (proper : ¬ T (canonicalMarkedCoreVertex state state.header))
    (clean : ∀ q, T q → ¬ (canonicalMarkedCleanCore state).marks q) :
    ∃ q, T = fun r => r = q := by
  obtain ⟨S, e, original, imageEq, _⟩ := canonical_core_hierarchy_descent_backward state T b descent
  have oldProper : ¬ S state.header := fun member => proper (imageEq ▸ ⟨state.header, member, rfl⟩)
  have oldClean : ∀ v, S v → ¬ state.marks v := by
    intro v member marked
    exact clean (canonicalMarkedCoreVertex state v) (imageEq ▸ ⟨v, member, rfl⟩) ⟨v, marked, rfl⟩
  obtain ⟨U, c, maximal, contains⟩ := marked_maximal_clean_region_extension state S e
    ⟨original, oldProper, oldClean⟩
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  let region : CanonicalCleanRegion state := ⟨(U, c), maximal⟩
  refine ⟨canonicalMarkedCoreVertex state c, ?_⟩
  exact imageEq.symm.trans (canonical_core_hierarchy_node_singleton state S e original region
    (contains e (descent_header_in hierarchy original)))

end ReducibleFlow.Formal

