module
public import CanonicalMarkedCleanCore

@[expose] public section

/-! Common entries and actual local HU certificates for the simultaneous
canonical clean core.  These facts refer to ALL selected original regions,
not to hypothetical fibers supplied by a counting grammar. -/
namespace ReducibleFlow.Formal

universe u

def CanonicalCleanRegion (state : MarkedStrongState.{u}) :=
  {candidate : (state.carrier → Prop) × state.carrier //
    MaximalMarkedCleanHierarchyRegion state candidate.1 candidate.2}

theorem canonical_clean_region_overlap_eq (state : MarkedStrongState.{u})
    (R T : CanonicalCleanRegion state) (v : state.carrier)
    (first : R.val.1 v) (second : T.val.1 v) : R = T := by
  have same : R.val.1 = T.val.1 := by
    rcases marked_maximal_clean_regions_eq_or_disjoint state R.val.1 T.val.1
      R.val.2 T.val.2 R.property T.property with eq | disjoint
    · exact eq
    · exact False.elim (disjoint v first second)
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have other := T.property.1.1
  rw [← same] at other
  have headers := hierarchy_descent_header_unique hierarchy
    (fun a _ => by simpa only [inside_true_eq] using state.strong state.header a)
    R.property.1.1 other
  exact Subtype.ext (Prod.ext same headers)

theorem canonical_clean_region_hu (state : MarkedStrongState.{u})
    (region : CanonicalCleanRegion state) :
    HUreducible (inside state.relation region.val.1) region.val.2 := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  exact hierarchy_hu (descent_hierarchy hierarchy region.property.1.1)

noncomputable def canonicalCleanInnerForward (state : MarkedStrongState.{u})
    (region : CanonicalCleanRegion state) : state.carrier → state.carrier → Prop :=
  Classical.choose (canonical_clean_region_hu state region)

theorem canonical_clean_inner_forward_spec (state : MarkedStrongState.{u})
    (region : CanonicalCleanRegion state) :
    (∀ a b, canonicalCleanInnerForward state region a b →
      inside state.relation region.val.1 a b) ∧
      Acyclic (canonicalCleanInnerForward state region) ∧
      (∀ a b, inside state.relation region.val.1 a b →
        ¬ canonicalCleanInnerForward state region a b →
        Dominates (inside state.relation region.val.1) region.val.2 b a) :=
  Classical.choose_spec (canonical_clean_region_hu state region)

/-- Avoiding a genuine entry from outside its original region avoids
that ENTIRE fiber in the actual simultaneous quotient. -/
theorem canonical_clean_deleted_entry_projection (state : MarkedStrongState.{u})
    (region : CanonicalCleanRegion state) {root w : state.carrier}
    (outside : ¬ region.val.1 root)
    (path : Reach (deleteVertex state.relation region.val.2) root w) :
    Reach (deleteVertex (canonicalMarkedCoreRelation state)
      (canonicalMarkedCoreVertex state region.val.2))
      (canonicalMarkedCoreVertex state root) (canonicalMarkedCoreVertex state w) := by
  have entry := (maximalMarkedCleanBlock state region.val.1 region.val.2 region.property).commonEntry
  have project : ∀ v, Reach (deleteVertex state.relation region.val.2) root v →
      ¬ region.val.1 v ∧
      Reach (deleteVertex (canonicalMarkedCoreRelation state)
        (canonicalMarkedCoreVertex state region.val.2))
        (canonicalMarkedCoreVertex state root) (canonicalMarkedCoreVertex state v) := by
    intro v reachable
    induction reachable with
    | refl => exact ⟨outside, .refl⟩
    | @tail a b pre edge ih =>
      have absent : ¬ region.val.1 b := outside_stays_outside entry (.tail pre edge) outside
      refine ⟨absent, ?_⟩
      by_cases same : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b
      · exact same ▸ ih.2
      · refine .tail ih.2 ⟨?_, ?_, same, a, b, rfl, rfl, edge.2.2⟩
        · intro eq
          exact ih.1 ((canonical_marked_core_entry_fiber state region.val.1
            region.val.2 a region.property).mp eq)
        · intro eq
          exact absent ((canonical_marked_core_entry_fiber state region.val.1
            region.val.2 b region.property).mp eq)
  exact (project w path).2

theorem canonical_clean_entry_dominates_lift (state : MarkedStrongState.{u})
    (region : CanonicalCleanRegion state) {root w : state.carrier}
    (outside : ¬ region.val.1 root)
    (dom : Dominates (canonicalMarkedCoreRelation state)
      (canonicalMarkedCoreVertex state root) (canonicalMarkedCoreVertex state region.val.2)
      (canonicalMarkedCoreVertex state w)) :
    Dominates state.relation root region.val.2 w := by
  classical
  have entry := (maximalMarkedCleanBlock state region.val.1 region.val.2 region.property).commonEntry
  by_cases member : region.val.1 w
  · exact common_entry_dominates entry outside member
  · rcases dom with same | same | noPath
    · exact False.elim (outside ((canonical_marked_core_entry_fiber state region.val.1
        region.val.2 root region.property).mp same.symm))
    · exact False.elim (member ((canonical_marked_core_entry_fiber state region.val.1
        region.val.2 w region.property).mp same.symm))
    · exact Or.inr (Or.inr (fun path =>
        noPath (canonical_clean_deleted_entry_projection state region outside path)))

theorem canonical_clean_deleted_retained_projection (state : MarkedStrongState.{u})
    (d : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 d)
    {root w : state.carrier} (path : Reach (deleteVertex state.relation d) root w) :
    Reach (deleteVertex (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state d))
      (canonicalMarkedCoreVertex state root) (canonicalMarkedCoreVertex state w) := by
  have retained : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e → ¬ S d :=
    fun S e maximal => outside ⟨(S, e), maximal⟩
  apply reach_map_skipping (canonicalMarkedCoreVertex state) ?_ path
  intro a b edge
  by_cases same : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b
  · exact Or.inl same
  · refine Or.inr ⟨?_, ?_, same, a, b, rfl, rfl, edge.2.2⟩
    · intro eq
      exact edge.1 ((canonical_marked_core_retained_fiber state d a retained).mp eq.symm).symm
    · intro eq
      exact edge.2.1 ((canonical_marked_core_retained_fiber state d b retained).mp eq.symm).symm

theorem canonical_clean_retained_dominates_lift (state : MarkedStrongState.{u})
    (d : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 d)
    {root w : state.carrier}
    (dom : Dominates (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state root)
      (canonicalMarkedCoreVertex state d) (canonicalMarkedCoreVertex state w)) :
    Dominates state.relation root d w := by
  have retained : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e → ¬ S d :=
    fun S e maximal => outside ⟨(S, e), maximal⟩
  rcases dom with same | same | noPath
  · exact Or.inl ((canonical_marked_core_retained_fiber state d root retained).mp same)
  · exact Or.inr (Or.inl ((canonical_marked_core_retained_fiber state d w retained).mp same))
  · exact Or.inr (Or.inr (fun path =>
      noPath (canonical_clean_deleted_retained_projection state d outside path)))

end ReducibleFlow.Formal

