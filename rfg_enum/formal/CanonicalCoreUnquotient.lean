module
public import CanonicalCoreUnquotientGeometry

@[expose] public section

/-! Reverse reducibility for the actual simultaneous canonical clean
core.  Local and quotient HU partitions are assembled into a genuine
acyclic part of the ORIGINAL graph, with every omitted arc justified. -/
namespace ReducibleFlow.Formal

universe u

def canonicalCleanCoreForward (state : MarkedStrongState.{u})
    (A : CanonicalMarkedCoreVertex state → CanonicalMarkedCoreVertex state → Prop)
    (a b : state.carrier) : Prop :=
  (∃ region : CanonicalCleanRegion state, region.val.1 a ∧ region.val.1 b ∧
    canonicalCleanInnerForward state region a b) ∨
      (state.relation a b ∧ A (canonicalMarkedCoreVertex state a) (canonicalMarkedCoreVertex state b))

theorem canonical_clean_core_forward_acyclic (state : MarkedStrongState.{u})
    (A : CanonicalMarkedCoreVertex state → CanonicalMarkedCoreVertex state → Prop)
    (subset : ∀ q r, A q r → canonicalMarkedCoreRelation state q r)
    (acyclic : Acyclic A) : Acyclic (canonicalCleanCoreForward state A) := by
  have project : ∀ a b, canonicalCleanCoreForward state A a b →
      canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b ∨
      A (canonicalMarkedCoreVertex state a) (canonicalMarkedCoreVertex state b) := by
    intro a b edge
    rcases edge with ⟨region, ha, hb, _⟩ | ⟨_, outer⟩
    · exact Or.inl ((canonical_marked_core_collapses_to_entry state region.val.1
        region.val.2 a region.property ha).trans
        (canonical_marked_core_collapses_to_entry state region.val.1
          region.val.2 b region.property hb).symm)
    · exact Or.inr outer
  apply acyclic_fiber_assembly (canonicalMarkedCoreVertex state) acyclic project
  intro a b edge same path
  have localEdge : ∃ region : CanonicalCleanRegion state,
      region.val.1 a ∧ region.val.1 b ∧ canonicalCleanInnerForward state region a b := by
    rcases edge with inner | ⟨_, outer⟩
    · exact inner
    · exact False.elim ((subset _ _ outer).1 same)
  obtain ⟨region, ha, _, retained⟩ := localEdge
  have image : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state region.val.2 :=
    canonical_marked_core_collapses_to_entry state region.val.1 region.val.2 a region.property ha
  have localPath : Reach (canonicalCleanInnerForward state region) b a := by
    apply reach_mono ?_ path
    intro x y edge
    rcases edge.2.2 with ⟨other, hx, _, localArc⟩ | ⟨_, outer⟩
    · have inRegion : region.val.1 x := (canonical_marked_core_entry_fiber state
        region.val.1 region.val.2 x region.property).mp (edge.1.trans image)
      have regionEq := canonical_clean_region_overlap_eq state other region x hx inRegion
      exact regionEq ▸ localArc
    · exact False.elim ((subset _ _ outer).1 (edge.1.trans edge.2.1.symm))
  exact (canonical_clean_inner_forward_spec state region).2.1 a b retained localPath

/-- Full unquotient at ANY root outside all selected clean regions.
Every local certificate is derived from the original h-hierarchy. -/
theorem canonical_clean_core_unquotient_hu (state : MarkedStrongState.{u})
    (root : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 root)
    (outer : HUreducible (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state root)) :
    HUreducible state.relation root := by
  classical
  obtain ⟨A, outerSubset, outerAcyclic, outerBack⟩ := outer
  refine ⟨canonicalCleanCoreForward state A, ?_,
    canonical_clean_core_forward_acyclic state A outerSubset outerAcyclic, ?_⟩
  · intro a b edge
    rcases edge with ⟨region, _, _, localArc⟩ | ⟨original, _⟩
    · exact ((canonical_clean_inner_forward_spec state region).1 a b localArc).2.2
    · exact original
  · intro a d edge omitted
    by_cases same : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state d
    · rcases (canonical_marked_core_vertex_eq_iff state a d).mp same
        with eq | ⟨S, e, maximal, ha, hd⟩
      · subst d
        exact dominates_self state.relation root a
      · let region : CanonicalCleanRegion state := ⟨(S, e), maximal⟩
        have missing : ¬ canonicalCleanInnerForward state region a d :=
          fun retained => omitted (Or.inl ⟨region, ha, hd, retained⟩)
        have localDom := (canonical_clean_inner_forward_spec state region).2.2 a d
          ⟨ha, hd, edge⟩ missing
        have entry := (maximalMarkedCleanBlock state S e maximal).commonEntry
        exact (region_dominates_iff entry (outside region) hd ha (state.strong root e)).mpr localDom
    · have missing : ¬ A (canonicalMarkedCoreVertex state a) (canonicalMarkedCoreVertex state d) :=
        fun retained => omitted (Or.inr ⟨edge, retained⟩)
      have dom := outerBack _ _ ⟨same, a, d, rfl, rfl, edge⟩ missing
      by_cases member : ∃ region : CanonicalCleanRegion state, region.val.1 d
      · obtain ⟨region, hd⟩ := member
        have ha : ¬ region.val.1 a := by
          intro ha
          exact same ((canonical_marked_core_collapses_to_entry state region.val.1
            region.val.2 a region.property ha).trans
            (canonical_marked_core_collapses_to_entry state region.val.1
              region.val.2 d region.property hd).symm)
        have eq : d = region.val.2 :=
          (maximalMarkedCleanBlock state region.val.1 region.val.2 region.property).commonEntry
            a d ha hd edge
        rw [eq] at dom
        exact eq ▸ canonical_clean_entry_dominates_lift state region (outside region) dom
      · have exterior : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 d :=
          fun region hd => member ⟨region, hd⟩
        exact canonical_clean_retained_dominates_lift state d exterior dom

/-- Literal original T1/T2 equivalence for every exterior root. -/
theorem canonical_clean_core_outside_validity_iff (state : MarkedStrongState.{u})
    (root : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 root) :
    T1T2Collapse state.relation root ↔
      T1T2Collapse (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state root) := by
  constructor
  · intro valid
    exact quotient_reducible state.vertices.elements state.vertices.complete
      (canonical_marked_core_vertex_onto state) (canonical_marked_core_strong_fibers state)
      (state.strong root) valid
  · intro valid
    exact (finite_collapse_iff_hu state.vertices.elements state.vertices.complete
      (state.strong root)).mpr
      (canonical_clean_core_unquotient_hu state root outside (collapse_hu valid))

/-- The original simultaneous maximal mark-free core preserves ALL
physical mark validities in BOTH directions.  No marked validity is assumed. -/
theorem canonical_marked_core_joint_validity_iff (state : MarkedStrongState.{u}) :
    state.AllMarksValid ↔ (canonicalMarkedCleanCore state).AllMarksValid := by
  constructor
  · exact canonical_marked_core_joint_validity_forward state
  · intro valid v marked
    have exterior : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 v :=
      fun region member => region.property.1.2.2 v member marked
    exact (canonical_clean_core_outside_validity_iff state v exterior).mpr
      (valid (canonicalMarkedCoreVertex state v) ⟨v, marked, rfl⟩)

end ReducibleFlow.Formal

