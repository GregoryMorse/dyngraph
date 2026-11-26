module
public import CanonicalCoreInflationExtraction

@[expose] public section

/-! Genuine core hierarchy nodes lift to whole physical fiber unions in
independent safe inflation frames.  Core singleton-clean leaves become
real original h-regions, rather than being assumed regions. -/
namespace ReducibleFlow.Formal

universe u v

theorem inflation_frame_deleted_scc_iff {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (q : core.carrier) (singleton : ∀ a, frame.label a = q → a = frame.entry q)
    (t a : V) :
    DeletedSCC (singleEntryInflationRelation data) (frame.entry q) t a ↔
      DeletedSCC core.relation q (frame.label t) (frame.label a) := by
  have reachIff : ∀ x y,
      Reach (deleteVertex (singleEntryInflationRelation data) (frame.entry q)) x y ↔
        Reach (deleteVertex core.relation q) (frame.label x) (frame.label y) := by
    intro x y
    constructor
    · intro path
      apply reach_map_skipping frame.label ?_ path
      intro b c edge
      by_cases same : frame.label b = frame.label c
      · exact Or.inl same
      · have original := edge.2.2
        rcases original with internal | crossed
        · exact False.elim (same (data.internal_supported b c internal))
        · exact Or.inr ⟨fun eq => edge.1 (singleton b eq),
            fun eq => edge.2.1 (singleton c eq), data.outgoing_supported b (frame.label c) crossed.2.2⟩
    · intro path
      by_cases different : x ≠ frame.entry q
      · have imageDifferent : frame.label x ≠ frame.label (frame.entry q) := by
          intro same
          exact different (singleton x (same.trans (frame.entry_in q)))
        have quotientPath : Reach (deleteVertex (quotientRelation (singleEntryInflationRelation data) frame.label)
            (frame.label (frame.entry q))) (frame.label x) (frame.label y) := by
          rw [single_entry_inflation_quotient data frame.entry_in frame.core_loopless, frame.entry_in q]
          exact path
        exact quotient_deleted_reach_lift (single_entry_inflation_strong_fibers data) imageDifferent quotientPath
      · have eq : x = frame.entry q := Classical.not_not.mp different
        subst x
        rw [frame.entry_in q] at path
        have isolated : ∀ r, Reach (deleteVertex core.relation q) q r → r = q := by
          intro r reachable
          induction reachable with
          | refl => rfl
          | tail _ edge ih => exact False.elim (edge.1 ih)
        have same := singleton y (isolated _ path)
        subst y
        exact .refl
  have differentIff : a ≠ frame.entry q ↔ frame.label a ≠ q :=
    ⟨fun ne eq => ne (singleton a eq), fun ne eq => ne ((congrArg frame.label eq).trans (frame.entry_in q))⟩
  exact and_congr differentIff (and_congr (reachIff t a) (reachIff a t))

/-- A genuine node with a proper child cannot itself be a singleton-clean
position. Thus its physical entry fiber is necessarily protected. -/
theorem inflation_parent_header_not_inflatable (core : MarkedStrongState.{u})
    (P : core.carrier → Prop) (p t : core.carrier)
    (descent : HierarchyDescent core.relation (fun _ => True) core.header P p)
    (member : P t) (different : t ≠ p) : ¬ CanonicalInflatablePosition core p := by
  intro position
  have hierarchy := (hierarchy_characterization core.vertices.elements core.vertices.complete
    (core.strong core.header)).mp core.headerValid
  have subset := (hierarchy_descent_header_membership_iff hierarchy
    (fun a _ => by simpa only [inside_true_eq] using core.strong core.header a)
    descent position.2.2).mp rfl
  exact different (subset t member)

theorem inflation_frame_hierarchy_descent_lift {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (P : core.carrier → Prop) (p : core.carrier)
    (descent : HierarchyDescent core.relation (fun _ => True) core.header P p) :
    HierarchyDescent (singleEntryInflationRelation data) (fun _ => True) (frame.entry core.header)
      (fun a => P (frame.label a)) (frame.entry p) := by
  have coreHierarchy := (hierarchy_characterization core.vertices.elements core.vertices.complete
    (core.strong core.header)).mp core.headerValid
  let inflated := frame.inflated data
  have hierarchy := (hierarchy_characterization inflated.vertices.elements inflated.vertices.complete
    (inflated.strong inflated.header)).mp inflated.headerValid
  change EntryHierarchy (singleEntryInflationRelation data) (fun _ => True) (frame.entry core.header) at hierarchy
  induction descent with
  | self => exact .self
  | @child S s t e parent member different childEntry childCertificate ih =>
    have absent := inflation_parent_header_not_inflatable core S s t parent member different
    have singleton := frame.noninflatable_singleton s absent
    have oldMember : (fun a => S (frame.label a)) (frame.entry t) := by
      simpa only [frame.entry_in t] using member
    have oldDifferent : frame.entry t ≠ frame.entry s :=
      fun same => different ((frame.entry_in t).symm.trans ((congrArg frame.label same).trans (frame.entry_in s)))
    have oldParent := descent_hierarchy hierarchy ih
    have newParent := descent_hierarchy coreHierarchy parent
    have coreGlobal := child_region_global_scc (entry_from_child newParent) member
    have oldGlobal := child_region_global_scc (entry_from_child oldParent) oldMember
    have regionEq : (fun a => ChildRegion core.relation S s t (frame.label a)) =
        ChildRegion (singleEntryInflationRelation data) (fun a => S (frame.label a))
          (frame.entry s) (frame.entry t) := by
      rw [coreGlobal, oldGlobal]
      funext a
      apply propext
      simpa only [frame.entry_in t] using (inflation_frame_deleted_scc_iff frame data s singleton (frame.entry t) a).symm
    have oldEntry : ChildRegion (singleEntryInflationRelation data) (fun a => S (frame.label a))
        (frame.entry s) (frame.entry t) (frame.entry e) := by
      rw [← regionEq]
      simpa only [frame.entry_in e] using childEntry
    have ports : ∀ a b, ¬ ChildRegion (singleEntryInflationRelation data) (fun a => S (frame.label a))
        (frame.entry s) (frame.entry t) a →
        ChildRegion (singleEntryInflationRelation data) (fun a => S (frame.label a))
          (frame.entry s) (frame.entry t) b → singleEntryInflationRelation data a b → b = frame.entry e := by
      intro a b outside insideB edge
      rw [← regionEq] at outside insideB
      have separated : frame.label a ≠ frame.label b := by
        intro same
        apply outside
        simpa only [same] using insideB
      have outerEdge : core.relation (frame.label a) (frame.label b) := by
        rcases edge with internal | crossed
        · exact False.elim (separated (data.internal_supported a b internal))
        · exact data.outgoing_supported a (frame.label b) crossed.2.2
      have target := (entry_from_child childCertificate) (frame.label a) (frame.label b) outside insideB outerEdge
      exact (single_entry_inflation_common_entry data a b separated edge).trans (congrArg frame.entry target)
    cases oldParent with
    | node rootIn parentEntry header headerIn children =>
      have chosen := children (frame.entry t) oldMember oldDifferent
      have entryEq : frame.entry e = header (frame.entry t) :=
        common_entry_unique (fun h => h.2.1 rfl) oldEntry (inflated.strong _ _)
          ports (entry_from_child chosen)
      rw [← entryEq] at chosen
      rw [regionEq]
      exact .child ih oldMember oldDifferent oldEntry chosen

/-- Every allowed expanded cell is an ACTUAL proper clean h-region
of the independently assembled graph, with its full vertex class. -/
theorem inflation_frame_position_is_clean_region {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry)
    (q : core.carrier) (position : CanonicalInflatablePosition core q) :
    MarkedCleanHierarchyRegion (frame.inflated data) (fun a => frame.label a = q) (frame.entry q) := by
  refine ⟨inflation_frame_hierarchy_descent_lift frame data (fun r => r = q) q position.2.2, ?_, ?_⟩
  · intro member
    exact position.1 ((frame.entry_in core.header).symm.trans member).symm
  · intro a member marked
    exact position.2.1 (member ▸ marked)

end ReducibleFlow.Formal

