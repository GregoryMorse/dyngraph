module
public import HierarchyDescentsRebase

@[expose] public section

/-! Whole original SCC and region recovery for the simultaneous canonical
core.  A region containing a selected maximal clean block survives with
its full class; any region inside such a block collapses to its entry. -/
namespace ReducibleFlow.Formal

universe u

theorem canonical_core_deleted_reach_iff (state : MarkedStrongState.{u})
    (h a b : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 h) :
    Reach (deleteVertex state.relation h) a b ↔
      Reach (deleteVertex (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state h))
        (canonicalMarkedCoreVertex state a) (canonicalMarkedCoreVertex state b) := by
  have retained : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e → ¬ S h :=
    fun S e maximal => outside ⟨(S, e), maximal⟩
  constructor
  · exact canonical_clean_deleted_retained_projection state h outside
  · intro path
    by_cases different : a ≠ h
    · have imagesDifferent : canonicalMarkedCoreVertex state a ≠ canonicalMarkedCoreVertex state h := by
        intro same
        exact different ((canonical_marked_core_retained_fiber state h a retained).mp same.symm).symm
      exact quotient_deleted_reach_lift (canonical_marked_core_strong_fibers state) imagesDifferent path
    · have eq : a = h := Classical.not_not.mp different
      subst a
      have isolated : ∀ q, Reach (deleteVertex (canonicalMarkedCoreRelation state)
          (canonicalMarkedCoreVertex state h)) (canonicalMarkedCoreVertex state h) q →
          q = canonicalMarkedCoreVertex state h := by
        intro q reachable
        induction reachable with
        | refl => rfl
        | tail _ edge ih => exact False.elim (edge.1 ih)
      have same : h = b := (canonical_marked_core_retained_fiber state h b retained).mp
        (isolated _ path).symm
      subst b
      exact .refl

theorem canonical_core_deleted_scc_iff (state : MarkedStrongState.{u})
    (h t v : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 h) :
    DeletedSCC state.relation h t v ↔
      DeletedSCC (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state h)
        (canonicalMarkedCoreVertex state t) (canonicalMarkedCoreVertex state v) := by
  have retained : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e → ¬ S h :=
    fun S e maximal => outside ⟨(S, e), maximal⟩
  have distinct : v ≠ h ↔ canonicalMarkedCoreVertex state v ≠ canonicalMarkedCoreVertex state h := by
    constructor
    · intro ne same
      exact ne ((canonical_marked_core_retained_fiber state h v retained).mp same.symm).symm
    · intro ne same
      exact ne (congrArg (canonicalMarkedCoreVertex state) same)
  exact and_congr distinct (and_congr (canonical_core_deleted_reach_iff state h t v outside)
    (canonical_core_deleted_reach_iff state h v t outside))

theorem canonical_core_deleted_scc_image (state : MarkedStrongState.{u})
    (h t : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 h) :
    imageSet (canonicalMarkedCoreVertex state) (DeletedSCC state.relation h t) =
      DeletedSCC (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state h)
        (canonicalMarkedCoreVertex state t) := by
  funext q
  apply propext
  constructor
  · rintro ⟨v, member, image⟩
    exact image ▸ (canonical_core_deleted_scc_iff state h t v outside).mp member
  · intro member
    obtain ⟨v, image⟩ := canonical_marked_core_vertex_onto state q
    exact ⟨v, (canonical_core_deleted_scc_iff state h t v outside).mpr (image ▸ member), image⟩

theorem canonical_core_deleted_scc_common_entry (state : MarkedStrongState.{u})
    (h t b : state.carrier) (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 h)
    (entry : ∀ a d, ¬ DeletedSCC state.relation h t a → DeletedSCC state.relation h t d →
      state.relation a d → d = b) :
    ∀ q r, ¬ DeletedSCC (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state h)
      (canonicalMarkedCoreVertex state t) q →
      DeletedSCC (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state h)
        (canonicalMarkedCoreVertex state t) r →
      canonicalMarkedCoreRelation state q r → r = canonicalMarkedCoreVertex state b := by
  intro q r absent member edge
  obtain ⟨_, a, d, aq, dr, original⟩ := edge
  have ha : ¬ DeletedSCC state.relation h t a := fun ha =>
    absent (aq ▸ (canonical_core_deleted_scc_iff state h t a outside).mp ha)
  have hd := (canonical_core_deleted_scc_iff state h t d outside).mpr (dr ▸ member)
  exact dr.symm.trans (congrArg (canonicalMarkedCoreVertex state) (entry a d ha hd original))

/-- Every genuine old node whose header lies in a selected maximal
region becomes EXACTLY that entry singleton, including all its descendants. -/
theorem canonical_core_hierarchy_node_singleton (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (e : state.carrier)
    (descent : HierarchyDescent state.relation (fun _ => True) state.header S e)
    (region : CanonicalCleanRegion state) (member : region.val.1 e) :
    imageSet (canonicalMarkedCoreVertex state) S =
      fun q => q = canonicalMarkedCoreVertex state region.val.2 := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have subset := (hierarchy_descent_header_membership_iff hierarchy
    (fun v _ => by simpa only [inside_true_eq] using state.strong state.header v)
    descent region.property.1.1).mp member
  have entryIn := descent_header_in hierarchy descent
  funext q
  apply propext
  constructor
  · rintro ⟨v, hv, image⟩
    exact image.symm.trans (canonical_marked_core_collapses_to_entry state region.val.1
      region.val.2 v region.property (subset v hv))
  · intro image
    exact ⟨e, entryIn, (canonical_marked_core_collapses_to_entry state region.val.1
      region.val.2 e region.property member).trans image.symm⟩

/-- A surviving old node recovers ALL its physical vertices from the
core image.  Selected regions that meet it are entirely contained in it. -/
theorem canonical_core_hierarchy_node_preimage_iff (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (e v : state.carrier)
    (descent : HierarchyDescent state.relation (fun _ => True) state.header S e)
    (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 e) :
    imageSet (canonicalMarkedCoreVertex state) S (canonicalMarkedCoreVertex state v) ↔ S v := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  constructor
  · rintro ⟨a, member, image⟩
    rcases (canonical_marked_core_vertex_eq_iff state a v).mp image
      with eq | ⟨T, f, maximal, ha, hv⟩
    · exact eq ▸ member
    · let region : CanonicalCleanRegion state := ⟨(T, f), maximal⟩
      rcases hierarchy_descents_laminar hierarchy
        (fun w _ => by simpa only [inside_true_eq] using state.strong state.header w)
        descent maximal.1.1 with subset | subset | disjoint
      · exact False.elim (outside region (subset e (descent_header_in hierarchy descent)))
      · exact subset v hv
      · exact False.elim (disjoint a member ha)
  · intro member
    exact ⟨v, member, rfl⟩

theorem canonical_core_hierarchy_node_common_entry (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (e : state.carrier)
    (descent : HierarchyDescent state.relation (fun _ => True) state.header S e)
    (outside : ∀ region : CanonicalCleanRegion state, ¬ region.val.1 e) :
    ∀ q r, ¬ imageSet (canonicalMarkedCoreVertex state) S q →
      imageSet (canonicalMarkedCoreVertex state) S r → canonicalMarkedCoreRelation state q r →
      r = canonicalMarkedCoreVertex state e := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have entry := entry_from_child (descent_hierarchy hierarchy descent)
  intro q r absent member edge
  obtain ⟨_, a, d, aq, dr, original⟩ := edge
  have ha : ¬ S a := fun ha => absent ⟨a, ha, aq⟩
  have hd := (canonical_core_hierarchy_node_preimage_iff state S e d descent outside).mp (dr ▸ member)
  exact dr.symm.trans (congrArg (canonicalMarkedCoreVertex state) (entry a d ha hd original))

end ReducibleFlow.Formal

