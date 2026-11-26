module
public import UniqueReturn

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- An exit source is a vertex of the region with an actual edge to its
complement.  No quotient edge or degree count is used as a substitute. -/
def ExitSource (E : V → V → Prop) (S : V → Prop) (a : V) : Prop :=
  S a ∧ ∃ b, ¬ S b ∧ E a b

theorem strong_region_has_exit {E : V → V → Prop} {S : V → Prop} {t h : V}
    (strong : Strong E) (member : S t) (outside : ¬ S h) :
    ∃ a, ExitSource E S a := by
  classical
  obtain ⟨a, b, ha, hb, edge, _⟩ := first_entry (S := fun v => ¬ S v)
    (strong t h) (fun ht => ht member) outside
  exact ⟨a, Classical.byContradiction ha, b, hb, edge⟩

/-- The exit half of SESE for every ambient SCC after a root deletion.
The return augmentation is proved everywhere-valid from peel necessity;
two distinct exits then contradict the unique-return lemma. -/
theorem top_block_unique_exit {E : V → V → Prop} {h t : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) (different : t ≠ h) :
    ∃ a, ExitSource E (DeletedSCC E h t) a ∧
      ∀ w, ExitSource E (DeletedSCC E h t) w → w = a := by
  classical
  let S := DeletedSCC E h t
  have member : S t := ⟨different, sameSCC_refl _ t⟩
  have outside : ¬ S h := fun ht => ht.1 rfl
  obtain ⟨a, exitA⟩ := strong_region_has_exit strong member outside
  obtain ⟨b, allReturn⟩ := top_block_everywhere_return vertices complete strong everywhere different
  have blockStrong : ∀ q w, S q → S w → Reach (inside E S) q w :=
    fun _ _ hq hw => deleted_scc_strong hq hw
  have augStrong : Strong (returnRelation E S b) := by
    intro q w
    cases q with
    | none => exact return_flow_from_return blockStrong w
    | some q => exact return_flow (b := b) (x := q) strong blockStrong outside w
  have deletedStrong : ∀ q w : Option {v // S v}, q ≠ none → w ≠ none →
      Reach (inside (returnRelation E S b) (fun v => v ≠ none)) q w := by
    intro q w hq hw
    cases q with
    | none => exact False.elim (hq rfl)
    | some q =>
      cases w with
      | none => exact False.elim (hw rfl)
      | some w =>
        exact reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.2.2⟩)
          (return_pure_reach (b := b) (a := q) (w := w)
            (blockStrong q.val w.val q.property w.property))
  refine ⟨a, exitA, ?_⟩
  intro w exitW
  apply Classical.byContradiction
  intro differentSources
  let aa : {v // S v} := ⟨a, exitA.1⟩
  let ww : {v // S v} := ⟨w, exitW.1⟩
  have distinct : some ww ≠ some aa := by
    intro eq
    exact differentSources (congrArg Subtype.val (Option.some.inj eq))
  have first : returnRelation E S b (some ww) none := exitW.2
  have second : returnRelation E S b (some aa) none := exitA.2
  rcases unique_return_irreducible (returnVertices S vertices)
    (return_vertices_complete S vertices complete) augStrong deletedStrong
    (by simp) (by simp) distinct first second with impossible | impossible
  · exact impossible (allReturn (some ww))
  · exact impossible (allReturn (some aa))

/-- All proper recursive hierarchy blocks are covered, not just the
top-level SCCs.  Their ambient SCC identity was proved independently. -/
theorem descendant_unique_exit {E : V → V → Prop} {S : V → Prop} {root e outside : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ r, T1T2Collapse E r)
    (initial : EntryHierarchy E (fun _ => True) root)
    (descent : HierarchyDescent E (fun _ => True) root S e) (proper : ¬ S outside) :
    ∃ a, ExitSource E S a ∧ ∀ w, ExitSource E S w → w = a := by
  cases descent with
  | self => exact False.elim (proper trivial)
  | @child P p t e parent member different _ _ =>
    have same := child_region_global_scc
      (entry_from_child (descent_hierarchy initial parent)) member
    simpa only [same] using top_block_unique_exit vertices complete strong everywhere different

theorem deleted_root_component_singleton {E : V → V → Prop} {h a : V}
    (member : SameSCC (deleteVertex E h) h a) : a = h := by
  have helper : ∀ w, Reach (deleteVertex E h) h w → w = h := by
    intro w path
    induction path with
    | refl => rfl
    | @tail p q _ edge ih => exact False.elim (edge.1 ih)
  exact helper a member.1

theorem deleted_class_iff_component {E : V → V → Prop} {h t a : V} (different : t ≠ h) :
    DeletedSCC E h t a ↔ componentOf (deleteVertex E h) t = componentOf (deleteVertex E h) a := by
  constructor
  · intro member
    exact component_eq_iff.mpr member.2
  · intro same
    have connectivity := component_eq_iff.mp same
    exact ⟨deleted_reach_endpoint_ne connectivity.1 different, connectivity⟩

/-- Each edge of the root-deletion skeleton, including those incident to
the retained root, has exactly one actual ordered endpoint pair. -/
theorem root_condensation_edge_unique {E : V → V → Prop} {h a b c d : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (sameSource : componentOf (deleteVertex E h) a = componentOf (deleteVertex E h) c)
    (sameTarget : componentOf (deleteVertex E h) b = componentOf (deleteVertex E h) d)
    (crossing : componentOf (deleteVertex E h) a ≠ componentOf (deleteVertex E h) b)
    (first : E a b) (second : E c d) : a = c ∧ b = d := by
  have sources : a = c := by
    by_cases rootSource : a = h
    · subst a
      exact (deleted_root_component_singleton (component_eq_iff.mp sameSource)).symm
    · have aIn := (deleted_class_iff_component (E := E) (a := a) rootSource).mpr rfl
      have cIn := (deleted_class_iff_component rootSource).mpr sameSource
      have bOut : ¬ DeletedSCC E h a b := by
        intro member
        exact crossing ((deleted_class_iff_component rootSource).mp member)
      have dOut : ¬ DeletedSCC E h a d := by
        intro member
        exact crossing (((deleted_class_iff_component rootSource).mp member).trans sameTarget.symm)
      obtain ⟨u, _, unique⟩ := top_block_unique_exit vertices complete strong everywhere rootSource
      exact (unique a ⟨aIn, b, bOut, first⟩).trans (unique c ⟨cIn, d, dOut, second⟩).symm
  have targets : b = d := by
    by_cases rootTarget : b = h
    · subst b
      exact (deleted_root_component_singleton (component_eq_iff.mp sameTarget)).symm
    · have bIn := (deleted_class_iff_component (E := E) (a := b) rootTarget).mpr rfl
      have dIn := (deleted_class_iff_component rootTarget).mpr sameTarget
      have aOut : ¬ DeletedSCC E h b a := by
        intro member
        exact crossing (((deleted_class_iff_component rootTarget).mp member).symm)
      have cOut : ¬ DeletedSCC E h b c := by
        intro member
        exact crossing (sameSource.trans (((deleted_class_iff_component rootTarget).mp member).symm))
      obtain ⟨k, _, _, entry, _⟩ := reducible_scc_header vertices complete (strong h)
        (everywhere h) rootTarget
      exact (entry a b aOut bIn first).trans (entry c d cOut dIn second).symm
  exact ⟨sources, targets⟩

/-- A condensation edge has an actual realization, and every realization
is that same edge; this is existence and uniqueness, not only an upper bound. -/
theorem root_condensation_edge_realization {E : V → V → Prop} {h : V}
    {C D : Component (deleteVertex E h)}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root)
    (edge : quotientRelation E (componentOf (deleteVertex E h)) C D) :
    ∃ a b, componentOf (deleteVertex E h) a = C ∧
      componentOf (deleteVertex E h) b = D ∧ E a b ∧
      ∀ c d, componentOf (deleteVertex E h) c = C →
        componentOf (deleteVertex E h) d = D → E c d → c = a ∧ d = b := by
  obtain ⟨crossing, a, b, ha, hb, ab⟩ := edge
  refine ⟨a, b, ha, hb, ab, ?_⟩
  intro c d hc hd cd
  exact root_condensation_edge_unique vertices complete strong everywhere
    (hc.trans ha.symm) (hd.trans hb.symm)
    (fun same => crossing (hc.symm.trans (same.trans hd))) cd ab

end ReducibleFlow.Formal

