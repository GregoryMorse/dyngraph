module
public import Reduction

@[expose] public section

/-! Manuscript-facing statements using literal T1/T2 reducibility, not
only the HU helper predicate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem cycle_header_characterization {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) :
    T1T2Collapse E root ↔ HasCycleHeaders E root :=
  (finite_collapse_iff_hu vertices complete flow).trans hu_iff_cycle_headers

theorem reducible_strong_set_header {E : V → V → Prop} {root : V} {S : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (reducible : T1T2Collapse E root) (nonempty : ∃ v, S v)
    (strong : ∀ a b, S a → S b → Reach (inside E S) a b) :
    ∃ k, S k ∧ (S root → k = root) ∧ ∀ w, S w → Dominates E root k w := by
  classical
  by_cases rootIn : S root
  · exact ⟨root, rootIn, fun _ => rfl, fun w _ => dominates_root E root w⟩
  · obtain ⟨k, hk, dom⟩ := hu_strong_set_header vertices complete
      (collapse_hu reducible) nonempty strong
    exact ⟨k, hk, fun h => False.elim (rootIn h), dom⟩

theorem common_entry_prefix_clean {E : V → V → Prop} {S : V → Prop}
    {root k : V} {xs : List V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = k)
    (outsideRoot : ¬ S root) (path : Path E root xs k) :
    ∀ w, w ∈ xs → ¬ S w := by
  intro w hw hs
  have wk : w ≠ k := by
    intro eq
    subst w
    exact path_end_not_mem path hw
  obtain ⟨ps, qs, prePath, _, split, _⟩ :=
    path_split path (List.mem_append_left [k] hw)
  have dom := common_entry_dominates entry outsideRoot hs
  have before := dominates_iff_paths.mp dom ps prePath
  have absent := path_split_disjoint path split (Ne.symm wk) before
  exact absent (by simp)

/-- Every simple path meeting a common-entry region first meets it at
the header. The suffix is entirely inside the region. -/
theorem common_entry_path_split {E : V → V → Prop} {S : V → Prop}
    {root k target : V} {xs : List V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = k)
    (outsideRoot : ¬ S root) (targetIn : S target)
    (path : Path E root xs target) :
    ∃ ps qs, Path E root ps k ∧ Path (inside E S) k qs target ∧
      xs = ps ++ qs ∧ ∀ w, w ∈ ps → ¬ S w := by
  have dom := common_entry_dominates entry outsideRoot targetIn
  obtain ⟨ps, qs, prePath, suffix, split, _⟩ :=
    path_split path (dominates_iff_paths.mp dom xs path)
  exact ⟨ps, qs, prePath, path_inside_common_entry entry suffix targetIn, split,
    common_entry_prefix_clean entry outsideRoot prePath⟩

theorem reducible_scc_header {E : V → V → Prop} {root t : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E root) (reducible : T1T2Collapse E root) (ht : t ≠ root) :
    ∃ k, DeletedSCC E root t k ∧
      (∀ w, DeletedSCC E root t w → Dominates E root k w) ∧
      (∀ u v, ¬ DeletedSCC E root t u → DeletedSCC E root t v → E u v → v = k) ∧
      (∃ xs, Path E root xs k ∧ ∀ w, w ∈ xs → ¬ DeletedSCC E root t w) := by
  obtain ⟨k, hk, dom, entry⟩ := hu_deleted_scc_unique_entry vertices complete
    flow (collapse_hu reducible) ht
  exact ⟨k, hk, dom, entry,
    path_to_common_entry entry (fun h => h.1 rfl) (flow k)⟩

theorem hierarchy_characterization {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) :
    T1T2Collapse E root ↔ EntryHierarchy E (fun _ => True) root :=
  (finite_collapse_iff_hu vertices complete flow).trans
    (flow_hu_iff_hierarchy vertices complete flow)

theorem sem_characterization {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) :
    (∀ root, T1T2Collapse E root) ↔ SingleEntryAfterDeletion E := by
  constructor
  · intro reducible
    exact (all_root_hu_iff_sem vertices complete strong).mp
      (fun root => collapse_hu (reducible root))
  · intro sem root
    exact (finite_collapse_iff_hu vertices complete (strong root)).mpr
      ((all_root_hu_iff_sem vertices complete strong).mpr sem root)

theorem reducible_under_deletion {E F : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (subset : ∀ u v, F u v → E u v) (flow : Flow F root)
    (reducible : T1T2Collapse E root) : T1T2Collapse F root :=
  (finite_collapse_iff_hu vertices complete flow).mpr
    (hu_under_deletion subset (collapse_hu reducible))

theorem reducible_backedge_insertion {E : V → V → Prop} {root a b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E root) (reducible : T1T2Collapse E root)
    (dom : Dominates E root b a) : T1T2Collapse (insertEdge E a b) root := by
  have newFlow : Flow (insertEdge E a b) root := fun target =>
    reach_mono (fun _ _ edge => Or.inl edge) (flow target)
  exact (finite_collapse_iff_hu vertices complete newFlow).mpr
    (hu_inserted_backedge (collapse_hu reducible) dom)

end ReducibleFlow.Formal

