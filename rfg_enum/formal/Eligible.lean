module
public import ContractionHU

@[expose] public section

/-! Existence of a legal T2 step in every nontrivial finite reducible
flow graph.  The proof descends in the checked SCC hierarchy. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem hierarchy_eligible {E : V → V → Prop} {S : V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (nontrivial : ∃ v, S v ∧ v ≠ root) :
    ∃ u v, S u ∧ S v ∧ v ≠ root ∧ UniquePredecessor E u v := by
  classical
  induction hierarchy with
  | @node S root rootIn entry header headerIn children ih =>
      by_cases deeper : ∃ t, S t ∧ t ≠ root ∧
          ∃ v, ChildRegion E S root t v ∧ v ≠ header t
      · obtain ⟨t, ht, tr, v, hv, ve⟩ := deeper
        have childFlow : FlowOn E (ChildRegion E S root t) (header t) :=
          fun w hw => child_region_strong (headerIn t ht tr) hw
        obtain ⟨u, w, hu, hw, _, pred⟩ := ih t ht tr childFlow ⟨v, hv, ve⟩
        exact ⟨u, w, hu.1, hw.1, hw.2.1, pred⟩
      · have singleton : ∀ t, S t → t ≠ root →
            ∀ v, ChildRegion E S root t v → v = header t := by
          intro t ht tr v hv
          by_cases eq : v = header t
          · exact eq
          · exact False.elim (deeper ⟨t, ht, tr, v, hv, eq⟩)
        let F := withoutLoops (deleteVertex (inside E S) root)
        have acyclic : Acyclic F := by
          intro p q edge path
          have sp : S p := edge.2.2.2.1
          have sq : S q := edge.2.2.2.2.1
          have pr : p ≠ root := edge.2.1
          have qr : q ≠ root := edge.2.2.1
          have pp : ChildRegion E S root p p := ⟨sp, pr, sameSCC_refl _ p⟩
          have pq : ChildRegion E S root p q :=
            ⟨sq, qr, reach_edge edge.2, reach_mono (fun _ _ e => e.2) path⟩
          exact edge.1 ((singleton p sp pr p pp).trans (singleton p sp pr q pq).symm)
        obtain ⟨k, hk, source⟩ := finite_acyclic_source vertices complete acyclic nontrivial
        obtain ⟨xs, path⟩ := reach_has_path (flow k hk.1)
        have nonempty : xs ≠ [] := by
          intro empty
          subst xs
          cases path
          exact hk.2 rfl
        obtain ⟨p, hp, edge⟩ := walk_last_edge (path_to_walk path) nonempty
        have pk : p ≠ k := by
          intro eq
          subst p
          exact path_end_not_mem path hp
        have pRoot : p = root := by
          by_cases eq : p = root
          · exact eq
          · exact False.elim (source p ⟨edge.1, eq⟩ ⟨pk, eq, hk.2, edge⟩)
        have rootEdge : E root k := by simpa [pRoot] using edge.2.2
        refine ⟨root, k, rootIn, hk.1, hk.2, rootEdge, Ne.symm hk.2, ?_⟩
        intro x xk
        by_cases loop : x = k
        · exact Or.inr loop
        by_cases xr : x = root
        · exact Or.inl xr
        by_cases sx : S x
        · exact False.elim (source x ⟨sx, xr⟩ ⟨loop, xr, hk.2, sx, hk.1, xk⟩)
        · exact False.elim (hk.2 (entry x k sx hk.1 xk))

theorem finite_hu_eligible {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E root) (hu : HUreducible E root) (nontrivial : ∃ v, v ≠ root) :
    ∃ u v, v ≠ root ∧ UniquePredecessor E u v := by
  have hierarchy := (flow_hu_iff_hierarchy vertices complete flow).mp hu
  have localFlow : FlowOn E (fun _ => True) root := by
    intro v _
    rw [inside_true_eq]
    exact flow v
  have two : ∃ v, True ∧ v ≠ root := by
    obtain ⟨v, hv⟩ := nontrivial
    exact ⟨v, True.intro, hv⟩
  obtain ⟨u, v, _, _, vr, pred⟩ := hierarchy_eligible vertices complete hierarchy localFlow two
  exact ⟨u, v, vr, pred⟩

end ReducibleFlow.Formal

