module
public import Hierarchy

@[expose] public section

/-! Rooted paths cannot use edges that return to dominators.  This gives
deletion monotonicity, entry-edge irrelevance, and back-edge insertion. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem dominates_under_deletion {E F : V → V → Prop} {root x target : V}
    (subset : ∀ u v, F u v → E u v) (dom : Dominates E root x target) :
    Dominates F root x target := by
  apply dominates_iff_paths.mpr
  intro xs path
  exact dominates_iff_paths.mp dom xs (path_mono subset path)

/-- Corollary `edgedel`, for the HU predicate.  The paper's flow condition
is needed to remain a flow graph, not for this partition implication. -/
theorem hu_under_deletion {E F : V → V → Prop} {root : V}
    (subset : ∀ u v, F u v → E u v) (hu : HUreducible E root) :
    HUreducible F root := by
  obtain ⟨A, retained, acyclic, back⟩ := hu
  let B : V → V → Prop := fun u v => A u v ∧ F u v
  refine ⟨B, fun _ _ edge => edge.2, ?_, ?_⟩
  · intro u v edge reach
    exact (acyclic u v edge.1) (reach_mono (fun _ _ e => e.1) reach)
  · intro u v edge missing
    have notA : ¬ A u v := fun a => missing ⟨a, edge⟩
    exact dominates_under_deletion subset (back u v (subset u v edge) notA)

/-- A simple rooted path never uses an edge whose head dominates its
tail.  A first such edge would revisit a vertex of its own prefix. -/
theorem rooted_path_retained {E F : V → V → Prop} {root target : V}
    {xs : List V} (subset : ∀ u v, F u v → E u v)
    (back : ∀ u v, E u v → ¬ F u v → Dominates E root v u)
    (path : Path E root xs target) : Path F root xs target := by
  rcases walk_first_missing (F := F) (path_to_walk path) with all | missing
  · exact walk_nodup_is_path all (path_vertices_nodup path)
  · obtain ⟨ps, qs, u, v, split, preWalk, edge, notF, postWalk⟩ := missing
    have nd : ((ps ++ [u]) ++ (qs ++ [target])).Nodup := by
      simpa [split, List.append_assoc] using path_vertices_nodup path
    have prePath : Path E root ps u :=
      walk_nodup_is_path (walk_mono subset preWalk) (List.nodup_append.mp nd).1
    have before := dominates_iff_paths.mp (back u v edge notF) ps prePath
    have after := walk_start_mem postWalk
    exact False.elim ((List.nodup_append.mp nd).2.2 v before v after rfl)

theorem hu_retained_flow {E F : V → V → Prop} {root : V}
    (subset : ∀ u v, F u v → E u v)
    (back : ∀ u v, E u v → ¬ F u v → Dominates E root v u)
    (flow : Flow E root) : Flow F root := by
  intro target
  obtain ⟨xs, path⟩ := reach_has_path (flow target)
  exact walk_to_reach (path_to_walk (rooted_path_retained subset back path))

def eraseIncoming (E : V → V → Prop) (root u v : V) : Prop :=
  v ≠ root ∧ E u v

theorem root_path_eraseIncoming {E : V → V → Prop} {root target : V}
    {xs : List V} (path : Path E root xs target) :
    Path (eraseIncoming E root) root xs target := by
  apply rooted_path_retained (fun _ _ e => e.2) (path := path)
  intro u v edge missing
  by_cases ne : v ≠ root
  · exact False.elim (missing ⟨ne, edge⟩)
  · have eq : v = root := Classical.byContradiction (fun h => ne h)
    subst v
    exact dominates_root E root u

theorem dominates_eraseIncoming_iff {E : V → V → Prop} {root x target : V} :
    Dominates (eraseIncoming E root) root x target ↔ Dominates E root x target := by
  constructor
  · intro dom
    apply dominates_iff_paths.mpr
    intro xs path
    exact dominates_iff_paths.mp dom xs (root_path_eraseIncoming path)
  · exact dominates_under_deletion (fun _ _ e => e.2)

theorem reach_root_eraseIncoming_iff {E : V → V → Prop} {root target : V} :
    Reach (eraseIncoming E root) root target ↔ Reach E root target := by
  constructor
  · exact reach_mono (fun _ _ e => e.2)
  · intro reachable
    obtain ⟨xs, path⟩ := reach_has_path reachable
    exact walk_to_reach (path_to_walk (root_path_eraseIncoming path))

/-- Structural part of Proposition `entry`: root in-edges are free. -/
theorem hu_eraseIncoming_iff {E : V → V → Prop} {root : V} :
    HUreducible (eraseIncoming E root) root ↔ HUreducible E root := by
  constructor
  · intro ⟨F, subset, acyclic, back⟩
    refine ⟨F, fun _ _ edge => (subset _ _ edge).2, acyclic, ?_⟩
    intro u v edge missing
    by_cases eq : v = root
    · subst v
      exact dominates_root E root u
    · exact dominates_eraseIncoming_iff.mp (back u v ⟨eq, edge⟩ missing)
  · exact hu_under_deletion (fun _ _ e => e.2)

def insertEdge (E : V → V → Prop) (a b u v : V) : Prop :=
  E u v ∨ (u = a ∧ v = b)

theorem inserted_backedge_paths {E : V → V → Prop} {root a b target : V}
    {xs : List V} (dom : Dominates E root b a)
    (path : Path (insertEdge E a b) root xs target) : Path E root xs target := by
  rcases walk_first_missing (F := E) (path_to_walk path) with all | missing
  · exact walk_nodup_is_path all (path_vertices_nodup path)
  · obtain ⟨ps, qs, u, v, split, preWalk, edge, notE, postWalk⟩ := missing
    have nd : ((ps ++ [u]) ++ (qs ++ [target])).Nodup := by
      simpa [split, List.append_assoc] using path_vertices_nodup path
    have prePath := walk_nodup_is_path preWalk (List.nodup_append.mp nd).1
    rcases edge with original | ⟨ua, vb⟩
    · exact False.elim (notE original)
    · subst u
      subst v
      have before := dominates_iff_paths.mp dom ps prePath
      have after := walk_start_mem postWalk
      exact False.elim ((List.nodup_append.mp nd).2.2 b before b after rfl)

theorem dominates_inserted_backedge_iff {E : V → V → Prop}
    {root a b x target : V} (back : Dominates E root b a) :
    Dominates (insertEdge E a b) root x target ↔ Dominates E root x target := by
  constructor
  · exact dominates_under_deletion (fun _ _ e => Or.inl e)
  · intro dom
    apply dominates_iff_paths.mpr
    intro xs path
    exact dominates_iff_paths.mp dom xs (inserted_backedge_paths back path)

/-- Corollary `edgeadd`: inserting a dominator back edge preserves HU
reducibility and all dominator relationships. -/
theorem hu_inserted_backedge {E : V → V → Prop} {root a b : V}
    (hu : HUreducible E root) (dom : Dominates E root b a) :
    HUreducible (insertEdge E a b) root := by
  obtain ⟨F, subset, acyclic, back⟩ := hu
  refine ⟨F, fun _ _ edge => Or.inl (subset _ _ edge), acyclic, ?_⟩
  intro u v edge missing
  apply (dominates_inserted_backedge_iff dom).mpr
  rcases edge with original | ⟨ua, vb⟩
  · exact back u v original missing
  · subst u
    subst v
    exact dom

end ReducibleFlow.Formal

