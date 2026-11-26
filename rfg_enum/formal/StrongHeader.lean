module
public import CycleHeader

@[expose] public section

/-! Finite strongly connected subgraphs have headers, and SCCs below the
root have unique entry targets.  The header proof uses a source of the
HU acyclic part, avoiding an unformalized ear-decomposition theorem. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem acyclic_walk_is_path {E : V → V → Prop} {a b : V} {xs : List V}
    (acyclic : Acyclic E) (walk : Walk E a xs b) : Path E a xs b := by
  classical
  induction walk with
  | nil => exact .nil
  | @cons a d b xs edge tail ih =>
      have absent : a ∉ xs ++ [b] := by
        intro mem
        obtain ⟨ps, _, prePath, _, _, _⟩ := path_split ih mem
        exact (acyclic a d edge) (walk_to_reach (path_to_walk prePath))
      exact .cons edge ih absent

/-- An acyclic relation has a source in every nonempty finite subset.
The finite list is only a coverage witness; it need not be duplicate-free. -/
theorem finite_acyclic_source {F : V → V → Prop} {S : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (acyclic : Acyclic F) (nonempty : ∃ v, S v) :
    ∃ v, S v ∧ ∀ u, S u → ¬ F u v := by
  classical
  by_cases source : ∃ v, S v ∧ ∀ u, S u → ¬ F u v
  · exact source
  · have predecessor : ∀ v, S v → ∃ u, S u ∧ F u v := by
      intro v hv
      by_cases existsPred : ∃ u, S u ∧ F u v
      · exact existsPred
      · exact False.elim (source ⟨v, hv, fun u hu edge =>
          existsPred ⟨u, hu, edge⟩⟩)
    obtain ⟨v, hv⟩ := nonempty
    have longWalk : ∀ m, ∃ a xs, S a ∧ Walk F a xs v ∧ xs.length = m := by
      intro m
      induction m with
      | zero => exact ⟨v, [], hv, .nil, rfl⟩
      | succ m ih =>
          obtain ⟨a, xs, ha, walk, len⟩ := ih
          obtain ⟨u, hu, edge⟩ := predecessor a ha
          exact ⟨u, u :: xs, hu, .cons edge walk, by simp [len]⟩
    obtain ⟨a, xs, _, walk, len⟩ := longWalk vertices.length
    have nd := path_vertices_nodup (acyclic_walk_is_path acyclic walk)
    have bound : (xs ++ [v]).length ≤ vertices.length :=
      nd.length_le_of_subset (fun w _ => complete w)
    simp only [List.length_append, List.length_singleton, len] at bound
    omega

/-- Lemma `subhead`: a finite induced strong set in a HU-reducible graph
has a vertex dominating the whole set. -/
theorem hu_strong_set_header {E : V → V → Prop} {root : V} {S : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (hu : HUreducible E root) (nonempty : ∃ v, S v)
    (strong : ∀ a b, S a → S b → Reach (inside E S) a b) :
    ∃ k, S k ∧ ∀ w, S w → Dominates E root k w := by
  obtain ⟨F, _, acyclic, back⟩ := hu
  obtain ⟨k, hk, source⟩ := finite_acyclic_source vertices complete acyclic nonempty
  refine ⟨k, hk, ?_⟩
  intro w hw
  by_cases eq : w = k
  · subst w
    exact dominates_self E root k
  · obtain ⟨xs, path⟩ := reach_has_path (strong w k hw hk)
    obtain ⟨p, edge, hp, reach⟩ := path_last_avoiding path eq
    have dom := back p k edge.2.2 (source p edge.1)
    exact dominates_of_avoiding_suffix dom hp
      (reach_mono (fun _ _ e => ⟨e.1, e.2.1, e.2.2.2.2⟩) reach)

theorem finite_hu_strong_set_header {n : Nat} (G : Adjacency n)
    (root : Fin n) (S : Fin n → Prop)
    (hu : HUreducible (Arc G) root) (nonempty : ∃ v, S v)
    (strong : ∀ a b, S a → S b → Reach (inside (Arc G) S) a b) :
    ∃ k, S k ∧ ∀ w, S w → Dominates (Arc G) root k w := by
  exact hu_strong_set_header (List.finRange n) (fun _ => by simp)
    hu nonempty strong

/-- The maximality/path argument of `uentry`, with the SCC specified by
mutual reachability in the root-deleted graph. -/
theorem scc_dominating_header_entry {E : V → V → Prop} {root k u v : V}
    (hk : k ≠ root) (hv : v ≠ root)
    (insideSCC : SameSCC (deleteVertex E root) k v)
    (outside : ¬ SameSCC (deleteVertex E root) k u)
    (reachable : Reach E root u) (edge : E u v)
    (header : Dominates E root k v) : v = k := by
  classical
  by_cases eq : v = k
  · exact eq
  · obtain ⟨xs, path⟩ := reach_has_path reachable
    have absent : k ∉ xs ++ [u] := by
      intro mem
      obtain ⟨ps, qs, prePath, suffix, split, _⟩ := path_split path mem
      have noRoot := path_split_disjoint path split (Ne.symm hk)
        (path_start_mem prePath)
      have hu : u ≠ root := by
        intro eq
        subst u
        exact noRoot (by simp)
      have deletedReach := walk_to_reach
        (walk_avoiding_vertex (path_to_walk suffix) noRoot)
      exact (scc_entry_source_unreachable outside insideSCC hu hv edge) deletedReach
    have hu : u ≠ k := by
      intro eq
      subst u
      exact absent (by simp)
    have preReach := walk_to_reach (walk_avoiding_vertex (path_to_walk path) absent)
    have contradiction : Reach (deleteVertex E k) root v :=
      Reach.tail preReach ⟨hu, eq, edge⟩
    rcases header with same | same | noPath
    · exact False.elim (hk same)
    · exact False.elim (eq same.symm)
    · exact False.elim (noPath contradiction)

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v

/-- An actual SCC below a deleted root, not the artificial reflexive
reachability class of the deleted vertex. -/
def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop :=
  v ≠ root ∧ SameSCC (deleteVertex E root) t v

theorem deleted_reach_endpoint_ne {E : V → V → Prop} {root a b : V}
    (h : Reach (deleteVertex E root) a b) (ha : a ≠ root) : b ≠ root := by
  induction h with
  | refl => exact ha
  | tail _ edge _ => exact edge.2.1

/-- An SCC-induced path uses no vertex outside the same SCC. -/
theorem reach_inside_scc {E : V → V → Prop} {t a b : V}
    (path : Reach E a b) (ta : Reach E t a) (bt : Reach E b t) :
    Reach (inside E (SameSCC E t)) a b := by
  induction path with
  | refl => exact .refl
  | @tail p q hp edge ih =>
      have pt : Reach E p t := reach_trans (reach_edge edge) bt
      have tp : Reach E t p := reach_trans ta hp
      have tq : Reach E t q := Reach.tail tp edge
      exact Reach.tail (ih pt) ⟨⟨tp, pt⟩, ⟨tq, bt⟩, edge⟩

theorem deleted_scc_strong {E : V → V → Prop} {root t a b : V}
    (ha : DeletedSCC E root t a) (hb : DeletedSCC E root t b) :
    Reach (inside E (DeletedSCC E root t)) a b := by
  have path := reach_trans ha.2.2 hb.2.1
  have confined := reach_inside_scc path ha.2.1 hb.2.2
  exact reach_mono (fun _ _ edge =>
    ⟨⟨edge.2.2.1, edge.1⟩, ⟨edge.2.2.2.1, edge.2.1⟩, edge.2.2.2.2⟩) confined

/-- Complete finite unique-entry statement for the SCCs of `G-root`.
The header is produced from reducibility; it is not a premise. -/
theorem hu_deleted_scc_unique_entry {E : V → V → Prop} {root t : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E root) (hu : HUreducible E root) (ht : t ≠ root) :
    ∃ k, DeletedSCC E root t k ∧
      (∀ w, DeletedSCC E root t w → Dominates E root k w) ∧
      (∀ u v, ¬ DeletedSCC E root t u → DeletedSCC E root t v →
        E u v → v = k) := by
  obtain ⟨k, hk, dom⟩ := hu_strong_set_header vertices complete hu
    ⟨t, ht, sameSCC_refl _ t⟩ (fun _ _ ha hb => deleted_scc_strong ha hb)
  refine ⟨k, hk, dom, ?_⟩
  intro u v outside hv edge
  have outsideClass : ¬ SameSCC (deleteVertex E root) t u := by
    intro h
    exact outside ⟨deleted_reach_endpoint_ne h.1 ht, h⟩
  have ku := fun h : SameSCC (deleteVertex E root) k u =>
    outsideClass (sameSCC_trans hk.2 h)
  have kv := sameSCC_trans (sameSCC_symm hk.2) hv.2
  exact scc_dominating_header_entry hk.1 hv.1 kv ku (flow u) edge (dom v hv)

/-- The edge-reachable version also applies to induced regions: isolated
vertices outside a region need not be reachable from its header. -/
theorem hu_deleted_scc_unique_entry_edges {E : V → V → Prop} {root t : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (edgeReach : ∀ u v, E u v → Reach E root u)
    (hu : HUreducible E root) (ht : t ≠ root) :
    ∃ k, DeletedSCC E root t k ∧
      (∀ w, DeletedSCC E root t w → Dominates E root k w) ∧
      (∀ u v, ¬ DeletedSCC E root t u → DeletedSCC E root t v →
        E u v → v = k) := by
  obtain ⟨k, hk, dom⟩ := hu_strong_set_header vertices complete hu
    ⟨t, ht, sameSCC_refl _ t⟩ (fun _ _ ha hb => deleted_scc_strong ha hb)
  refine ⟨k, hk, dom, ?_⟩
  intro u v outside hv edge
  have outsideClass : ¬ SameSCC (deleteVertex E root) t u := by
    intro h
    exact outside ⟨deleted_reach_endpoint_ne h.1 ht, h⟩
  have ku := fun h : SameSCC (deleteVertex E root) k u =>
    outsideClass (sameSCC_trans hk.2 h)
  have kv := sameSCC_trans (sameSCC_symm hk.2) hv.2
  exact scc_dominating_header_entry hk.1 hv.1 kv ku (edgeReach u v edge)
    edge (dom v hv)

/-- A path to a unique entry reaches its region for the first time at
that entry.  Thus the first-entry witness in `uentry` is explicit. -/
theorem path_to_common_entry {E : V → V → Prop} {root k : V} {S : V → Prop}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = k)
    (outsideRoot : ¬ S root) (flow : Reach E root k) :
    ∃ xs, Path E root xs k ∧ ∀ w, w ∈ xs → ¬ S w := by
  obtain ⟨xs, path⟩ := reach_has_path flow
  refine ⟨xs, path, ?_⟩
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

def SingleEntryAfterDeletion (E : V → V → Prop) : Prop :=
  ∀ root t, t ≠ root →
    ∀ u v p q, ¬ DeletedSCC E root t u → DeletedSCC E root t v →
      ¬ DeletedSCC E root t p → DeletedSCC E root t q →
      E u v → E p q → v = q

/-- Necessity direction of SEM, including all entry edges from the
deleted vertex.  Sufficiency remains a separate hierarchy obligation. -/
theorem all_root_hu_implies_sem {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (valid : ∀ root, HUreducible E root) :
    SingleEntryAfterDeletion E := by
  intro root t ht u v p q hu hv hp hq uv pq
  obtain ⟨_, _, _, entry⟩ := hu_deleted_scc_unique_entry vertices complete
    (strong root) (valid root) ht
  exact (entry u v hu hv uv).trans (entry p q hp hq pq).symm

end ReducibleFlow.Formal

