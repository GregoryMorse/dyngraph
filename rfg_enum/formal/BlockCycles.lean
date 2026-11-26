module
public import SupportBlocks

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem directed_reach_support {E : V → V → Prop} {a b : V}
    (path : Reach E a b) : Reach (UndirectedSupport E) a b :=
  reach_mono (fun _ _ edge => ⟨edge.1, Or.inl edge.2⟩) (reach_withoutLoops.mpr path)

theorem support_deleted_edge {E : V → V → Prop} {z a b : V}
    (edge : UndirectedSupport (deleteVertex E z) a b) :
    deleteVertex (UndirectedSupport E) z a b := by
  rcases edge.2 with forward | backward
  · exact ⟨forward.1, forward.2.1, edge.1, Or.inl forward.2.2⟩
  · exact ⟨backward.2.1, backward.1, edge.1, Or.inr backward.2.2⟩

theorem path_support_vertices_connected {E : V → V → Prop} {a b x y : V}
    {xs : List V} (path : Path E a xs b)
    (first : x ∈ xs ++ [b]) (second : y ∈ xs ++ [b]) :
    Reach (UndirectedSupport E) x y := by
  have walk := path_to_walk (directed_path_support path)
  obtain ⟨_, _, preX, _, _⟩ := walk_split walk first
  obtain ⟨_, _, preY, _, _⟩ := walk_split walk second
  exact reach_trans (support_reach_symmetric (walk_to_reach preX)) (walk_to_reach preY)

theorem path_other_vertices_after_start {E : V → V → Prop} {z u x y : V}
    {xs : List V} (path : Path E z xs u)
    (first : x ∈ xs ++ [u]) (second : y ∈ xs ++ [u])
    (notX : z ≠ x) (notY : z ≠ y) :
    Reach (deleteVertex (UndirectedSupport E) z) x y := by
  cases path with
  | nil =>
      have same : x = z := by simpa using first
      exact False.elim (notX same.symm)
  | @cons _ d u tail edge post fresh =>
      have firstTail : x ∈ tail ++ [u] :=
        (show x = z ∨ x ∈ tail ++ [u] by simpa using first).resolve_left (Ne.symm notX)
      have secondTail : y ∈ tail ++ [u] :=
        (show y = z ∨ y ∈ tail ++ [u] by simpa using second).resolve_left (Ne.symm notY)
      have deletedPath := walk_nodup_is_path
        (walk_avoiding_vertex (path_to_walk post) fresh) (path_vertices_nodup post)
      exact reach_mono (fun _ _ hit => support_deleted_edge hit)
        (path_support_vertices_connected deletedPath firstTail secondTail)

/-- Removing any one vertex from a directed simple cycle leaves its
other vertices connected in the undirected support. This includes
directed two-cycles and requires no orientation or degree certificate. -/
theorem cycle_vertices_support_inseparable {E : V → V → Prop} {a x y : V}
    {xs : List V} (cycle : SimpleCycle E a xs) (first : x ∈ xs) (second : y ∈ xs) :
    SupportInseparable E x y := by
  intro z notX notY
  by_cases visited : z ∈ xs
  · rcases walk_all_or_missing (F := fun (_ : V) b => b ≠ z) cycle.walk with all | missing
    · obtain ⟨_, _, impossible⟩ := closed_walk_incoming_edge all cycle.nonempty visited
      exact False.elim (impossible rfl)
    · obtain ⟨ps, qs, u, v, split, preWalk, _, omitted, postWalk⟩ := missing
      have same : v = z := Classical.byContradiction omitted
      subst v
      have permutation : xs.Perm ((qs ++ ps) ++ [u]) := by
        simpa [split, List.append_assoc] using
          (List.perm_append_comm (l₁ := ps ++ [u]) (l₂ := qs))
      have rotated : Path E z (qs ++ ps) u :=
        walk_nodup_is_path (walk_append postWalk preWalk) (permutation.nodup cycle.nodup)
      exact path_other_vertices_after_start rotated
        (permutation.mem_iff.mp first) (permutation.mem_iff.mp second) notX notY
  · have deleted := cycle_delete_vertex cycle visited
    have path := reach_mono (fun _ _ edge => edge.2.2)
      (cycle_vertices_strong deleted x y first second)
    exact reach_mono (fun _ _ edge => support_deleted_edge edge) (directed_reach_support path)

theorem support_block_containing_cycle {E : V → V → Prop} {a : V} {xs : List V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (cycle : SimpleCycle E a xs) :
    ∃ B, SupportBlock E B ∧ ∀ v, v ∈ xs → B v :=
  support_block_containing_clique vertices complete
    ⟨a, walk_start_mem_of_nonempty cycle.walk cycle.nonempty⟩
    (fun _ _ first second => cycle_vertices_support_inseparable cycle first second)

end ReducibleFlow.Formal

