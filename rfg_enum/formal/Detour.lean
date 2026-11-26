module
public import StructuralTheorems
public import HierarchyPayloads

@[expose] public section

/-! Return detours for common-entry regions.  The escaping SCC theorem
uses a top-level SCC of the graph with the original root deleted. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The return segment starts outside the region and has no region vertex
before its final header.  Prepending an exit is a simple path unless the
exit starts at the header, in which case it is a simple closed detour. -/
theorem exit_return_segment {E : V → V → Prop} {S : V → Prop} {b v : V}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b)
    (outside : ¬ S v) (reachable : Reach E v b) :
    ∃ xs, Path E v xs b ∧ (∀ w, w ∈ xs → ¬ S w) :=
  path_to_common_entry entry outside reachable

theorem exit_detour_path {E : V → V → Prop} {S : V → Prop} {b u v : V}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b)
    (member : S u) (outside : ¬ S v) (edge : E u v)
    (reachable : Reach E v b) (different : u ≠ b) :
    ∃ xs, Path E u (u :: xs) b ∧ (∀ w, w ∈ xs → ¬ S w) := by
  obtain ⟨xs, tail, clean⟩ := exit_return_segment entry outside reachable
  refine ⟨xs, .cons edge tail ?_, clean⟩
  intro mem
  rcases (show u ∈ xs ∨ u = b by simpa using mem) with mem | eq
  · exact clean u mem member
  · exact different eq

theorem exit_detour_cycle {E : V → V → Prop} {S : V → Prop} {b v : V}
    (entry : ∀ a d, ¬ S a → S d → E a d → d = b)
    (headerIn : S b) (outside : ¬ S v) (edge : E b v)
    (reachable : Reach E v b) :
    ∃ xs, SimpleCycle E b (b :: xs) ∧ (∀ w, w ∈ xs → ¬ S w) := by
  obtain ⟨xs, tail, clean⟩ := exit_return_segment entry outside reachable
  have fresh : b ∉ xs := fun mem => clean b mem headerIn
  have nd : xs.Nodup := (List.nodup_append.mp (path_vertices_nodup tail)).1
  exact ⟨xs, ⟨.cons edge (path_to_walk tail), by simp,
    List.nodup_cons.mpr ⟨fresh, nd⟩⟩, clean⟩

/-- Manuscript escape lemma: the block is a *top-level* SCC after deleting
`h`.  The statement is not extended to arbitrary deeper blocks. -/
theorem top_block_escape {E : V → V → Prop} {h t b u v : V} {xs : List V}
    (entry : ∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b)
    (headerIn : DeletedSCC E h t b) (member : DeletedSCC E h t u)
    (outside : ¬ DeletedSCC E h t v) (edge : E u v)
    (path : Path E v xs b) :
    (∀ w, w ∈ xs → ¬ DeletedSCC E h t w) ∧ h ∈ xs ++ [b] := by
  refine ⟨common_entry_prefix_clean entry outside path, ?_⟩
  by_cases contains : h ∈ xs ++ [b]
  · exact contains
  · have vh : v ≠ h := by
      intro eq
      subst v
      exact contains (path_start_mem path)
    have back : Reach (deleteVertex E h) v b :=
      walk_to_reach (walk_avoiding_vertex (path_to_walk path) contains)
    have forward : Reach (deleteVertex E h) t v :=
      reach_trans member.2.1 (reach_edge ⟨member.1, vh, edge⟩)
    have returnToT : Reach (deleteVertex E h) v t :=
      reach_trans back headerIn.2.2
    exact False.elim (outside ⟨vh, forward, returnToT⟩)

end ReducibleFlow.Formal

