module
public import FlatStrongCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem cycle_delete_vertex {E : V → V → Prop} {a x : V} {xs : List V}
    (cycle : SimpleCycle E a xs) (avoids : x ∉ xs) :
    SimpleCycle (deleteVertex E x) a xs := by
  have start := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  have absent : x ∉ xs ++ [a] := by
    intro member
    rcases (show x ∈ xs ∨ x = a by simpa using member) with member | same
    · exact avoids member
    · exact avoids (same ▸ start)
  exact ⟨walk_avoiding_vertex cycle.walk absent, cycle.nonempty, cycle.nodup⟩

theorem flat_cycle_contains_root {E : V → V → Prop} {h a : V} {xs : List V}
    (flat : Acyclic (deleteVertex E h)) (cycle : SimpleCycle E a xs) : h ∈ xs := by
  apply Classical.byContradiction
  intro avoids
  have deleted := cycle_delete_vertex cycle avoids
  exact acyclic_no_closed_walk flat deleted.walk deleted.nonempty

theorem flat_root_hu {E : V → V → Prop} {h : V}
    (flat : Acyclic (deleteVertex E h)) : HUreducible E h := by
  apply cycle_headers_hu
  intro a xs cycle
  exact ⟨h, flat_cycle_contains_root flat cycle, fun w _ => dominates_root E h w⟩

theorem flat_root_reducible {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E h) (flat : Acyclic (deleteVertex E h)) : T1T2Collapse E h :=
  (finite_collapse_iff_hu vertices complete flow).mpr (flat_root_hu flat)

theorem common_entry_cycle_confined {E : V → V → Prop} {S : V → Prop}
    {k anchor a : V} {xs : List V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = k)
    (member : S anchor) (cycle : SimpleCycle E a xs)
    (meets : anchor ∈ xs) (avoids : k ∉ xs) : SimpleCycle (inside E S) a xs := by
  have deleted := cycle_delete_vertex cycle avoids
  have cover : ∀ v, v ∈ xs → S v := by
    intro v inCycle
    have reachable := reach_mono (fun _ _ edge => edge.2.2)
      (cycle_vertices_strong deleted v anchor inCycle meets)
    obtain ⟨ys, walk⟩ := reach_has_walk reachable
    exact (deleted_walk_confined entry walk member).1
  have allVertices : ∀ v, v ∈ xs ++ [a] → S v := by
    intro v hit
    rcases (show v ∈ xs ∨ v = a by simpa using hit) with hit | same
    · exact cover v hit
    · subst v
      exact cover a (walk_start_mem_of_nonempty cycle.walk cycle.nonempty)
  exact ⟨walk_inside_of_vertices cycle.walk allVertices, cycle.nonempty, cycle.nodup⟩

theorem flat_cycle_in_root_scc {E : V → V → Prop} {h x a : V} {xs : List V}
    (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (cycle : SimpleCycle E a xs) (avoids : x ∉ xs) :
    SimpleCycle (inside E (DeletedSCC E x h)) a xs := by
  have oldRoot := flat_cycle_contains_root flat cycle
  have deleted := cycle_delete_vertex cycle avoids
  have cover : ∀ v, v ∈ xs → DeletedSCC E x h v := by
    intro v hit
    have forward := reach_mono (fun _ _ edge => edge.2.2)
      (cycle_vertices_strong deleted h v oldRoot hit)
    have backward := reach_mono (fun _ _ edge => edge.2.2)
      (cycle_vertices_strong deleted v h hit oldRoot)
    exact ⟨deleted_reach_endpoint_ne forward (Ne.symm different), forward, backward⟩
  have allVertices : ∀ v, v ∈ xs ++ [a] → DeletedSCC E x h v := by
    intro v hit
    rcases (show v ∈ xs ∨ v = a by simpa using hit) with hit | same
    · exact cover v hit
    · subst v
      exact cover a (walk_start_mem_of_nonempty cycle.walk cycle.nonempty)
  exact ⟨walk_inside_of_vertices cycle.walk allVertices, cycle.nonempty, cycle.nodup⟩

theorem common_entry_flat_header_hu {E : V → V → Prop} {S : V → Prop} {h e : V}
    (flat : Acyclic (deleteVertex E h)) (oldRoot : S h)
    (entry : ∀ u v, ¬ S u → S v → E u v → v = e)
    (localValid : HUreducible (inside E S) e) : HUreducible E e := by
  classical
  apply cycle_headers_hu
  intro a xs cycle
  by_cases contains : e ∈ xs
  · exact ⟨e, contains, fun w _ => dominates_root E e w⟩
  · have confined := common_entry_cycle_confined entry oldRoot cycle
      (flat_cycle_contains_root flat cycle) contains
    obtain ⟨d, member, dominates⟩ := hu_has_cycle_headers localValid a xs confined
    exact ⟨d, member, fun w hit => local_dominates_at_entry entry
      (walk_sources_inside confined.walk w hit) (dominates w hit)⟩

theorem flat_root_scc_entry_hu {E : V → V → Prop} {h x e : V}
    (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (entry : ∀ u v, ¬ DeletedSCC E x h u → DeletedSCC E x h v → E u v → v = e)
    (localValid : HUreducible (inside E (DeletedSCC E x h)) e) : HUreducible E x := by
  classical
  apply cycle_headers_hu
  intro a xs cycle
  by_cases contains : x ∈ xs
  · exact ⟨x, contains, fun w _ => dominates_root E x w⟩
  · have confined := flat_cycle_in_root_scc flat different cycle contains
    obtain ⟨d, member, dominates⟩ := hu_has_cycle_headers localValid a xs confined
    exact ⟨d, member, fun w hit => local_dominates_ambient entry
      (fun atX => atX.1 rfl) (walk_sources_inside confined.walk w hit) (dominates w hit)⟩

end ReducibleFlow.Formal

