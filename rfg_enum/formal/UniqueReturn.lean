module
public import ReturnComposition

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- For two distinct targets there is a path to one that avoids the
other.  Split a simple path at its first encountered target. -/
theorem two_targets_avoiding {E : V → V → Prop} {a u v : V}
    (different : u ≠ v) (reachable : Reach E a u) :
    (a ≠ v ∧ Reach (deleteVertex E v) a u) ∨
      (a ≠ u ∧ Reach (deleteVertex E u) a v) := by
  classical
  obtain ⟨xs, path⟩ := reach_has_path reachable
  by_cases contains : v ∈ xs ++ [u]
  · obtain ⟨ps, qs, first, _, split, _⟩ := path_split path contains
    have absent : u ∉ ps ++ [v] := by
      intro member
      rcases (show u ∈ ps ∨ u = v by simpa using member) with member | eq
      · exact path_end_not_mem path (by rw [split]; exact List.mem_append_left qs member)
      · exact different eq
    have sourceNe : a ≠ u := by
      intro eq
      subst a
      exact absent (path_start_mem first)
    exact Or.inr ⟨sourceNe, walk_to_reach (walk_avoiding_vertex (path_to_walk first) absent)⟩
  · have sourceNe : a ≠ v := by
      intro eq
      subst a
      exact contains (path_start_mem path)
    exact Or.inl ⟨sourceNe, walk_to_reach (walk_avoiding_vertex (path_to_walk path) contains)⟩

theorem switched_root_irreducible {E : V → V → Prop} {x r u ell : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E)
    (deletedStrong : ∀ a b, a ≠ x → b ≠ x → Reach (inside E (fun v => v ≠ x)) a b)
    (rx : r ≠ x) (_ux : u ≠ x) (ur : u ≠ r) (ellx : ell ≠ x) (ellr : ell ≠ r)
    (outgoing : E x ell) (rootEdge : E r x) (returnEdge : E u x)
    (path : Reach (deleteVertex (inside E (fun v => v ≠ x)) r) ell u) :
    ¬ T1T2Collapse E r := by
  intro reducible
  have forward : Reach (deleteVertex E r) x ell :=
    reach_edge ⟨Ne.symm rx, ellr, outgoing⟩
  have middle : Reach (deleteVertex E r) ell u :=
    reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.2.2.2.2⟩) path
  have backward : Reach (deleteVertex E r) ell x :=
    reach_trans middle (reach_edge ⟨ur, Ne.symm rx, returnEdge⟩)
  have ellIn : DeletedSCC E r x ell := ⟨ellr, forward, backward⟩
  have xIn : DeletedSCC E r x x := ⟨Ne.symm rx, sameSCC_refl _ x⟩
  have rootOutside : ¬ DeletedSCC E r x r := fun member => member.1 rfl
  obtain ⟨k, _, _, entry, _⟩ := reducible_scc_header vertices complete (strong r)
    reducible (Ne.symm rx)
  have headerEq : x = k := entry r x rootOutside xIn rootEdge
  obtain ⟨a, b, outside, inside, edge, _⟩ := first_entry
    (deletedStrong r ell rx ellx) rootOutside ellIn
  have targetEq : b = k := entry a b outside inside edge.2.2
  exact edge.2.1 (targetEq.trans headerEq.symm)

/-- Unique-return lemma: two distinct non-loop in-neighbors of a vertex
whose deletion stays strong force one of those roots to be irreducible. -/
theorem unique_return_irreducible {E : V → V → Prop} {x u v : V}
    (vertices : List V) (complete : ∀ w, w ∈ vertices) (strong : Strong E)
    (deletedStrong : ∀ a b, a ≠ x → b ≠ x → Reach (inside E (fun w => w ≠ x)) a b)
    (ux : u ≠ x) (vx : v ≠ x) (different : u ≠ v) (first : E u x) (second : E v x) :
    ¬ T1T2Collapse E u ∨ ¬ T1T2Collapse E v := by
  obtain ⟨xs, path⟩ := reach_has_path (strong x u)
  cases path with
  | nil => exact False.elim (ux rfl)
  | @cons _ ell _ ys outgoing tail fresh =>
      have ellx : ell ≠ x := by
        intro eq
        subst ell
        exact fresh (path_start_mem tail)
      rcases two_targets_avoiding different (deletedStrong ell u ellx ux) with
        ⟨ellv, route⟩ | ⟨ellu, route⟩
      · exact Or.inr (switched_root_irreducible vertices complete strong deletedStrong
          vx ux different ellx ellv outgoing second first route)
      · exact Or.inl (switched_root_irreducible vertices complete strong deletedStrong
          ux vx (Ne.symm different) ellx ellu outgoing first second route)

end ReducibleFlow.Formal

