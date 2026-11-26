module
public import Paths

@[expose] public section

/-! The path semantics and elementary calculus of domination. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem dominates_root (E : V → V → Prop) (root target : V) :
    Dominates E root root target := Or.inl rfl

theorem dominates_self (E : V → V → Prop) (root target : V) :
    Dominates E root target target := Or.inr (Or.inl rfl)

/-- The deletion predicate agrees with the manuscript's definition:
every simple root-to-target path contains the dominator. -/
theorem dominates_iff_paths {E : V → V → Prop} {root x target : V} :
    Dominates E root x target ↔
      ∀ xs, Path E root xs target → x ∈ xs ++ [target] := by
  constructor
  · intro dom xs path
    rcases dom with eq | eq | avoids
    · subst x
      exact path_start_mem path
    · subst x
      simp
    · by_cases mem : x ∈ xs ++ [target]
      · exact mem
      · exact False.elim (avoids
          (walk_to_reach (walk_avoiding_vertex (path_to_walk path) mem)))
  · intro contains
    by_cases hr : x = root
    · exact Or.inl hr
    by_cases ht : x = target
    · exact Or.inr (Or.inl ht)
    right
    right
    intro reach
    obtain ⟨xs, path⟩ := reach_has_path reach
    have original := path_mono (fun _ _ edge => edge.2.2) path
    exact (path_deleted_avoids path (Ne.symm hr)) (contains xs original)

theorem dominates_trans {E : V → V → Prop} {root x y z : V}
    (hxy : Dominates E root x y) (hyz : Dominates E root y z) :
    Dominates E root x z := by
  apply dominates_iff_paths.mpr
  intro xs path
  have hy := dominates_iff_paths.mp hyz xs path
  obtain ⟨ps, _, prePath, _, _, subset⟩ := path_split path hy
  exact subset x (dominates_iff_paths.mp hxy ps prePath)

/-- If a suffix avoids `x`, domination of its endpoint forces domination
of its starting vertex. -/
theorem dominates_of_avoiding_suffix {E : V → V → Prop} {root x a b : V}
    (dom : Dominates E root x b) (hb : b ≠ x)
    (suffix : Reach (deleteVertex E x) a b) : Dominates E root x a := by
  rcases dom with eq | eq | noPath
  · exact Or.inl eq
  · exact False.elim (hb eq.symm)
  · right
    right
    intro preReach
    exact noPath (reach_trans preReach suffix)

/-- Dominators of a reachable vertex form a chain.  No reducibility
assumption, finite-order test, or external graph theorem is used. -/
theorem dominators_chain {E : V → V → Prop} {root x y target : V}
    (reachable : Reach E root target)
    (hx : Dominates E root x target) (hy : Dominates E root y target) :
    Dominates E root x y ∨ Dominates E root y x := by
  classical
  by_cases eq : x = y
  · subst y
    exact Or.inl (dominates_self E root x)
  obtain ⟨xs, path⟩ := reach_has_path reachable
  obtain ⟨ps, qs, _, suffix, split, _⟩ :=
    path_split path (dominates_iff_paths.mp hy xs path)
  by_cases before : x ∈ ps ++ [y]
  · have absent := path_split_disjoint path split eq before
    have endNe : target ≠ x := by
      intro heq
      subst target
      exact absent (by simp)
    exact Or.inl (dominates_of_avoiding_suffix hx endNe
      (walk_to_reach (walk_avoiding_vertex (path_to_walk suffix) absent)))
  · have hyx : Dominates E root y x := by
      apply dominates_iff_paths.mpr
      intro zs other
      by_cases mem : y ∈ zs ++ [x]
      · exact mem
      · have px := dominates_iff_paths.mp hx xs path
        have inSuffix : x ∈ qs ++ [target] := by
          have full : x ∈ ps ∨ x ∈ qs ++ [target] := by
            simpa [split, List.append_assoc] using px
          rcases full with hp | hq
          · exact False.elim (before (List.mem_append_left [y] hp))
          · exact hq
        obtain ⟨ss, tt, prePath, tail, split2, _⟩ := path_split suffix inSuffix
        have absentY : y ∉ tt ++ [target] := by
          have inPrefix : y ∈ ss ++ [x] := path_start_mem prePath
          exact path_split_disjoint suffix split2 (Ne.symm eq) inPrefix
        have rootNe : root ≠ y := by
          intro heq
          subst root
          exact mem (path_start_mem other)
        have targetNe : target ≠ y := by
          intro heq
          subst target
          exact absentY (by simp)
        have reach := reach_trans
          (walk_to_reach (walk_avoiding_vertex (path_to_walk other) mem))
          (walk_to_reach (walk_avoiding_vertex (path_to_walk tail) absentY))
        rcases hy with heq | heq | noPath
        · exact False.elim (rootNe heq.symm)
        · exact False.elim (targetNe heq.symm)
        · exact False.elim (noPath reach)
    exact Or.inr hyx

/-- On a simple path starting at `x`, domination of the final vertex by
`x` propagates backwards to every visited vertex. -/
theorem dominates_path_from_self {E : V → V → Prop} {root x target w : V}
    {xs : List V} (dom : Dominates E root x target)
    (path : Path E x xs target) (mem : w ∈ xs ++ [target]) :
    Dominates E root x w := by
  by_cases eq : x = w
  · subst w
    exact dominates_self E root x
  obtain ⟨ps, qs, prePath, suffix, split, _⟩ := path_split path mem
  have absent := path_split_disjoint path split eq (path_start_mem prePath)
  have endNe : target ≠ x := by
    intro eq
    subst target
    exact absent (by simp)
  exact dominates_of_avoiding_suffix dom endNe
    (walk_to_reach (walk_avoiding_vertex (path_to_walk suffix) absent))

end ReducibleFlow.Formal

