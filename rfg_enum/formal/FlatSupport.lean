module
public import ReturnAssembly

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def DominatorCone (E : V → V → Prop) (h x v : V) : Prop := Dominates E h x v

theorem dominator_cone_self (E : V → V → Prop) (h x : V) : DominatorCone E h x x :=
  dominates_self E h x

theorem dominator_cone_excludes_root {E : V → V → Prop} {h x : V} (different : x ≠ h) :
    ¬ DominatorCone E h x h := by
  intro member
  have contains := dominates_iff_paths.mp member [] (Path.nil (a := h))
  exact different (by simpa using contains)

theorem outside_cone_reachable {E : V → V → Prop} {h x v : V}
    (outside : ¬ DominatorCone E h x v) : Reach (deleteVertex E x) h v := by
  apply Classical.byContradiction
  intro missing
  exact outside (Or.inr (Or.inr missing))

theorem deleted_reachable_outside_cone {E : V → V → Prop} {h x v : V}
    (different : x ≠ h) (targetNe : v ≠ x)
    (path : Reach (deleteVertex E x) h v) : ¬ DominatorCone E h x v := by
  intro dom
  rcases dom with same | same | impossible
  · exact different same
  · exact targetNe same.symm
  · exact impossible path

theorem cone_common_entry {E : V → V → Prop} {h x : V} :
    ∀ a d, ¬ DominatorCone E h x a → DominatorCone E h x d → E a d → d = x := by
  intro a d outside inside edge
  apply Classical.byContradiction
  intro targetNe
  have sourceNe : a ≠ x := by
    intro same
    subst a
    exact outside (dominator_cone_self E h x)
  exact outside (dominates_of_avoiding_suffix inside targetNe (reach_edge ⟨sourceNe, targetNe, edge⟩))

/-- The suffix of a simple old-root path, split at a dominator, avoids
the old root. This is the acyclic path used in the flat escape argument. -/
theorem cone_reachable_avoiding_root {E : V → V → Prop} {h x v : V}
    (different : x ≠ h) (reachable : Reach E h v) (member : DominatorCone E h x v) :
    Reach (deleteVertex E h) x v := by
  obtain ⟨xs, path⟩ := reach_has_path reachable
  obtain ⟨ps, qs, prefixPath, suffix, split, _⟩ := path_split path
    (dominates_iff_paths.mp member xs path)
  have avoids := path_split_disjoint path split (Ne.symm different) (path_start_mem prefixPath)
  exact walk_to_reach (walk_avoiding_vertex (path_to_walk suffix) avoids)

/-- In a strong flat graph every escape target lies in the old-root SCC
after deleting the cone root. No everywhere-validity hypothesis is needed. -/
theorem flat_escape_target_scc {E : V → V → Prop} {h x a d : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (inside : DominatorCone E h x a) (outside : ¬ DominatorCone E h x d) (edge : E a d) :
    DeletedSCC E x h d := by
  classical
  have targetNe : d ≠ x := by
    intro same
    subst d
    exact outside (dominator_cone_self E h x)
  have toTarget := outside_cone_reachable outside
  have toRoot : Reach (deleteVertex E x) d h := by
    apply Classical.byContradiction
    intro missing
    have targetNeRoot : d ≠ h := by
      intro same
      subst d
      exact missing .refl
    have sourceNeRoot : a ≠ h := by
      intro same
      subst a
      exact dominator_cone_excludes_root different inside
    have toSource := cone_reachable_avoiding_root different (strong h a) inside
    obtain ⟨xs, path⟩ := reach_has_path (strong d h)
    have dom : Dominates E d x h := Or.inr (Or.inr missing)
    obtain ⟨ps, qs, prefixPath, _, split, _⟩ := path_split path
      (dominates_iff_paths.mp dom xs path)
    have avoids : h ∉ ps ++ [x] := by
      intro member
      rcases (show h ∈ ps ∨ h = x by simpa using member) with member | same
      · exact path_end_not_mem path (by rw [split]; exact List.mem_append_left qs member)
      · exact different same.symm
    have targetToX := walk_to_reach (walk_avoiding_vertex (path_to_walk prefixPath) avoids)
    exact flat a d ⟨sourceNeRoot, targetNeRoot, edge⟩ (reach_trans targetToX toSource)
  exact ⟨targetNe, toTarget, toRoot⟩

theorem root_scc_outside_cone {E : V → V → Prop} {h x v : V} (different : x ≠ h)
    (member : DeletedSCC E x h v) : ¬ DominatorCone E h x v :=
  deleted_reachable_outside_cone different member.1 member.2.1

/-- An exterior sender into the old-root SCC belongs to the deleted
vertex's dominator cone. Otherwise its own avoidance paths put it in the SCC. -/
theorem root_scc_entry_sender_in_cone {E : V → V → Prop} {h x a d : V}
    (outside : ¬ DeletedSCC E x h a) (inside : DeletedSCC E x h d) (edge : E a d) :
    DominatorCone E h x a := by
  apply Classical.byContradiction
  intro outsideCone
  have sourceNe : a ≠ x := by
    intro same
    subst a
    exact outsideCone (dominator_cone_self E h x)
  have first := outside_cone_reachable outsideCone
  have last := reach_trans (reach_edge ⟨sourceNe, inside.1, edge⟩) inside.2.2
  exact outside ⟨sourceNe, first, last⟩

theorem flat_scc_away_from_root_singleton {E : V → V → Prop} {h x t a b : V}
    (flat : Acyclic (deleteVertex E h)) (outside : ¬ DeletedSCC E x t h)
    (first : DeletedSCC E x t a) (second : DeletedSCC E x t b) : a = b := by
  have lift : ∀ p q, inside E (DeletedSCC E x t) p q → deleteVertex E h p q := by
    intro p q edge
    exact ⟨fun same => outside (same ▸ edge.1),
      fun same => outside (same ▸ edge.2.1), edge.2.2⟩
  exact acyclic_same_scc_eq flat
    ⟨reach_mono lift (deleted_scc_strong first second),
      reach_mono lift (deleted_scc_strong second first)⟩

end ReducibleFlow.Formal

