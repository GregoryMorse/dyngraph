module
public import Contraction

@[expose] public section

/-! Preservation of the HU predicate under a legal T2 contraction. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem predecessor_edge_retained {E F : V → V → Prop} {root u v : V}
    (subset : ∀ a b, F a b → E a b)
    (back : ∀ a b, E a b → ¬ F a b → Dominates E root b a)
    (predecessor : UniquePredecessor E u v) (notRoot : root ≠ v)
    (reachable : Reach E root v) : F u v := by
  obtain ⟨xs, original⟩ := reach_has_path reachable
  have path := rooted_path_retained subset back original
  have nonempty : xs ≠ [] := by
    intro empty
    subst xs
    cases path
    exact notRoot rfl
  obtain ⟨p, hp, edge⟩ := walk_last_edge (path_to_walk path) nonempty
  rcases predecessor.2.2 p (subset p v edge) with pu | pv
  · subst p
    exact edge
  · subst p
    exact False.elim (path_end_not_mem path hp)

theorem hu_contract_forward {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (root : Survivors v)
    (reachable : Reach E root.val v) (hu : HUreducible E root.val) :
    HUreducible (contractRelation E u v predecessor.2.1) root := by
  classical
  obtain ⟨F, subset, acyclic, back⟩ := hu
  have uv := predecessor_edge_retained subset back predecessor root.property reachable
  have predF : UniquePredecessor F u v :=
    ⟨uv, predecessor.2.1, fun x edge => predecessor.2.2 x (subset x v edge)⟩
  let A := withoutLoops (contractRelation F u v predF.2.1)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a b edge
    obtain ⟨_, x, y, original, xa, yb⟩ := edge
    exact ⟨x, y, subset x y original, xa, yb⟩
  · intro a b edge path
    have ba : Reach (contractRelation F u v predF.2.1) b a :=
      reach_mono (fun _ _ e => e.2) path
    have forward := contract_edge_lift predF a b edge.2
    have backward := contract_reach_lift predF ba
    exact edge.1 (Subtype.ext (acyclic_same_scc_eq acyclic ⟨forward, backward⟩))
  · intro a b edge missing
    by_cases same : a = b
    · subst b
      exact dominates_self _ root a
    obtain ⟨x, y, original, xa, yb⟩ := edge
    have yNotV : y ≠ v := by
      intro removed
      subst y
      have bu : b.val = u := by
        simpa [mergeMap] using (congrArg Subtype.val yb).symm
      have au : a.val = u := by
        rcases predecessor.2.2 x original with xu | xv
        · subst x
          simpa [mergeMap, predecessor.2.1] using (congrArg Subtype.val xa).symm
        · subst x
          simpa [mergeMap] using (congrArg Subtype.val xa).symm
      exact same (Subtype.ext (au.trans bu.symm))
    have yval : y = b.val := by
      simpa [mergeMap, yNotV] using congrArg Subtype.val yb
    have notF : ¬ F x y := fun retained => missing ⟨same, x, y, retained, xa, yb⟩
    have dom : Dominates E root.val b.val x := by
      simpa [yval] using back x y original notF
    have quotient := contract_dominates_pushforward predecessor root b x dom
    rw [xa] at quotient
    exact quotient

theorem hu_contract_backward {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (root : Survivors v)
    (hu : HUreducible (contractRelation E u v predecessor.2.1) root) :
    HUreducible E root.val := by
  classical
  obtain ⟨A, _subset, acyclic, back⟩ := hu
  let q := mergeMap u v predecessor.2.1
  let F : V → V → Prop := fun x y => E x y ∧ ((x = u ∧ y = v) ∨ A (q x) (q y))
  have liftEdge : ∀ x y, F x y → Reach A (q x) (q y) := by
    intro x y edge
    rcases edge.2 with ⟨xu, yv⟩ | retained
    · subst x
      subst y
      have eq : q u = q v := by simp [q, mergeMap, predecessor.2.1]
      rw [eq]
      exact .refl
    · exact reach_edge retained
  refine ⟨F, fun _ _ edge => edge.1, ?_, ?_⟩
  · intro x y edge path
    rcases edge.2 with ⟨xu, yv⟩ | retained
    · subst x
      subst y
      obtain ⟨xs, walk⟩ := reach_has_walk path
      cases walk with
      | nil => exact predecessor.2.1 rfl
      | @cons _ d _ xs first tail =>
          have firstRetained : A (q v) (q d) := by
            rcases first.2 with forced | retained
            · exact False.elim (predecessor.2.1 forced.1.symm)
            · exact retained
          have rest := reach_lift q liftEdge (walk_to_reach tail)
          have eq : q u = q v := by simp [q, mergeMap, predecessor.2.1]
          rw [eq] at rest
          exact (acyclic _ _ firstRetained) rest
    · exact (acyclic _ _ retained) (reach_lift q liftEdge path)
  · intro x y edge missing
    by_cases removed : y = v
    · subst y
      rcases predecessor.2.2 x edge with xu | xv
      · exact False.elim (missing ⟨edge, Or.inl ⟨xu, rfl⟩⟩)
      · subst x
        exact dominates_self E root.val v
    · let head : Survivors v := ⟨y, removed⟩
      have originalQuotient : contractRelation E u v predecessor.2.1 (q x) (q y) :=
        ⟨x, y, edge, rfl, rfl⟩
      have notA : ¬ A (q x) (q y) := fun a => missing ⟨edge, Or.inr a⟩
      have quotientDom := back (q x) (q y) originalQuotient notA
      have headEq : q y = head := mergeMap_survivor u v predecessor.2.1 head
      rw [headEq] at quotientDom
      exact contract_dominates_pullback predecessor root head x quotientDom

theorem hu_contract_iff {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (root : Survivors v)
    (reachable : Reach E root.val v) :
    HUreducible E root.val ↔ HUreducible (contractRelation E u v predecessor.2.1) root :=
  ⟨hu_contract_forward predecessor root reachable, hu_contract_backward predecessor root⟩

end ReducibleFlow.Formal

