module
public import Perturbation

@[expose] public section

/-! The actual vertex-merging operation for T2.  A contraction identifies
`v` with its predecessor `u` and transports every original arc; generated
self-loops are retained here and handled separately by loop irrelevance.
The HU/contraction equivalence is not yet asserted in this module. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def UniquePredecessor (E : V → V → Prop) (u v : V) : Prop :=
  E u v ∧ u ≠ v ∧ ∀ x, E x v → x = u ∨ x = v

theorem unique_predecessor_dominates {E : V → V → Prop} {root u v : V}
    (predecessor : UniquePredecessor E u v) (notRoot : root ≠ v) :
    Dominates E root u v := by
  apply dominates_iff_paths.mpr
  intro xs path
  have nonempty : xs ≠ [] := by
    intro empty
    subst xs
    cases path
    exact notRoot rfl
  obtain ⟨p, hp, edge⟩ := walk_last_edge (path_to_walk path) nonempty
  rcases predecessor.2.2 p edge with eq | eq
  · subst p
    exact List.mem_append_left [v] hp
  · subst p
    exact False.elim (path_end_not_mem path hp)

theorem acyclic_same_scc_eq {E : V → V → Prop} {a b : V}
    (acyclic : Acyclic E) (scc : SameSCC E a b) : a = b := by
  by_cases eq : a = b
  · exact eq
  · obtain ⟨xs, walk⟩ := reach_has_walk scc.1
    cases walk with
    | nil => exact False.elim (eq rfl)
    | cons edge tail =>
        exact False.elim ((acyclic _ _ edge) (reach_trans (walk_to_reach tail) scc.2))

theorem reach_map {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (edgeMap : ∀ a b, E a b → F (f a) (f b))
    {a b : V} (path : Reach E a b) : Reach F (f a) (f b) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact .tail ih (edgeMap _ _ edge)

theorem reach_lift {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (edgeLift : ∀ a b, E a b → Reach F (f a) (f b))
    {a b : V} (path : Reach E a b) : Reach F (f a) (f b) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact reach_trans ih (edgeLift _ _ edge)

abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

theorem mergeMap_survivor (u v : V) (different : u ≠ v) (x : Survivors v) :
    mergeMap u v different x.val = x := by
  apply Subtype.ext
  simp [mergeMap, x.property]

theorem mergeMap_removed (u v : V) (different : u ≠ v) :
    mergeMap u v different v = ⟨u, different⟩ := by simp [mergeMap]

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

theorem reach_contract {E : V → V → Prop} {u v a b : V}
    (different : u ≠ v) (path : Reach E a b) :
    Reach (contractRelation E u v different)
      (mergeMap u v different a) (mergeMap u v different b) := by
  exact reach_map (mergeMap u v different)
    (fun x y edge => ⟨x, y, edge, rfl, rfl⟩) path

/-- Every quotient edge expands into an original path of length at most
two, or the empty path for an edge that contracts into a self-loop. -/
theorem contract_edge_lift {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (a b : Survivors v)
    (edge : contractRelation E u v predecessor.2.1 a b) : Reach E a.val b.val := by
  classical
  obtain ⟨x, y, original, xa, yb⟩ := edge
  by_cases removedTarget : y = v
  · subst y
    have bv : b.val = u := by
      have eq := congrArg Subtype.val yb
      simpa [mergeMap] using eq.symm
    have av : a.val = u := by
      rcases predecessor.2.2 x original with xu | xv
      · subst x
        have eq := congrArg Subtype.val xa
        simpa [mergeMap, predecessor.2.1] using eq.symm
      · subst x
        have eq := congrArg Subtype.val xa
        simpa [mergeMap] using eq.symm
    rw [av, bv]
    exact .refl
  · have yval : y = b.val := by
      simpa [mergeMap, removedTarget] using congrArg Subtype.val yb
    by_cases removedSource : x = v
    · subst x
      have aval : a.val = u := by
        simpa [mergeMap] using (congrArg Subtype.val xa).symm
      have first : E a.val v := by simpa [aval] using predecessor.1
      have second : E v b.val := by simpa [yval] using original
      exact Reach.tail (reach_edge first) second
    · have xval : x = a.val := by
        simpa [mergeMap, removedSource] using congrArg Subtype.val xa
      exact reach_edge (by simpa [xval, yval] using original)

theorem contract_reach_lift {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) {a b : Survivors v}
    (path : Reach (contractRelation E u v predecessor.2.1) a b) :
    Reach E a.val b.val :=
  reach_lift Subtype.val (contract_edge_lift predecessor) path

theorem contract_reach_iff {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (a b : Survivors v) :
    Reach (contractRelation E u v predecessor.2.1) a b ↔ Reach E a.val b.val := by
  constructor
  · exact contract_reach_lift predecessor
  · intro path
    have quotient := reach_contract predecessor.2.1 path
    simpa only [mergeMap_survivor] using quotient

theorem mergeMap_ne_survivor {u v x : V} (different : u ≠ v) (z : Survivors v)
    (notZ : x ≠ z.val) (safe : x ≠ v ∨ u ≠ z.val) :
    mergeMap u v different x ≠ z := by
  classical
  intro eq
  by_cases removed : x = v
  · subst x
    have une : u ≠ z.val := safe.resolve_left (fun h => h rfl)
    exact une (by simpa [mergeMap] using congrArg Subtype.val eq)
  · exact notZ (by simpa [mergeMap, removed] using congrArg Subtype.val eq)

theorem deleting_predecessor_blocks_removed {E : V → V → Prop} {u v a b : V}
    (predecessor : UniquePredecessor E u v)
    (path : Reach (deleteVertex E u) a b) (notRemoved : a ≠ v) : b ≠ v := by
  induction path with
  | refl => exact notRemoved
  | @tail p q _ edge ih =>
      intro eq
      subst q
      rcases predecessor.2.2 p edge.2.2 with pu | pv
      · exact edge.1 pu
      · exact ih pv

/-- Quotient paths that avoid a surviving vertex lift to original paths
avoiding the same vertex, including the difficult case of deleting the
predecessor which absorbed `v`. -/
theorem contract_deleted_edge_lift {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (z a b : Survivors v)
    (edge : deleteVertex (contractRelation E u v predecessor.2.1) z a b) :
    Reach (deleteVertex E z.val) a.val b.val := by
  classical
  obtain ⟨ha, hb, x, y, original, xa, yb⟩ := edge
  have hx : x ≠ z.val := by
    intro eq
    subst x
    have za : z = a := by simpa only [mergeMap_survivor] using xa
    exact ha za.symm
  have hy : y ≠ z.val := by
    intro eq
    subst y
    have zb : z = b := by simpa only [mergeMap_survivor] using yb
    exact hb zb.symm
  by_cases deletedU : z.val = u
  · have xNotV : x ≠ v := by
      intro eq
      subst x
      have au : a.val = u := by
        simpa [mergeMap] using (congrArg Subtype.val xa).symm
      exact ha (Subtype.ext (au.trans deletedU.symm))
    have yNotV : y ≠ v := by
      intro eq
      subst y
      have bu : b.val = u := by
        simpa [mergeMap] using (congrArg Subtype.val yb).symm
      exact hb (Subtype.ext (bu.trans deletedU.symm))
    have xval : x = a.val := by
      simpa [mergeMap, xNotV] using congrArg Subtype.val xa
    have yval : y = b.val := by
      simpa [mergeMap, yNotV] using congrArg Subtype.val yb
    exact reach_edge (by simpa [deleteVertex, xval, yval] using And.intro hx (And.intro hy original))
  · have predDeleted : UniquePredecessor (deleteVertex E z.val) u v :=
      ⟨⟨Ne.symm deletedU, Ne.symm z.property, predecessor.1⟩,
        predecessor.2.1, fun p ep => predecessor.2.2 p ep.2.2⟩
    have quotientEdge : contractRelation (deleteVertex E z.val) u v predDeleted.2.1 a b :=
      ⟨x, y, ⟨hx, hy, original⟩, xa, yb⟩
    exact contract_edge_lift predDeleted a b quotientEdge

theorem contract_deleted_reach_lift {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (z : Survivors v)
    {a b : Survivors v}
    (path : Reach (deleteVertex (contractRelation E u v predecessor.2.1) z) a b) :
    Reach (deleteVertex E z.val) a.val b.val :=
  reach_lift Subtype.val (contract_deleted_edge_lift predecessor z) path

theorem deleted_reach_contract {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (z a : Survivors v) {b : V}
    (path : Reach (deleteVertex E z.val) a.val b) :
    Reach (deleteVertex (contractRelation E u v predecessor.2.1) z)
      (mergeMap u v predecessor.2.1 a.val) (mergeMap u v predecessor.2.1 b) := by
  classical
  induction path with
  | refl => exact .refl
  | @tail p q hp edge ih =>
      have safe (w : V) (hw : Reach (deleteVertex E z.val) a.val w) :
          w ≠ v ∨ u ≠ z.val := by
        by_cases eq : z.val = u
        · have hu : Reach (deleteVertex E u) a.val w := by simpa [eq] using hw
          exact Or.inl (deleting_predecessor_blocks_removed predecessor hu a.property)
        · exact Or.inr (Ne.symm eq)
      have pNe := mergeMap_ne_survivor predecessor.2.1 z edge.1 (safe p hp)
      have qNe := mergeMap_ne_survivor predecessor.2.1 z edge.2.1
        (safe q (Reach.tail hp edge))
      exact Reach.tail ih ⟨pNe, qNe, p, q, edge.2.2, rfl, rfl⟩

theorem contract_deleted_reach_iff {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (z a b : Survivors v) :
    Reach (deleteVertex (contractRelation E u v predecessor.2.1) z) a b ↔
      Reach (deleteVertex E z.val) a.val b.val := by
  constructor
  · exact contract_deleted_reach_lift predecessor z
  · intro path
    have quotient := deleted_reach_contract predecessor z a path
    simpa only [mergeMap_survivor] using quotient

theorem contract_dominates_iff {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (root x target : Survivors v) :
    Dominates (contractRelation E u v predecessor.2.1) root x target ↔
      Dominates E root.val x.val target.val := by
  constructor
  · intro dom
    rcases dom with eq | eq | avoids
    · exact Or.inl (congrArg Subtype.val eq)
    · exact Or.inr (Or.inl (congrArg Subtype.val eq))
    · exact Or.inr (Or.inr (fun path =>
        avoids ((contract_deleted_reach_iff predecessor x root target).mpr path)))
  · intro dom
    rcases dom with eq | eq | avoids
    · exact Or.inl (Subtype.ext eq)
    · exact Or.inr (Or.inl (Subtype.ext eq))
    · exact Or.inr (Or.inr (fun path =>
        avoids ((contract_deleted_reach_iff predecessor x root target).mp path)))

/-- Domination transfers through T2 even when the tail of the edge is
the absorbed vertex.  The dominator itself is a surviving vertex. -/
theorem contract_dominates_pullback {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (root x : Survivors v) (target : V)
    (dom : Dominates (contractRelation E u v predecessor.2.1) root x
      (mergeMap u v predecessor.2.1 target)) : Dominates E root.val x.val target := by
  classical
  by_cases removed : target = v
  · subst target
    have quotientDom : Dominates (contractRelation E u v predecessor.2.1)
        root x ⟨u, predecessor.2.1⟩ := by simpa only [mergeMap_removed] using dom
    have originalDom := (contract_dominates_iff predecessor root x
      ⟨u, predecessor.2.1⟩).mp quotientDom
    exact dominates_trans originalDom (unique_predecessor_dominates predecessor root.property)
  · let survivor : Survivors v := ⟨target, removed⟩
    have quotientDom : Dominates (contractRelation E u v predecessor.2.1)
        root x survivor := by
      change Dominates (contractRelation E u v predecessor.2.1) root x
        (mergeMap u v predecessor.2.1 survivor.val) at dom
      rw [mergeMap_survivor] at dom
      exact dom
    exact (contract_dominates_iff predecessor root x survivor).mp quotientDom

theorem contract_dominates_pushforward {E : V → V → Prop} {u v : V}
    (predecessor : UniquePredecessor E u v) (root x : Survivors v) (target : V)
    (dom : Dominates E root.val x.val target) :
    Dominates (contractRelation E u v predecessor.2.1) root x
      (mergeMap u v predecessor.2.1 target) := by
  classical
  by_cases removed : target = v
  · subst target
    have originalDom : Dominates E root.val x.val u := by
      by_cases eq : x.val = u
      · simpa [eq] using dominates_self E root.val u
      · exact dominates_of_avoiding_suffix dom (Ne.symm x.property)
          (reach_edge ⟨Ne.symm eq, Ne.symm x.property, predecessor.1⟩)
    have quotientDom := (contract_dominates_iff predecessor root x
      ⟨u, predecessor.2.1⟩).mpr originalDom
    simpa only [mergeMap_removed] using quotientDom
  · let survivor : Survivors v := ⟨target, removed⟩
    have quotientDom := (contract_dominates_iff predecessor root x survivor).mpr dom
    change Dominates (contractRelation E u v predecessor.2.1) root x
      (mergeMap u v predecessor.2.1 survivor.val)
    rw [mergeMap_survivor]
    exact quotientDom

end ReducibleFlow.Formal

