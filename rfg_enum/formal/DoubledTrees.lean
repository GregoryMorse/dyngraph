module
public import TreeLeafPruning

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Leaf contraction proves literal all-root validity for every doubled
tree, including rerooting at the leaf being pruned. -/
theorem doubled_tree_everywhere {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) :
    ∀ root, T1T2Collapse (doubledTree tree) root := by
  have inductiveClaim : ∀ n, ∀ (W : Type u) (r : W) (tree : RootedParentTree W r) (nodes : List W),
      nodes.length ≤ n → (∀ v, v ∈ nodes) → ∀ root, T1T2Collapse (doubledTree tree) root := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W r current nodes bound covered
      classical
      by_cases nontrivial : ∃ v : W, v ≠ r
      · obtain ⟨v, different, leaf⟩ := nonroot_tree_leaf current nodes covered nontrivial
        let next := pruneTreeLeaf current different leaf
        let smaller := subtypeVertices (fun x => x ≠ v) nodes
        have short : smaller.length < nodes.length :=
          proper_subtype_vertices_shorter nodes v (covered v) (fun notSelf => notSelf rfl)
        have allNext := ih smaller.length (by omega) (Survivors v) ⟨r, Ne.symm different⟩
          next smaller (Nat.le_refl _) (subtypeVertices_complete nodes (fun x _ => covered x))
        let pred := tree_leaf_predecessor current different leaf
        have survives : ∀ root : Survivors v, HUreducible (doubledTree current) root.val := by
          intro root
          have contractHU : HUreducible
              (contractRelation (doubledTree current) (current.parent v) v pred.2.1) root := by
            apply hu_supergraph_only_loops (E := doubledTree next)
            · intro a b edge
              exact ⟨a.val, b.val, (pruned_doubled_tree_iff current different leaf a b).mp edge,
                mergeMap_survivor _ _ _ a, mergeMap_survivor _ _ _ b⟩
            · exact fun _ _ edge => tree_leaf_contract_edge current different leaf edge
            · exact collapse_hu (allNext root)
          exact hu_contract_backward pred root contractHU
        intro root
        apply (finite_collapse_iff_hu nodes covered (doubled_tree_strong current root)).mpr
        by_cases removed : root = v
        · subst root
          exact hu_root_successor (tree_leaf_successor current leaf)
            (survives ⟨current.parent v, tree_parent_ne current different⟩)
        · exact survives ⟨root, removed⟩
      · have one : ∀ v : W, v = r := fun v => Classical.byContradiction
          (fun different => nontrivial ⟨v, different⟩)
        intro root
        apply (finite_collapse_iff_hu nodes covered (doubled_tree_strong current root)).mpr
        refine ⟨fun _ _ => False, fun _ _ edge => False.elim edge,
          fun _ _ edge _ => False.elim edge, ?_⟩
        intro a b _ _
        exact Or.inl ((one b).trans (one root).symm)
  exact inductiveClaim vertices.length V h tree vertices (Nat.le_refl _) complete

theorem tree_no_opposite_arcs {h a b : V} (tree : RootedParentTree V h)
    (first : TreeArc tree a b) : ¬ TreeArc tree b a :=
  fun second => tree.acyclic a b first (reach_edge second)

def doubledTreeEdgeOfSlot {h : V} (tree : RootedParentTree V h)
    (slot : Bool × {v // v ≠ h}) : DirectedEdge (doubledTree tree) :=
  match slot.1 with
  | false => ⟨(tree.parent slot.2.val, slot.2.val), Or.inl ⟨slot.2.property, rfl⟩⟩
  | true => ⟨(slot.2.val, tree.parent slot.2.val), Or.inr ⟨slot.2.property, rfl⟩⟩

noncomputable def doubledTreeEdgeToSlot {h : V} (tree : RootedParentTree V h)
    (e : DirectedEdge (doubledTree tree)) : Bool × {v // v ≠ h} := by
  classical
  exact if first : TreeArc tree e.val.1 e.val.2 then (false, ⟨e.val.2, first.1⟩)
    else (true, ⟨e.val.1, (e.property.resolve_left first).1⟩)

theorem doubled_tree_slot_roundtrip {h : V} (tree : RootedParentTree V h)
    (slot : Bool × {v // v ≠ h}) :
    doubledTreeEdgeToSlot tree (doubledTreeEdgeOfSlot tree slot) = slot := by
  classical
  rcases slot with ⟨side, vertex⟩
  cases side with
  | false =>
      have first : TreeArc tree (tree.parent vertex.val) vertex.val := ⟨vertex.property, rfl⟩
      simp [doubledTreeEdgeOfSlot, doubledTreeEdgeToSlot, first]
  | true =>
      have absent := tree_no_opposite_arcs tree (a := tree.parent vertex.val) ⟨vertex.property, rfl⟩
      simp [doubledTreeEdgeOfSlot, doubledTreeEdgeToSlot, absent]

theorem doubled_tree_edge_roundtrip {h : V} (tree : RootedParentTree V h)
    (e : DirectedEdge (doubledTree tree)) :
    doubledTreeEdgeOfSlot tree (doubledTreeEdgeToSlot tree e) = e := by
  classical
  by_cases first : TreeArc tree e.val.1 e.val.2
  · apply Subtype.ext
    simp only [doubledTreeEdgeToSlot, dif_pos first, doubledTreeEdgeOfSlot]
    exact Prod.ext first.2.symm rfl
  · have second := e.property.resolve_left first
    apply Subtype.ext
    simp only [doubledTreeEdgeToSlot, dif_neg first, doubledTreeEdgeOfSlot]
    exact Prod.ext rfl second.2.symm

/-- Exactly two ordered edges correspond to each non-root parent-tree
vertex. This is a bijection on actual ordered edges, not just a lower bound. -/
theorem doubled_tree_edge_number {h : V} (tree : RootedParentTree V h)
    (vertices : FiniteListing V) :
    directedEdgeNumber vertices (doubledTree tree) = 2 * (vertices.elements.length - 1) := by
  let rest := subtypeListing vertices (fun v => v ≠ h)
  let slots := productListing boolListing rest
  have exactSize := cardinality_bijection ⟨edgeListing vertices (doubledTree tree)⟩ ⟨slots⟩
    (doubledTreeEdgeToSlot tree) (doubledTreeEdgeOfSlot tree)
    (doubled_tree_edge_roundtrip tree) (doubled_tree_slot_roundtrip tree)
  rw [cardinality_from_listing _ (edgeListing vertices (doubledTree tree)),
    cardinality_from_listing _ slots] at exactSize
  have slotSize : slots.elements.length = 2 * (vertices.elements.length - 1) := by
    change (listProduct boolListing.elements rest.elements).length = _
    rw [listProduct_length]
    rw [show rest.elements.length = vertices.elements.length - 1 from allowed_one_length vertices h]
    rfl
  exact exactSize.trans slotSize

end ReducibleFlow.Formal

