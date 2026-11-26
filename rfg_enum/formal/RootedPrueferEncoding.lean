module
public import TreeLeafRestoration
public import HeaderCounts

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PrueferLeaf {h : V} (tree : RootedParentTree V h) (v : V) : Prop :=
  v ≠ h ∧ ∀ w, ¬ TreeArc tree v w

noncomputable def chooseNonemptyVertex (P : V → Prop) (existsVertex : ∃ v, P v) : V :=
  Classical.choose existsVertex

theorem choose_nonempty_vertex_spec (P : V → Prop) (existsVertex : ∃ v, P v) :
    P (chooseNonemptyVertex P existsVertex) := Classical.choose_spec existsVertex

theorem choose_nonempty_vertex_congr {P Q : V → Prop} (first : ∃ v, P v) (second : ∃ v, Q v)
    (same : ∀ v, P v ↔ Q v) : chooseNonemptyVertex P first = chooseNonemptyVertex Q second := by
  have predicates : P = Q := funext (fun v => propext (same v))
  cases predicates
  rfl

noncomputable def chosenPrueferLeaf {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (size : 2 ≤ vertices.elements.length) : V :=
  chooseNonemptyVertex (PrueferLeaf tree) (nonroot_tree_leaf tree vertices.elements vertices.complete
    (finite_listing_has_other vertices size h))

theorem chosen_pruefer_leaf_spec {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (size : 2 ≤ vertices.elements.length) : PrueferLeaf tree (chosenPrueferLeaf vertices tree size) :=
  choose_nonempty_vertex_spec _ _

theorem one_vertex_listing_equal (vertices : FiniteListing V) (size : vertices.elements.length = 1)
    (root v : V) : v = root := by
  obtain ⟨a, single⟩ := List.length_eq_one_iff.mp size
  have first := vertices.complete v
  have second := vertices.complete root
  rw [single] at first second
  exact (List.mem_singleton.mp first).trans (List.mem_singleton.mp second).symm

noncomputable def rootedParentWord (n : Nat) {V : Type u} {h : V}
    (vertices : FiniteListing V) (tree : RootedParentTree V h) (size : vertices.elements.length = n) : List V :=
  match n with
  | 0 => []
  | 1 => []
  | n + 2 =>
    let leaf := chosenPrueferLeaf vertices tree (by omega)
    let leafSpec := chosen_pruefer_leaf_spec vertices tree (by omega)
    let smaller := pruneTreeLeaf tree leafSpec.1 leafSpec.2
    let labels := treeSurvivorListing vertices leaf
    tree.parent leaf :: (rootedParentWord (n + 1) labels smaller (by
      rw [tree_survivor_listing_length, size]
      omega)).map Subtype.val
termination_by n

theorem rooted_parent_word_step {h : V} (n : Nat) (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (size : vertices.elements.length = n + 2) :
    let leaf := chosenPrueferLeaf vertices tree (by omega)
    let leafSpec := chosen_pruefer_leaf_spec vertices tree (by omega)
    rootedParentWord (n + 2) vertices tree size = tree.parent leaf ::
      (rootedParentWord (n + 1) (treeSurvivorListing vertices leaf)
        (pruneTreeLeaf tree leafSpec.1 leafSpec.2) (by
          rw [tree_survivor_listing_length, size]
          omega)).map Subtype.val := by
  simp only [rootedParentWord]

theorem rooted_parent_word_length (n : Nat) :
    ∀ {V : Type u} {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h)
      (size : vertices.elements.length = n), (rootedParentWord n vertices tree size).length = n - 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V h vertices tree size
    cases n with
    | zero => rw [rootedParentWord.eq_1]; rfl
    | succ n =>
      cases n with
      | zero => rw [rootedParentWord.eq_2]; rfl
      | succ n =>
        rw [rooted_parent_word_step]
        simp only [List.length_cons, List.length_map]
        rw [ih (n + 1) (by omega)]
        omega

/-- Every occurrence in the elimination word is a source of a parent
arc, and every such source occurs. This is the leaf/word support bridge
needed to invert the code and forbid specified parent labels. -/
theorem rooted_parent_word_occurs (n : Nat) :
    ∀ {V : Type u} {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h)
      (size : vertices.elements.length = n) (v : V),
      v ∈ rootedParentWord n vertices tree size ↔ ∃ w, TreeArc tree v w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V h vertices tree size v
    cases n with
    | zero =>
      have positive := finite_listing_positive vertices h
      omega
    | succ n =>
      cases n with
      | zero =>
        rw [rootedParentWord.eq_2]
        constructor
        · intro member; cases member
        · intro ⟨w, edge⟩
          exact False.elim (edge.1 (one_vertex_listing_equal vertices size h w))
      | succ n =>
        let leaf := chosenPrueferLeaf vertices tree (by omega)
        have leafSpec := chosen_pruefer_leaf_spec vertices tree (by omega)
        let labels := treeSurvivorListing vertices leaf
        let smaller := pruneTreeLeaf tree leafSpec.1 leafSpec.2
        have smallerSize : labels.elements.length = n + 1 := by
          rw [tree_survivor_listing_length, size]
          omega
        have step : rootedParentWord (n + 2) vertices tree size = tree.parent leaf ::
            (rootedParentWord (n + 1) labels smaller smallerSize).map Subtype.val :=
          rooted_parent_word_step n vertices tree size
        rw [step]
        constructor
        · intro member
          rcases List.mem_cons.mp member with first | tail
          · exact ⟨leaf, leafSpec.1, first⟩
          · obtain ⟨old, member, equal⟩ := List.mem_map.mp tail
            obtain ⟨w, arc⟩ := (ih (n + 1) (by omega) labels smaller smallerSize old).mp member
            have original := (pruned_tree_arc_iff tree leafSpec.1 leafSpec.2 old w).mp arc
            exact ⟨w.val, equal ▸ original⟩
        · intro ⟨w, arc⟩
          by_cases removed : w = leaf
          · subst w
            exact List.mem_cons.mpr (Or.inl arc.2)
          · have source : v ≠ leaf := by
              intro same
              have atLeaf : TreeArc tree leaf w := same ▸ arc
              exact leafSpec.2 w atLeaf
            have old := (pruned_tree_arc_iff tree leafSpec.1 leafSpec.2
              ⟨v, source⟩ ⟨w, removed⟩).mpr arc
            have member := (ih (n + 1) (by omega) labels smaller smallerSize ⟨v, source⟩).mpr ⟨⟨w, removed⟩, old⟩
            exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨⟨v, source⟩, member, rfl⟩))

def RootFinalWord (h : V) (word : List V) : Prop := word = [] ∨ ∃ before, word = before ++ [h]

theorem rooted_parent_word_root_final (n : Nat) :
    ∀ {V : Type u} {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h)
      (size : vertices.elements.length = n), RootFinalWord h (rootedParentWord n vertices tree size) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V h vertices tree size
    cases n with
    | zero => exact Or.inl (rootedParentWord.eq_1 _ _ _)
    | succ n =>
      cases n with
      | zero => exact Or.inl (rootedParentWord.eq_2 _ _ _)
      | succ n =>
        let leaf := chosenPrueferLeaf vertices tree (by omega)
        have leafSpec := chosen_pruefer_leaf_spec vertices tree (by omega)
        let labels := treeSurvivorListing vertices leaf
        let smaller := pruneTreeLeaf tree leafSpec.1 leafSpec.2
        have smallerSize : labels.elements.length = n + 1 := by
          rw [tree_survivor_listing_length, size]
          omega
        have step : rootedParentWord (n + 2) vertices tree size = tree.parent leaf ::
            (rootedParentWord (n + 1) labels smaller smallerSize).map Subtype.val :=
          rooted_parent_word_step n vertices tree size
        rw [step]
        rcases ih (n + 1) (by omega) labels smaller smallerSize with empty | ⟨before, last⟩
        · have length := rooted_parent_word_length (n + 1) labels smaller smallerSize
          rw [empty] at length
          have one : labels.elements.length = 1 := by simp only [List.length_nil] at length; omega
          have parentRoot := one_vertex_listing_equal labels one ⟨h, Ne.symm leafSpec.1⟩
            ⟨tree.parent leaf, tree_parent_ne tree leafSpec.1⟩
          refine Or.inr ⟨[], ?_⟩
          simp only [empty, List.map_nil, List.nil_append]
          exact congrArg (fun v => [v]) (congrArg Subtype.val parentRoot)
        · exact Or.inr ⟨tree.parent leaf :: before.map Subtype.val,
            by simp only [last, List.map_append, List.map_cons, List.map_nil, List.cons_append]⟩

theorem singleton_tree_parent_weight {h : V} (vertices : FiniteListing V)
    (size : vertices.elements.length = 1) (capacity : V → Nat) (tree : RootedParentTree V h) :
    treeParentWeight vertices capacity tree = 1 := by
  have noNonroot : ∀ x : {v : V // v ≠ h}, False :=
    fun x => x.property (one_vertex_listing_equal vertices size h x.val)
  have empty : (subtypeListing vertices (fun x => x ≠ h)).elements = [] := by
    cases shape : (subtypeListing vertices (fun x => x ≠ h)).elements with
    | nil => rfl
    | cons x tail => exact False.elim (noNonroot x)
  rw [treeParentWeight, empty]
  rfl

/-- Exact parent-capacity product, before summing over any trees.
The final protected root contributes the final word letter. -/
theorem rooted_parent_word_weight (n : Nat) :
    ∀ {V : Type u} {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h)
      (size : vertices.elements.length = n) (capacity : V → Nat),
      treeParentWeight vertices capacity tree = ((rootedParentWord n vertices tree size).map capacity).prod := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V h vertices tree size capacity
    cases n with
    | zero =>
      have positive := finite_listing_positive vertices h
      omega
    | succ n =>
      cases n with
      | zero =>
        rw [rootedParentWord.eq_2]
        simp only [List.map_nil, List.prod_nil]
        exact singleton_tree_parent_weight vertices size capacity tree
      | succ n =>
        let leaf := chosenPrueferLeaf vertices tree (by omega)
        have leafSpec := chosen_pruefer_leaf_spec vertices tree (by omega)
        let labels := treeSurvivorListing vertices leaf
        let smaller := pruneTreeLeaf tree leafSpec.1 leafSpec.2
        have smallerSize : labels.elements.length = n + 1 := by
          rw [tree_survivor_listing_length, size]
          omega
        have step : rootedParentWord (n + 2) vertices tree size = tree.parent leaf ::
            (rootedParentWord (n + 1) labels smaller smallerSize).map Subtype.val :=
          rooted_parent_word_step n vertices tree size
        rw [step]
        simp only [List.map_cons, List.prod_cons, List.map_map]
        rw [pruned_tree_parent_weight vertices capacity tree leafSpec.1 leafSpec.2,
          ih (n + 1) (by omega) labels smaller smallerSize (fun x => capacity x.val)]
        rfl

theorem finite_tree_root_has_child {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (size : 2 ≤ vertices.elements.length) : ∃ w, TreeArc tree h w := by
  obtain ⟨v, different⟩ := finite_listing_has_other vertices size h
  obtain ⟨word, walk⟩ := reach_has_walk (tree.flow v)
  cases walk with
  | nil => exact False.elim (different rfl)
  | cons edge _ => exact ⟨_, edge⟩

theorem rooted_parent_word_missing_leaf {h : V} (n : Nat) (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (size : vertices.elements.length = n) (nontrivial : 2 ≤ n) (v : V) :
    v ∉ rootedParentWord n vertices tree size ↔ PrueferLeaf tree v := by
  rw [rooted_parent_word_occurs n vertices tree size]
  constructor
  · intro missing
    refine ⟨?_, fun w edge => missing ⟨w, edge⟩⟩
    intro same
    subst v
    exact missing (finite_tree_root_has_child vertices tree (by omega))
  · intro leaf ⟨w, edge⟩
    exact leaf.2 w edge

end ReducibleFlow.Formal

