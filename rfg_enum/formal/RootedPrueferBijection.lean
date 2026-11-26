module
public import RootedPrueferEncoding

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem chosen_pruefer_leaf_congr {h : V} (vertices : FiniteListing V)
    (first second : RootedParentTree V h) (size : 2 ≤ vertices.elements.length)
    (same : ∀ v, PrueferLeaf first v ↔ PrueferLeaf second v) :
    chosenPrueferLeaf vertices first size = chosenPrueferLeaf vertices second size :=
  choose_nonempty_vertex_congr _ _ same

theorem rooted_parent_word_known_leaf {h v : V} (n : Nat) (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (size : vertices.elements.length = n + 2)
    (different : v ≠ h) (leaf : ∀ w, ¬ TreeArc tree v w)
    (chosen : chosenPrueferLeaf vertices tree (by omega) = v) :
    rootedParentWord (n + 2) vertices tree size = tree.parent v ::
      (rootedParentWord (n + 1) (treeSurvivorListing vertices v)
        (pruneTreeLeaf tree different leaf) (by rw [tree_survivor_listing_length, size]; omega)).map Subtype.val := by
  cases chosen
  exact rooted_parent_word_step n vertices tree size

theorem subtype_value_list_injective {P : V → Prop} {first second : List {v // P v}}
    (same : first.map Subtype.val = second.map Subtype.val) : first = second := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => rfl
    | cons => cases same
  | cons a first ih =>
    cases second with
    | nil => cases same
    | cons b second =>
      have parts := List.cons.inj same
      have heads : a = b := Subtype.ext parts.1
      rw [heads, ih parts.2]

theorem rooted_parent_word_injective (n : Nat) :
    ∀ {V : Type u} {h : V} (vertices : FiniteListing V)
      (first second : RootedParentTree V h) (size : vertices.elements.length = n),
      rootedParentWord n vertices first size = rootedParentWord n vertices second size → first = second := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V h vertices first second size words
    cases n with
    | zero =>
      have positive := finite_listing_positive vertices h
      omega
    | succ n =>
      cases n with
      | zero =>
        apply rooted_parent_tree_ext
        funext v
        exact (one_vertex_listing_equal vertices size h (first.parent v)).trans
          (one_vertex_listing_equal vertices size h (second.parent v)).symm
      | succ n =>
        let v := chosenPrueferLeaf vertices first (by omega)
        have firstSpec := chosen_pruefer_leaf_spec vertices first (by omega)
        have candidates : ∀ x, PrueferLeaf first x ↔ PrueferLeaf second x := by
          intro x
          rw [← rooted_parent_word_missing_leaf (n + 2) vertices first size (by omega),
            ← rooted_parent_word_missing_leaf (n + 2) vertices second size (by omega), words]
        have chosen := chosen_pruefer_leaf_congr vertices first second (by omega) candidates
        have secondSpec : PrueferLeaf second v := (candidates v).mp firstSpec
        have chosenSecond : chosenPrueferLeaf vertices second (by omega) = v := chosen.symm
        let labels := treeSurvivorListing vertices v
        have smallerSize : labels.elements.length = n + 1 := by
          rw [tree_survivor_listing_length, size]
          omega
        have firstStep := rooted_parent_word_known_leaf n vertices first size firstSpec.1 firstSpec.2 rfl
        have secondStep := rooted_parent_word_known_leaf n vertices second size secondSpec.1 secondSpec.2 chosenSecond
        have parts := List.cons.inj (firstStep.symm.trans (words.trans secondStep))
        have smallerWords := subtype_value_list_injective parts.2
        have smallerTrees := ih (n + 1) (by omega) labels
          (pruneTreeLeaf first firstSpec.1 firstSpec.2) (pruneTreeLeaf second secondSpec.1 secondSpec.2)
          smallerSize smallerWords
        have pairs : treeLeafSplit firstSpec.1 (⟨first, firstSpec.2⟩ : TreeLeafFamily V h v) =
            treeLeafSplit firstSpec.1 (⟨second, secondSpec.2⟩ : TreeLeafFamily V h v) :=
          Prod.ext smallerTrees (Subtype.ext parts.1)
        exact congrArg Subtype.val (label_iso_injective (treeLeafLabels firstSpec.1) pairs)

def prueferStarTree (V : Type u) (h : V) : RootedParentTree V h where
  parent := fun _ => h
  root := rfl
  acyclic := by
    intro a b edge path
    obtain ⟨different, rfl⟩ := edge
    cases path with
    | refl => exact different rfl
    | tail _ incoming => exact incoming.1 rfl
  flow := by
    intro v
    by_cases same : v = h
    · subst v; exact .refl
    · exact reach_edge ⟨same, rfl⟩

theorem missing_word_vertex (vertices : FiniteListing V) (word : List V)
    (short : word.length < vertices.elements.length) : ∃ v, v ∉ word := by
  classical
  apply Classical.byContradiction
  intro absent
  have all : ∀ v, v ∈ word := by
    intro v
    by_cases member : v ∈ word
    · exact member
    · exact False.elim (absent ⟨v, member⟩)
  have bound := vertices.nodup.length_le_of_subset (fun v _ => all v)
  omega

theorem root_final_nonempty_member {h : V} {word : List V}
    (last : RootFinalWord h word) (nonempty : word ≠ []) : h ∈ word := by
  rcases last with empty | ⟨before, same⟩
  · exact False.elim (nonempty empty)
  · rw [same]
    exact List.mem_append_right before (List.mem_singleton.mpr rfl)

theorem root_final_tail {h p : V} {tail : List V}
    (last : RootFinalWord h (p :: tail)) : RootFinalWord h tail := by
  rcases last with empty | ⟨before, same⟩
  · cases empty
  · cases before with
    | nil =>
      have tailEmpty := (List.cons.inj same).2
      exact Or.inl tailEmpty
    | cons a before =>
      exact Or.inr ⟨before, (List.cons.inj same).2⟩

noncomputable def survivingWord (v : V) (word : List V) (avoids : v ∉ word) : List (Survivors v) :=
  word.attach.map (fun x => ⟨x.val, fun same => avoids (same ▸ x.property)⟩)

theorem surviving_word_values (v : V) (word : List V) (avoids : v ∉ word) :
    (survivingWord v word avoids).map Subtype.val = word := by
  simp [survivingWord]

theorem root_final_surviving_word {h v : V} (different : v ≠ h) (word : List V)
    (avoids : v ∉ word) (last : RootFinalWord h word) :
    ∃ old : List (Survivors v), old.map Subtype.val = word ∧
      RootFinalWord (⟨h, Ne.symm different⟩ : Survivors v) old := by
  rcases last with empty | ⟨before, same⟩
  · exact ⟨[], by simp [empty], Or.inl rfl⟩
  · have beforeAvoid : v ∉ before := by
      intro member
      exact avoids (same ▸ List.mem_append_left [h] member)
    refine ⟨survivingWord v before beforeAvoid ++ [⟨h, Ne.symm different⟩], ?_,
      Or.inr ⟨survivingWord v before beforeAvoid, rfl⟩⟩
    rw [List.map_append, surviving_word_values]
    exact same.symm

theorem restored_tree_children {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩) (parent : Survivors v) (x : V) :
    (∃ w, TreeArc (restoreTreeLeaf different tree parent) x w) ↔
      x = parent.val ∨ ∃ old : Survivors v, old.val = x ∧ ∃ w, TreeArc tree old w := by
  constructor
  · intro ⟨w, edge⟩
    by_cases removed : w = v
    · subst w
      exact Or.inl (edge.2.trans (restored_tree_parent_removed different tree parent))
    · have source : x ≠ v := fun same => restored_leaf_no_children different tree parent w (same ▸ edge)
      exact Or.inr ⟨⟨x, source⟩, rfl, ⟨w, removed⟩,
        (restored_tree_old_arc_iff different tree parent ⟨x, source⟩ ⟨w, removed⟩).mp edge⟩
  · intro children
    rcases children with same | ⟨old, same, w, edge⟩
    · exact ⟨v, different, same.trans (restored_tree_parent_removed different tree parent).symm⟩
    · have original := (restored_tree_old_arc_iff different tree parent old w).mpr edge
      exact ⟨w.val, same ▸ original⟩

/-- Every root-final word of the required length encodes an actual
rooted parent tree. The selected missing label is the same subset-based
choice used by the encoder, so this is not just a size comparison. -/
theorem rooted_parent_word_surjective (n : Nat) :
    ∀ {V : Type u} {h : V} (vertices : FiniteListing V) (size : vertices.elements.length = n)
      (word : List V), word.length = n - 1 → RootFinalWord h word →
      ∃ tree : RootedParentTree V h, rootedParentWord n vertices tree size = word := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V h vertices size word length last
    cases n with
    | zero =>
      have positive := finite_listing_positive vertices h
      omega
    | succ n =>
      cases n with
      | zero =>
        have empty : word = [] := List.length_eq_zero_iff.mp length
        exact ⟨prueferStarTree V h, (rootedParentWord.eq_2 _ _ _).trans empty.symm⟩
      | succ n =>
        have existsMissing := missing_word_vertex vertices word (by omega)
        let v := chooseNonemptyVertex (fun v => v ∉ word) existsMissing
        have avoids : v ∉ word := choose_nonempty_vertex_spec (fun v : V => v ∉ word) existsMissing
        have nonempty : word ≠ [] := by intro empty; rw [empty] at length; simp only [List.length_nil] at length; omega
        have different : v ≠ h := fun same => avoids (same ▸ root_final_nonempty_member last nonempty)
        cases word with
        | nil => exact False.elim (nonempty rfl)
        | cons p tail =>
          have parentSurvives : p ≠ v := fun same => avoids (List.mem_cons.mpr (Or.inl same.symm))
          have tailAvoid : v ∉ tail := fun member => avoids (List.mem_cons.mpr (Or.inr member))
          obtain ⟨oldWord, values, oldLast⟩ := root_final_surviving_word different tail tailAvoid (root_final_tail last)
          let labels := treeSurvivorListing vertices v
          have smallerSize : labels.elements.length = n + 1 := by
            rw [tree_survivor_listing_length, size]
            omega
          have oldLength : oldWord.length = n + 1 - 1 := by
            have equal := congrArg List.length values
            simp only [List.length_map] at equal
            simp only [List.length_cons] at length
            omega
          obtain ⟨smaller, encoded⟩ := ih (n + 1) (by omega) labels smallerSize oldWord oldLength oldLast
          let tree := restoreTreeLeaf different smaller ⟨p, parentSurvives⟩
          have support : ∀ x : V,
              x ∈ rootedParentWord (n + 2) vertices tree size ↔ x ∈ p :: tail := by
            intro x
            rw [rooted_parent_word_occurs, restored_tree_children]
            constructor
            · intro children
              rcases children with same | ⟨old, same, child⟩
              · exact List.mem_cons.mpr (Or.inl same)
              · have member := (rooted_parent_word_occurs (n + 1) labels smaller smallerSize old).mpr child
                rw [encoded] at member
                exact List.mem_cons.mpr (Or.inr (values ▸ List.mem_map.mpr ⟨old, member, same⟩))
            · intro member
              rcases List.mem_cons.mp member with same | tailMember
              · exact Or.inl same
              · have mapped : x ∈ oldWord.map Subtype.val := values.symm ▸ tailMember
                obtain ⟨old, member, same⟩ := List.mem_map.mp mapped
                rw [← encoded] at member
                exact Or.inr ⟨old, same,
                  (rooted_parent_word_occurs (n + 1) labels smaller smallerSize old).mp member⟩
          have candidates : ∀ x, PrueferLeaf tree x ↔ x ∉ p :: tail := by
            intro x
            rw [← rooted_parent_word_missing_leaf (n + 2) vertices tree size (by omega)]
            exact not_congr (support x)
          have chosen : chosenPrueferLeaf vertices tree (by omega) = v :=
            choose_nonempty_vertex_congr _ existsMissing candidates
          have step := rooted_parent_word_known_leaf n vertices tree size different
            (restored_leaf_no_children different smaller ⟨p, parentSurvives⟩) chosen
          refine ⟨tree, ?_⟩
          rw [step]
          change (restoredTreeParent different smaller ⟨p, parentSurvives⟩ v) ::
            (rootedParentWord (n + 1) labels
              (pruneTreeLeaf (restoreTreeLeaf different smaller ⟨p, parentSurvives⟩) different
                (restored_leaf_no_children different smaller ⟨p, parentSurvives⟩)) smallerSize).map Subtype.val = _
          rw [restored_tree_parent_removed, prune_restored_tree, encoded, values]

def RootedPrueferWord (vertices : FiniteListing V) (h : V) :=
  {word : List V // word.length = vertices.elements.length - 1 ∧ RootFinalWord h word}

noncomputable def encodeRootedPruefer {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    RootedPrueferWord vertices h :=
  ⟨rootedParentWord vertices.elements.length vertices tree rfl,
    rooted_parent_word_length _ vertices tree rfl, rooted_parent_word_root_final _ vertices tree rfl⟩

theorem encode_rooted_pruefer_injective {h : V} (vertices : FiniteListing V)
    (first second : RootedParentTree V h) (same : encodeRootedPruefer vertices first = encodeRootedPruefer vertices second) :
    first = second := rooted_parent_word_injective _ vertices first second rfl (congrArg Subtype.val same)

theorem encode_rooted_pruefer_surjective {h : V} (vertices : FiniteListing V) (word : RootedPrueferWord vertices h) :
    ∃ tree, encodeRootedPruefer vertices tree = word := by
  obtain ⟨tree, same⟩ := rooted_parent_word_surjective _ vertices rfl word.val word.property.1 word.property.2
  exact ⟨tree, Subtype.ext same⟩

noncomputable def decodeRootedPruefer {h : V} (vertices : FiniteListing V) (word : RootedPrueferWord vertices h) :
    RootedParentTree V h := Classical.choose (encode_rooted_pruefer_surjective vertices word)

theorem encode_decode_rooted_pruefer {h : V} (vertices : FiniteListing V) (word : RootedPrueferWord vertices h) :
    encodeRootedPruefer vertices (decodeRootedPruefer vertices word) = word :=
  Classical.choose_spec (encode_rooted_pruefer_surjective vertices word)

theorem decode_encode_rooted_pruefer {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    decodeRootedPruefer vertices (encodeRootedPruefer vertices tree) = tree :=
  encode_rooted_pruefer_injective vertices _ _ (encode_decode_rooted_pruefer vertices _)

noncomputable def rootedPrueferLabels {h : V} (vertices : FiniteListing V) :
    LabelIso (RootedParentTree V h) (RootedPrueferWord vertices h) :=
  ⟨encodeRootedPruefer vertices, decodeRootedPruefer vertices,
    decode_encode_rooted_pruefer vertices, encode_decode_rooted_pruefer vertices⟩

end ReducibleFlow.Formal

