module
public import ForestRetainedAssignments
public import ForestMassBounds

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u}

theorem weighted_sigma_sum_integer {A : Type u} {B : A → Type w}
    (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) (weight : Sigma B → Int) :
    ((sigmaListing first second).elements.map weight).sum =
      (first.elements.map (fun a => ((second a).elements.map (fun b => weight ⟨a, b⟩)).sum)).sum := by
  change ((listSigma first.elements (fun a => (second a).elements)).map weight).sum = _
  induction first.elements with
  | nil => rfl
  | cons a labels ih =>
    change (((second a).elements.map (fun b => Sigma.mk a b) ++
      listSigma labels (fun a => (second a).elements)).map weight).sum = _
    simp only [List.map_append, List.sum_append, List.map_map, ih, List.map_cons, List.sum_cons]
    rfl

abbrev RootRetainedSet (V : Type u) (selected : V → Prop) :=
  {allowed : V → Prop // ∀ v, ¬ selected v → allowed v}

abbrev ForestRetainedChoices (V : Type u) (selected : V → Prop) :=
  Sigma (fun forest : ParentForest V selected => ForestRetainedSet forest)

abbrev RetainedForestRows (V : Type u) (selected : V → Prop) :=
  Sigma (fun allowed : RootRetainedSet V selected => RetainedParentForest V selected allowed.val)

def swapForestRetained {selected : V → Prop} (choices : ForestRetainedChoices V selected) :
    RetainedForestRows V selected :=
  let valid := (excluded_vertices_leaves_iff choices.fst).mp choices.snd.property
  ⟨⟨choices.snd.val, valid.1⟩, ⟨choices.fst, valid.2⟩⟩

def swapRetainedForest {selected : V → Prop} (rows : RetainedForestRows V selected) :
    ForestRetainedChoices V selected :=
  ⟨rows.snd.val, ⟨rows.fst.val,
    (excluded_vertices_leaves_iff rows.snd.val).mpr ⟨rows.fst.property, rows.snd.property⟩⟩⟩

theorem forest_retained_swap_inverse {selected : V → Prop} (choices : ForestRetainedChoices V selected) :
    swapRetainedForest (swapForestRetained choices) = choices := by
  rcases choices with ⟨forest, ⟨allowed, property⟩⟩
  rfl

theorem retained_forest_swap_inverse {selected : V → Prop} (rows : RetainedForestRows V selected) :
    swapForestRetained (swapRetainedForest rows) = rows := by
  rcases rows with ⟨⟨allowed, roots⟩, ⟨forest, sources⟩⟩
  rfl

def forestRetainedSwapLabels (V : Type u) (selected : V → Prop) :
    LabelIso (ForestRetainedChoices V selected) (RetainedForestRows V selected) :=
  ⟨swapForestRetained, swapRetainedForest, forest_retained_swap_inverse, retained_forest_swap_inverse⟩

noncomputable def forestRetainedSetListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) : FiniteListing (ForestRetainedSet forest) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

noncomputable def rootRetainedSetListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (RootRetainedSet V selected) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

noncomputable def forestRetainedChoicesListing (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (ForestRetainedChoices V selected) :=
  sigmaListing (parentForestListing vertices selected proper) (forestRetainedSetListing vertices)

noncomputable def retainedForestRowsListing (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (RetainedForestRows V selected) :=
  sigmaListing (rootRetainedSetListing vertices selected)
    (fun allowed => retainedParentForestListing vertices selected allowed.val proper)

def excludedLeafLabels {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    LabelIso {leaf : {v // SelectedForestLeaf forest v} // ¬ allowed leaf}
      {v : V // ¬ forestRowSources forest allowed v} where
  forward := fun leaf => ⟨leaf.val.val, fun retained => leaf.property (retained leaf.val rfl)⟩
  backward := fun v => by
    let chosenLeaf : {v // SelectedForestLeaf forest v} :=
      ⟨v.val, (leafRowsRetainedSet forest allowed).property v.val v.property⟩
    refine ⟨chosenLeaf, ?_⟩
    intro retained
    exact v.property (fun leaf same => (Subtype.ext same : leaf = chosenLeaf) ▸ retained)
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem forest_leaf_sign_count (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    (forestLeafListing vertices forest).elements.length -
        selectionSize (forestLeafListing vertices forest).elements allowed =
      vertices.elements.length - selectionSize vertices.elements (forestRowSources forest allowed) := by
  have same := bijection_listing_length
    (subtypeListing (forestLeafListing vertices forest) (fun leaf => ¬ allowed leaf))
    (subtypeListing vertices (fun v => ¬ forestRowSources forest allowed v))
    (excludedLeafLabels forest allowed).forward (excludedLeafLabels forest allowed).backward
    (excludedLeafLabels forest allowed).left_inverse (excludedLeafLabels forest allowed).right_inverse
  have leaves := forest_root_count_split (forestLeafListing vertices forest) allowed
  have retained := forest_root_count_split vertices (forestRowSources forest allowed)
  rw [selection_size_listing] at leaves retained
  omega

theorem leaf_rows_retained_signed_sum (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (weight : (V → Prop) → Int) :
    ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
      AlternatingSign ((forestLeafListing vertices forest).elements.length -
        selectionSize (forestLeafListing vertices forest).elements allowed) *
        weight (forestRowSources forest allowed))).sum =
      ((forestRetainedSetListing vertices forest).elements.map (fun allowed =>
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
          weight allowed.val)).sum := by
  let leafListing := forestLeafListing vertices forest
  let predicates := predicateListing leafListing.elements leafListing.complete
  have independent : predicates.elements = predicateCandidates leafListing.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup leafListing.nodup)
  have transported := weighted_sum_relabel_integer predicates (forestRetainedSetListing vertices forest)
    (forestRetainedSetLabels forest)
    (fun allowed => AlternatingSign (leafListing.elements.length - selectionSize leafListing.elements allowed) *
      weight (forestRowSources forest allowed))
    (fun allowed => AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
      weight allowed.val)
    (fun allowed => congrArg (fun count => AlternatingSign count * weight (forestRowSources forest allowed))
      (forest_leaf_sign_count vertices forest allowed))
  rw [independent] at transported
  exact transported

theorem forest_retained_sum_swap (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) (weight : ParentForest V selected → (V → Prop) → Int) :
    ((parentForestListing vertices selected proper).elements.map (fun forest =>
      ((forestRetainedSetListing vertices forest).elements.map (fun allowed => weight forest allowed.val)).sum)).sum =
      ((rootRetainedSetListing vertices selected).elements.map (fun allowed =>
        ((retainedParentForestListing vertices selected allowed.val proper).elements.map
          (fun forest => weight forest.val allowed.val)).sum)).sum := by
  have source := weighted_sigma_sum_integer (parentForestListing vertices selected proper)
    (forestRetainedSetListing vertices) (fun choices : ForestRetainedChoices V selected => weight choices.fst choices.snd.val)
  have target := weighted_sigma_sum_integer (rootRetainedSetListing vertices selected)
    (fun allowed => retainedParentForestListing vertices selected allowed.val proper)
    (fun rows : RetainedForestRows V selected => weight rows.snd.val rows.fst.val)
  have transported := weighted_sum_relabel_integer (forestRetainedChoicesListing vertices selected proper)
    (retainedForestRowsListing vertices selected proper) (forestRetainedSwapLabels V selected)
    (fun choices => weight choices.fst choices.snd.val) (fun rows => weight rows.snd.val rows.fst.val) (fun _ => rfl)
  exact source.symm.trans (transported.trans target)

noncomputable def retainedForestMassTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (allowed : V → Prop) : Nat :=
  let owners := resolveForestOwners forest vertices
  let roots := subtypeListing vertices (fun v => ¬ selected v)
  forcedParentWeight vertices (fun v => 2 ^ mass v - 1) forest *
    ((roots.elements.map (fun root =>
      2 ^ (retainedForestBlockMass vertices mass owners allowed root - mass root.val))).prod *
      unpointedHeaderMass roots (fun root => 2 ^ retainedForestBlockMass vertices mass owners allowed root - 1))

/-- Reindex the leaf-row sieve by full retained vertex sets. The inner
family now consists of independent forests with forbidden parent labels,
so its tree factor can be evaluated block by block. -/
theorem selected_mass_retained_forest_sieve (vertices : FiniteListing V) (mass : V → Nat)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected : Int) =
      ((rootRetainedSetListing vertices selected).elements.map (fun allowed =>
        ((retainedParentForestListing vertices selected allowed.val proper).elements.map (fun forest =>
          AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
            (retainedForestMassTerm vertices mass forest.val allowed.val : Int))).sum)).sum := by
  rw [selected_mass_forest_leaf_expansion vertices mass selected proper]
  have rows : ∀ forest : ParentForest V selected,
      ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
        AlternatingSign ((forestLeafListing vertices forest).elements.length -
          selectionSize (forestLeafListing vertices forest).elements allowed) *
          (forestLeafMassTerm vertices mass forest allowed : Int))).sum =
      ((forestRetainedSetListing vertices forest).elements.map (fun allowed =>
        AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
          (retainedForestMassTerm vertices mass forest allowed.val : Int))).sum :=
    fun forest => leaf_rows_retained_signed_sum vertices forest
      (fun allowed => (retainedForestMassTerm vertices mass forest allowed : Int))
  have reindexed := congrArg List.sum (List.map_congr_left (l := (parentForestListing vertices selected proper).elements)
    (fun forest _ => rows forest))
  exact reindexed.trans (forest_retained_sum_swap vertices selected proper (fun forest allowed =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (retainedForestMassTerm vertices mass forest allowed : Int)))

end ReducibleFlow.Formal

