module
public import OptionalQuotientSum
public import IndependentForestListing

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def forestRowSources {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) (a : V) : Prop :=
  ∀ leaf : {v // SelectedForestLeaf forest v}, leaf.val = a → allowed leaf

theorem forest_row_root_allowed {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) (root : ForestRoot forest) :
    forestRowSources forest allowed root.val := by
  intro leaf same
  exact False.elim (root.property (same ▸ leaf.property.1))

theorem forest_row_sources_iff (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : {v // SelectedForestLeaf forest v} → Prop)
    (graph : QuotientOptionalGraph vertices forest) :
    HitAllowed (forestLeafListing vertices forest).elements (ForestLeafRowHit graph) allowed ↔
      ∀ a b, graph.val.val a b → forestRowSources forest allowed a := by
  constructor
  · intro rows a b edge leaf same
    exact rows leaf ((forestLeafListing vertices forest).complete leaf) ⟨b, same.symm ▸ edge⟩
  · intro sources leaf _ ⟨b, edge⟩
    exact sources leaf.val b edge leaf rfl

abbrev AllowedForestLeafRows (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : {v // SelectedForestLeaf forest v} → Prop) :=
  {graph : QuotientOptionalGraph vertices forest //
    HitAllowed (forestLeafListing vertices forest).elements (ForestLeafRowHit graph) allowed}

noncomputable def leafRowSourceLabels (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    LabelIso (AllowedForestLeafRows vertices forest allowed)
      (AllowedOptionalGraph vertices forest (forestRowSources forest allowed)) where
  forward := fun graph => ⟨graph.val, (forest_row_sources_iff vertices forest allowed graph.val).mp graph.property⟩
  backward := fun graph => ⟨graph.val, (forest_row_sources_iff vertices forest allowed graph.val).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def forestReturnWeight (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) : Nat :=
  ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun root =>
    2 ^ (retainedForestBlockMass vertices mass (resolveForestOwners forest vertices)
      (forestRowSources forest allowed) root - mass root.val))).prod

noncomputable def forestQuotientMass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) : Nat :=
  unpointedHeaderMass (subtypeListing vertices (fun v => ¬ selected v))
    (fun root => 2 ^ retainedForestBlockMass vertices mass (resolveForestOwners forest vertices)
      (forestRowSources forest allowed) root - 1)

noncomputable def forestLeafMassTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) : Nat :=
  forcedParentWeight vertices (fun v => 2 ^ mass v - 1) forest *
    (forestReturnWeight vertices mass forest allowed * forestQuotientMass vertices mass forest allowed)

theorem allowed_leaf_row_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    ((allowedHitListing (quotientOptionalGraphListing vertices forest) (forestLeafListing vertices forest)
      ForestLeafRowHit allowed).elements.map (fun graph =>
        graphMassWeight vertices (fun v => 2 ^ mass v - 1)
          (expandedForest (optionalRootForest forest graph.val.val)))).sum =
      forestLeafMassTerm vertices mass forest allowed := by
  let capacity := fun v => 2 ^ mass v - 1
  have transported := weighted_sum_relabel
    (allowedHitListing (quotientOptionalGraphListing vertices forest) (forestLeafListing vertices forest)
      ForestLeafRowHit allowed)
    (allowedOptionalGraphListing vertices forest (forestRowSources forest allowed))
    (leafRowSourceLabels vertices forest allowed)
    (fun graph => graphMassWeight vertices capacity (expandedForest (optionalRootForest forest graph.val.val)))
    (fun graph => forcedParentWeight vertices capacity forest *
      graphMassWeight vertices capacity graph.val.val.val)
    (fun graph => expanded_forest_mass_weight vertices capacity (optionalRootForest forest graph.val.val))
  have factors := sum_map_mul_left_nat
    (allowedOptionalGraphListing vertices forest (forestRowSources forest allowed)).elements
    (forcedParentWeight vertices capacity forest)
    (fun graph => graphMassWeight vertices capacity graph.val.val.val)
  have optional := allowed_optional_mass_sum vertices mass forest (forestRowSources forest allowed)
    (forest_row_root_allowed forest allowed)
  exact transported.trans (factors.trans (congrArg (fun n => forcedParentWeight vertices capacity forest * n) optional))

theorem forest_leaf_mass_expansion (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) :
    ((strongOptionalForestListing vertices forest).elements.map (fun graph =>
      (graphMassWeight vertices (fun v => 2 ^ mass v - 1)
        (expandedForest (optionalRootForest forest graph.val.val)) : Int))).sum =
      ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
        AlternatingSign ((forestLeafListing vertices forest).elements.length -
          selectionSize (forestLeafListing vertices forest).elements allowed) *
          (forestLeafMassTerm vertices mass forest allowed : Int))).sum := by
  have sieve := forest_leaf_row_mass_sieve vertices (fun v => 2 ^ mass v - 1) forest
  refine sieve.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  have sum := sum_map_nat_cast
    (allowedHitListing (quotientOptionalGraphListing vertices forest)
      (forestLeafListing vertices forest) ForestLeafRowHit allowed).elements
    (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1)
      (expandedForest (optionalRootForest forest graph.val.val)))
  rw [allowed_leaf_row_mass vertices mass forest allowed] at sum
  exact congrArg (fun n => AlternatingSign ((forestLeafListing vertices forest).elements.length -
    selectionSize (forestLeafListing vertices forest).elements allowed) * n) sum

theorem strong_optional_expanded_mass (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) :
    ((strongOptionalForestListing vertices forest).elements.map (fun graph =>
      graphMassWeight vertices capacity (expandedForest (optionalRootForest forest graph.val.val)))).sum =
      forcedParentWeight vertices capacity forest *
        (((strongOptionalForestListing vertices forest).elements.map (fun graph =>
          graphMassWeight vertices capacity graph.val.val.val)).sum) := by
  have terms : ∀ graph : StrongOptionalForest vertices forest,
      graphMassWeight vertices capacity (expandedForest (optionalRootForest forest graph.val.val)) =
        forcedParentWeight vertices capacity forest * graphMassWeight vertices capacity graph.val.val.val :=
    fun graph => expanded_forest_mass_weight vertices capacity (optionalRootForest forest graph.val.val)
  rw [show ((strongOptionalForestListing vertices forest).elements.map (fun graph =>
      graphMassWeight vertices capacity (expandedForest (optionalRootForest forest graph.val.val)))).sum =
      ((strongOptionalForestListing vertices forest).elements.map (fun graph =>
        forcedParentWeight vertices capacity forest * graphMassWeight vertices capacity graph.val.val.val)).sum
      from congrArg List.sum (List.map_congr_left (fun graph _ => terms graph))]
  exact sum_map_mul_left_nat _ _ _

/-- Every proper selected-set summand is evaluated through independent
forests, the exact leaf-row sieve, and smaller actual quotient masses. -/
theorem selected_mass_forest_leaf_expansion (vertices : FiniteListing V) (mass : V → Nat)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    (selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected : Int) =
      ((parentForestListing vertices selected proper).elements.map (fun forest =>
        ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
          AlternatingSign ((forestLeafListing vertices forest).elements.length -
            selectionSize (forestLeafListing vertices forest).elements allowed) *
            (forestLeafMassTerm vertices mass forest allowed : Int))).sum)).sum := by
  have independent := selected_mass_independent_forests vertices (fun v => 2 ^ mass v - 1) selected proper
  change selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected = _ at independent
  have terms : ∀ forest : ParentForest V selected,
      forcedParentWeight vertices (fun v => 2 ^ mass v - 1) forest *
        (((strongOptionalForestListing vertices forest).elements.map (fun graph =>
          graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val)).sum) =
      ((strongOptionalForestListing vertices forest).elements.map (fun graph =>
        graphMassWeight vertices (fun v => 2 ^ mass v - 1)
          (expandedForest (optionalRootForest forest graph.val.val)))).sum :=
    fun forest => (strong_optional_expanded_mass vertices (fun v => 2 ^ mass v - 1) forest).symm
  have original : selectedPredecessorMass vertices (fun v => 2 ^ mass v - 1) selected =
      ((parentForestListing vertices selected proper).elements.map (fun forest =>
        ((strongOptionalForestListing vertices forest).elements.map (fun graph =>
          graphMassWeight vertices (fun v => 2 ^ mass v - 1)
            (expandedForest (optionalRootForest forest graph.val.val)))).sum)).sum :=
    independent.trans (congrArg List.sum (List.map_congr_left (fun forest _ => terms forest)))
  rw [original, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  exact (sum_map_nat_cast _ _).symm.trans (forest_leaf_mass_expansion vertices mass forest)

end ReducibleFlow.Formal

