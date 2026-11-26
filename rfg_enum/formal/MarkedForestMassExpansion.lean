module
public import MarkedOptionalQuotientSum
public import MarkedIndependentForests
public import ForestMassExpansion
public import ForestMassBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem marked_forest_row_sources_iff (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest)
    (allowed : {v // SelectedForestLeaf forest v} → Prop)
    (graph : MarkedQuotientOptionalGraph vertices forest a b) :
    HitAllowed (forestLeafListing vertices forest).elements (MarkedForestLeafRowHit graph) allowed ↔
      ∀ x y, graph.val.val x y → forestRowSources forest allowed x := by
  constructor
  · intro rows x y edge leaf same
    exact rows leaf ((forestLeafListing vertices forest).complete leaf) ⟨y, same.symm ▸ edge⟩
  · intro sources leaf _ ⟨y, edge⟩
    exact sources leaf.val y edge leaf rfl

noncomputable def markedLeafRowSourceLabels (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    LabelIso {graph : MarkedQuotientOptionalGraph vertices forest a b //
      HitAllowed (forestLeafListing vertices forest).elements (MarkedForestLeafRowHit graph) allowed}
      (MarkedAllowedOptionalGraph vertices forest a b (forestRowSources forest allowed)) where
  forward := fun graph => ⟨graph.val, (marked_forest_row_sources_iff vertices forest a b allowed graph.val).mp graph.property⟩
  backward := fun graph => ⟨graph.val, (marked_forest_row_sources_iff vertices forest a b allowed graph.val).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def markedForestQuotientMass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) : Nat :=
  twoHeaderGraphMass (subtypeListing vertices (fun v => ¬ selected v))
    (fun root => 2 ^ retainedForestBlockMass vertices mass (resolveForestOwners forest vertices)
      (forestRowSources forest allowed) root - 1) a b

noncomputable def markedForestLeafMassTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) : Nat :=
  forcedParentWeight vertices (fun v => 2 ^ mass v - 1) forest *
    (forestReturnWeight vertices mass forest allowed * markedForestQuotientMass vertices mass forest a b allowed)

theorem marked_allowed_leaf_row_optional_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    ((allowedHitListing (markedQuotientOptionalGraphListing vertices forest a b)
      (forestLeafListing vertices forest) MarkedForestLeafRowHit allowed).elements.map
      (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val)).sum =
      forestReturnWeight vertices mass forest allowed * markedForestQuotientMass vertices mass forest a b allowed := by
  have transported := weighted_sum_relabel
    (allowedHitListing (markedQuotientOptionalGraphListing vertices forest a b)
      (forestLeafListing vertices forest) MarkedForestLeafRowHit allowed)
    (markedAllowedOptionalGraphListing vertices forest a b (forestRowSources forest allowed))
    (markedLeafRowSourceLabels vertices forest a b allowed)
    (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val)
    (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val) (fun _ => rfl)
  exact transported.trans (marked_allowed_optional_mass_sum vertices mass forest a b
    (forestRowSources forest allowed) (forest_row_root_allowed forest allowed))

theorem marked_forest_leaf_mass_expansion (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest) :
    (forcedParentWeight vertices (fun v => 2 ^ mass v - 1) forest *
      (((markedStrongOptionalForestListing vertices forest a b).elements.map
        (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val)).sum) : Nat) =
      ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
        AlternatingSign ((forestLeafListing vertices forest).elements.length -
          selectionSize (forestLeafListing vertices forest).elements allowed) *
          (markedForestLeafMassTerm vertices mass forest a b allowed : Int))).sum := by
  let factor := forcedParentWeight vertices (fun v => 2 ^ mass v - 1) forest
  have sieve := marked_forest_leaf_row_mass_sieve vertices (fun v => 2 ^ mass v - 1) forest a b
  have scaled := congrArg (fun value : Int => (factor : Int) * value) sieve
  rw [sum_map_nat_cast, ← Int.natCast_mul, ← sum_map_mul_left_integer] at scaled
  refine scaled.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  rw [sum_map_nat_cast, marked_allowed_leaf_row_optional_mass]
  change (factor : Int) * (AlternatingSign _ * (_ : Nat)) = _
  rw [Int.mul_left_comm, ← Int.natCast_mul]
  rfl

/-- The actual selected intersection is evaluated as independent
predecessor forests, leaf-row exclusions, return choices and smaller
two-header quotient masses. No terminal or recurrence value is assumed. -/
theorem selected_two_header_mass_forest_leaf_expansion (vertices : FiniteListing V) (mass : V → Nat)
    (selected : V → Prop) (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    (((selectedTwoHeaderGraphListing vertices selected a b).elements.map
      (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val)).sum : Int) =
      ((parentForestListing vertices selected ⟨a, unselectedA⟩).elements.map (fun forest =>
        ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
          AlternatingSign ((forestLeafListing vertices forest).elements.length -
            selectionSize (forestLeafListing vertices forest).elements allowed) *
            (markedForestLeafMassTerm vertices mass forest ⟨a, unselectedA⟩ ⟨b, unselectedB⟩ allowed : Int))).sum)).sum := by
  rw [selected_two_header_mass_independent_forests vertices _ selected a b unselectedA unselectedB,
    ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  exact marked_forest_leaf_mass_expansion vertices mass forest ⟨a, unselectedA⟩ ⟨b, unselectedB⟩

theorem marked_quotient_mass_positive (vertices : FiniteListing V) (mass : V → Nat)
    (positive : ∀ v, 0 < mass v) {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) (root : ForestRoot forest) :
    0 < retainedForestBlockMass vertices mass (resolveForestOwners forest vertices)
      (forestRowSources forest allowed) root :=
  retained_block_mass_positive vertices mass positive _ _ root (forest_row_root_allowed forest allowed root)

theorem marked_quotient_mass_total_bound (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    ((subtypeListing vertices (fun v => ¬ selected v)).elements.map
      (retainedForestBlockMass vertices mass (resolveForestOwners forest vertices)
        (forestRowSources forest allowed))).sum ≤ (vertices.elements.map mass).sum :=
  retained_forest_mass_bounded vertices mass _ _

end ReducibleFlow.Formal

