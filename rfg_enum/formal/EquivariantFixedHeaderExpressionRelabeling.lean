module
public import EquivariantFixedHeaderInventoryFormula
public import EquivariantMarkedInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V W : Type u}

theorem invariant_predicate_orbit_size_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex) :
    InvariantPredicateOrbitSize source first left = InvariantPredicateOrbitSize target second right :=
  equivariant_marked_orbit_selection_relabel source target labels first second commutes left right marks

theorem permutation_orbit_listing_length_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex)) :
    (quotientListing source (permutationOrbitSetoid first)).elements.length =
      (quotientListing target (permutationOrbitSetoid second)).elements.length := by
  let sourceOrbits := quotientListing source (permutationOrbitSetoid first)
  let targetOrbits := quotientListing target (permutationOrbitSetoid second)
  let orbitLabels := permutationOrbitRelabelLabels labels first second commutes
  have counted := cardinality_bijection ⟨sourceOrbits⟩ ⟨targetOrbits⟩ orbitLabels.forward orbitLabels.backward
    orbitLabels.left_inverse orbitLabels.right_inverse
  rw [cardinality_from_listing _ sourceOrbits, cardinality_from_listing _ targetOrbits] at counted
  exact counted

theorem equivariant_unmarked_return_choices_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex) :
    EquivariantUnmarkedReturnChoices source first left = EquivariantUnmarkedReturnChoices target second right := by
  unfold EquivariantUnmarkedReturnChoices
  rw [permutation_orbit_listing_length_relabel source target labels first second commutes,
    invariant_predicate_orbit_size_relabel source target labels first second commutes left right marks]

theorem equivariant_marked_return_core_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex) :
    EquivariantMarkedReturnCoreNumber source first left = EquivariantMarkedReturnCoreNumber target second right := by
  rw [equivariant_marked_return_core_inventory_sum source first left,
    equivariant_marked_return_core_inventory_sum target second right]
  apply weighted_sum_relabel_integer
    (equivariantMarkedPartitionInventorySupportListing source first left)
    (equivariantMarkedPartitionInventorySupportListing target second right)
    (equivariantMarkedInventorySupportRelabelLabels source target labels first second commutes left right marks)
  intro inventory
  exact equivariant_marked_reachable_inventory_number_relabel unitListing sourceRootPoolPermutation
    source target labels first second commutes left right marks inventory.val

/-- The whole fixed-header marked-inventory expression is conjugacy
invariant because both its actual signed cores and its free-cycle
return factors transport, not because profile invariance is assumed. -/
theorem equivariant_fixed_header_inventory_expression_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex)) :
    EquivariantFixedHeaderMarkedInventoryExpression source first =
      EquivariantFixedHeaderMarkedInventoryExpression target second := by
  rw [← equivariant_marked_support_inventory_expression source first,
    ← equivariant_marked_support_inventory_expression target second]
  let selections := invariantPredicateRelabelLabels labels first second commutes
  apply weighted_sum_relabel_integer (invariantPredicateListing source first)
    (invariantPredicateListing target second) selections
  intro selected
  have marks : ∀ vertex, (selections.forward selected).val (labels.forward vertex) ↔ selected.val vertex := by
    intro vertex
    change selected.val (labels.backward (labels.forward vertex)) ↔ selected.val vertex
    rw [labels.left_inverse]
  rw [equivariant_marked_return_core_number_relabel source target labels first second commutes
    selected (selections.forward selected) marks,
    equivariant_unmarked_return_choices_relabel source target labels first second commutes
      selected (selections.forward selected) marks]

end ReducibleFlow.Formal

