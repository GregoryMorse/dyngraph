module
public import TargetColumnBinomialCoefficients
public import LevelExitChainDegrees

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {T : Type w}

open Classical

theorem bipartite_allowed_rows_target_degree (rows : FiniteListing R) (required : T → Prop)
    (selected : R → Prop)
    (graph : {edges : RequiredColumns R T required // HitAllowed rows.elements (RowHit edges) selected}) :
    bipartiteTargetDegree rows graph.val.val =
      bipartiteTargetDegree (subtypeListing rows selected) (restrictAllowedRows rows selected graph).val := by
  funext t
  exact (contained_selection_size rows (fun r edge =>
    graph.property r (rows.complete r) ⟨t, edge⟩)).symm

theorem bipartite_allowed_target_degree_indicator (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (selected : R → Prop) (degree : T → Nat) :
    ((allowedHitListing (requiredColumnsListing rows targets required) rows RowHit selected).elements.map
      (fun graph => if bipartiteTargetDegree rows graph.val.val = degree then (1 : Int) else 0)).sum =
      degreePolynomialCoefficient (bipartiteRequiredTargetPolynomial (subtypeListing rows selected) targets required) degree := by
  rw [bipartiteRequiredTargetPolynomial, degree_family_polynomial_coefficient]
  apply weighted_sum_relabel_integer _ _ (bipartiteAllowedRowsLabels rows required selected) _ _
  intro graph
  rw [bipartite_allowed_rows_target_degree]
  rfl

/-- The target-degree lift polynomial is the transpose of the displayed
source-degree lift. Its coordinates are the actual exiting child vertices. -/
noncomputable def refinedExitLiftPolynomial (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : DegreePolynomial T :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialProduct (targets.elements.map
        (fun t => requiredTargetColumnPolynomial (subtypeListing rows selected) t (required t))))))

theorem refined_exit_lift_polynomial_matrix_count (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree =
      (finiteCardinality ⟨subtypeListing
        (fullHitListing (requiredColumnsListing rows targets required) rows RowHit)
        (fun graph => bipartiteTargetDegree rows graph.val.val = degree)⟩ : Int) := by
  rw [refinedExitLiftPolynomial, degree_polynomial_coefficient_sum, List.map_map]
  have actual := weighted_allowed_subset_sieve (requiredColumnsListing rows targets required) rows RowHit
    (fun graph => if bipartiteTargetDegree rows graph.val = degree then (1 : Int) else 0)
  rw [finite_listing_indicator_count_integer] at actual
  refine Eq.trans ?_ actual.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  simp only [Function.comp_def, degree_polynomial_coefficient_scale]
  rw [← bipartite_required_target_polynomial_product, ← bipartite_allowed_target_degree_indicator]

/-- Literal exit arcs run from child vertices to parent target slots.
Each parent slot is hit; a settled child must emit at least one arc,
while a pass-through child may emit none. -/
abbrev ExitLiftEdges (R : Type u) (T : Type w) (required : T → Prop) :=
  {edges : T → R → Prop // (∀ r, ∃ t, edges t r) ∧ (∀ t, required t → ∃ r, edges t r)}

noncomputable def exitLiftEdgesListing (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : FiniteListing (ExitLiftEdges R T required) :=
  subtypeListing (matrixListing targets rows) _

def exitLiftMatrixLabels (rows : FiniteListing R) (required : T → Prop) :
    LabelIso (ExitLiftEdges R T required)
      {graph : RequiredColumns R T required // AllHit rows.elements (RowHit graph)} where
  forward := fun edges => ⟨⟨fun r t => edges.val t r, edges.property.2⟩,
    fun r _ => edges.property.1 r⟩
  backward := fun graph => ⟨fun t r => graph.val.val r t,
    (fun r => graph.property r (rows.complete r)), graph.val.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def exitLiftDegreePolynomial (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : DegreePolynomial T :=
  degreeFamilyPolynomial (exitLiftEdgesListing rows targets required).elements
    (fun edges => bipartiteOutDegree rows edges.val)

theorem refined_exit_lift_polynomial_actual_coefficient (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree =
      degreePolynomialCoefficient (exitLiftDegreePolynomial rows targets required) degree := by
  rw [refined_exit_lift_polynomial_matrix_count, exitLiftDegreePolynomial,
    degree_family_polynomial_coefficient]
  have matrix := finite_listing_indicator_count_integer
    (fullHitListing (requiredColumnsListing rows targets required) rows RowHit)
    (fun graph => bipartiteTargetDegree rows graph.val.val = degree)
  rw [← matrix]
  exact (weighted_sum_relabel_integer _ _ (exitLiftMatrixLabels rows required) _ _ (fun _ => rfl)).symm

theorem refined_exit_lift_polynomial_degree_count (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree =
      (finiteCardinality ⟨subtypeListing (exitLiftEdgesListing rows targets required)
        (fun edges => bipartiteOutDegree rows edges.val = degree)⟩ : Int) := by
  rw [refined_exit_lift_polynomial_actual_coefficient, exitLiftDegreePolynomial,
    degree_family_polynomial_coefficient_count]

theorem refined_exit_lift_polynomial_nonnegative (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (degree : T → Nat) :
    0 ≤ degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree := by
  rw [refined_exit_lift_polynomial_degree_count]
  exact Int.natCast_nonneg _

def exitLiftAddBase (base : T → Nat) (increments : T → Nat) : T → Nat :=
  fun t => base t + increments t

theorem exit_lift_add_base_injective (base : T → Nat) (first second : T → Nat)
    (same : exitLiftAddBase base first = exitLiftAddBase base second) : first = second := by
  funext t
  have key := congrFun same t
  exact Nat.add_left_cancel key

theorem refined_exit_lift_core_degree_count (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (base degree : T → Nat) :
    degreePolynomialCoefficient
      (degreePolynomialMapProfile (exitLiftAddBase base) (refinedExitLiftPolynomial rows targets required)) degree =
      (finiteCardinality ⟨subtypeListing (exitLiftEdgesListing rows targets required)
        (fun edges => exitLiftAddBase base (bipartiteOutDegree rows edges.val) = degree)⟩ : Int) := by
  have same := degree_polynomial_map_profile_coefficient_congr (exitLiftAddBase base)
    (exit_lift_add_base_injective base) (refinedExitLiftPolynomial rows targets required)
    (exitLiftDegreePolynomial rows targets required)
    (refined_exit_lift_polynomial_actual_coefficient rows targets required) degree
  refine same.trans ?_
  rw [exitLiftDegreePolynomial, degree_polynomial_map_profile_family,
    degree_family_polynomial_coefficient_count]

end ReducibleFlow.Formal

