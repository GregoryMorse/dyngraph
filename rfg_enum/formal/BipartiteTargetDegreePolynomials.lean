module
public import SourceLinearDegreePolynomials

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {T : Type w}

open Classical

/-- Degrees in the transposed, physical direction: column t is a
child vertex emitting arcs into the parent-level source slots. -/
noncomputable def bipartiteTargetDegree (rows : FiniteListing R) (edges : R → T → Prop) : T → Nat :=
  fun t => selectionSize rows.elements (fun r => edges r t)

noncomputable def targetColumnChoiceDegree (rows : FiniteListing R) (t : T) (chosen : R → Prop) : T → Nat :=
  fun other => if other = t then selectionSize rows.elements chosen else 0

noncomputable def requiredTargetColumnPolynomial (rows : FiniteListing R) (t : T) (needed : Prop) :
    DegreePolynomial T :=
  degreeFamilyPolynomial (requiredColumnChoiceListing rows needed).elements
    (fun chosen => targetColumnChoiceDegree rows t chosen.val)

noncomputable def bipartiteRequiredTargetPolynomial (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) : DegreePolynomial T :=
  degreeFamilyPolynomial (requiredColumnsListing rows targets required).elements
    (fun graph => bipartiteTargetDegree rows graph.val)

theorem bipartite_target_column_degree_sum (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (choices : RequiredColumnChoices R T required) :
    (fun other => (targets.elements.map (fun t => targetColumnChoiceDegree rows t (choices t).val other)).sum) =
      bipartiteTargetDegree rows (requiredColumnChoicesToMatrix required choices).val := by
  funext other
  have factors : (fun t => targetColumnChoiceDegree rows t (choices t).val other) =
      (fun t => if t = other then selectionSize rows.elements (choices other).val else 0) := by
    funext t
    by_cases same : t = other
    · subst t; simp [targetColumnChoiceDegree]
    · simp [targetColumnChoiceDegree, same, Ne.symm same]
  rw [factors, sum_map_single_weight targets.nodup other (targets.complete other)]
  rfl

theorem bipartite_target_column_product_expansion (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) :
    degreePolynomialProduct (targets.elements.map
      (fun t => requiredTargetColumnPolynomial rows t (required t))) =
      degreeFamilyPolynomial (requiredColumnChoicesListing rows targets required).elements
        (fun choices => bipartiteTargetDegree rows (requiredColumnChoicesToMatrix required choices).val) := by
  have expansion := degree_polynomial_product_general_pi targets
    (fun t => requiredColumnChoiceListing rows (required t))
    (fun t chosen => targetColumnChoiceDegree rows t chosen.val) (fun _ _ => (1 : Int))
  change degreePolynomialProduct (targets.elements.map
    (fun t => requiredTargetColumnPolynomial rows t (required t))) = _ at expansion
  refine expansion.trans ?_
  unfold degreeSignedFamilyPolynomial degreeFamilyPolynomial
  apply List.map_congr_left
  intro choices _
  apply Prod.ext
  · exact bipartite_target_column_degree_sum rows targets required choices
  · exact bipartite_integer_product_ones targets.elements

theorem bipartite_required_target_polynomial_product (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (bipartiteRequiredTargetPolynomial rows targets required) degree =
      degreePolynomialCoefficient (degreePolynomialProduct (targets.elements.map
        (fun t => requiredTargetColumnPolynomial rows t (required t)))) degree := by
  rw [bipartite_target_column_product_expansion, bipartiteRequiredTargetPolynomial,
    degree_family_polynomial_coefficient, degree_family_polynomial_coefficient]
  apply weighted_sum_relabel_integer _ _ (requiredColumnChoicesLabels required) _ _
  intro graph
  rfl

theorem bipartite_target_product_coefficient_count (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (degreePolynomialProduct (targets.elements.map
      (fun t => requiredTargetColumnPolynomial rows t (required t)))) degree =
      (finiteCardinality ⟨subtypeListing (requiredColumnsListing rows targets required)
        (fun graph => bipartiteTargetDegree rows graph.val = degree)⟩ : Int) := by
  rw [← bipartite_required_target_polynomial_product, bipartiteRequiredTargetPolynomial,
    degree_family_polynomial_coefficient_count]

end ReducibleFlow.Formal

