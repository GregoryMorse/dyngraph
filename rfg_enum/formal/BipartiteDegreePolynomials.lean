module
public import FiniteDegreePolynomials

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}

open Classical

noncomputable def bipartiteRequiredDegreePolynomial (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) : DegreePolynomial R :=
  degreeFamilyPolynomial (requiredColumnsListing rows targets required).elements
    (fun graph => bipartiteOutDegree targets graph.val)

noncomputable def bipartiteAllowedDegreePolynomial (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) (selected : R → Prop) : DegreePolynomial R :=
  degreeFamilyPolynomial
    (allowedHitListing (requiredColumnsListing rows targets required) rows RowHit selected).elements
    (fun graph => bipartiteOutDegree targets graph.val.val)

noncomputable def bipartiteCoverageDegreePolynomial (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) : DegreePolynomial R :=
  degreeFamilyPolynomial
    (fullHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget)
      rows RowHit).elements
    (fun graph => bipartiteOutDegree (sumListing free mandatory) graph.val.val)

noncomputable def bipartiteSourceSievePolynomial (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) : DegreePolynomial R :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (bipartiteAllowedDegreePolynomial rows (sumListing free mandatory) MandatoryTarget selected)))

theorem bipartite_coverage_polynomial_coefficient_count (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient (bipartiteCoverageDegreePolynomial rows free mandatory) degree =
      (BipartiteCoverageDegreeCount rows free mandatory degree : Int) := by
  rw [bipartiteCoverageDegreePolynomial, degree_family_polynomial_coefficient]
  have flags : (fun graph : {graph : RequiredColumns R (Sum F M) MandatoryTarget //
      AllHit rows.elements (RowHit graph)} =>
      if bipartiteOutDegree (sumListing free mandatory) graph.val.val = degree then (1 : Int) else 0) =
      (fun graph => if ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val.val r = degree r
        then (1 : Int) else 0) := by
    funext graph
    have same : (bipartiteOutDegree (sumListing free mandatory) graph.val.val = degree) ↔
        ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val.val r = degree r :=
      ⟨fun equal r => congrFun equal r, fun equal => funext equal⟩
    simp only [same]
  rw [flags]
  exact bipartite_coverage_degree_indicator_count rows free mandatory degree

theorem bipartite_source_sieve_polynomial_coefficient (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient (bipartiteSourceSievePolynomial rows free mandatory) degree =
      degreePolynomialCoefficient (bipartiteCoverageDegreePolynomial rows free mandatory) degree := by
  rw [bipartiteSourceSievePolynomial, degree_polynomial_coefficient_sum, List.map_map]
  simp only [Function.comp_def, degree_polynomial_coefficient_scale,
    bipartiteAllowedDegreePolynomial, degree_family_polynomial_coefficient]
  rw [bipartite_coverage_polynomial_coefficient_count, bipartite_coverage_degree_source_sieve]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun count => AlternatingSign
    (rows.elements.length - selectionSize rows.elements selected) * count)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have same : (bipartiteOutDegree (sumListing free mandatory) graph.val.val = degree) ↔
      ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val.val r = degree r :=
    ⟨fun equal r => congrFun equal r, fun equal => funext equal⟩
  simp only [same]

theorem bipartite_source_sieve_polynomial_count (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient (bipartiteSourceSievePolynomial rows free mandatory) degree =
      (BipartiteCoverageDegreeCount rows free mandatory degree : Int) := by
  rw [bipartite_source_sieve_polynomial_coefficient, bipartite_coverage_polynomial_coefficient_count]

theorem bipartite_source_sieve_polynomial_above_bound (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) (r : R)
    (large : (sumListing free mandatory).elements.length < degree r) :
    degreePolynomialCoefficient (bipartiteSourceSievePolynomial rows free mandatory) degree = 0 := by
  rw [bipartite_source_sieve_polynomial_count,
    bipartite_coverage_degree_above_bound rows free mandatory degree r large]
  rfl

end ReducibleFlow.Formal

