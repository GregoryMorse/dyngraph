module
public import DegreePolynomialProfileMaps

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}

open Classical

noncomputable def allowedSourceDegreeExtend (selected : R → Prop)
    (profile : {r // selected r} → Nat) : R → Nat :=
  fun r => if member : selected r then profile ⟨r, member⟩ else 0

theorem allowed_source_degree_extend_injective (selected : R → Prop)
    (first second : {r // selected r} → Nat)
    (same : allowedSourceDegreeExtend selected first = allowedSourceDegreeExtend selected second) :
    first = second := by
  funext r
  have atRow := congrFun same r.val
  simpa only [allowedSourceDegreeExtend, dif_pos r.property] using atRow

theorem allowed_source_degree_extend_zero (selected : R → Prop) :
    allowedSourceDegreeExtend selected (fun _ => 0) = fun _ => 0 := by
  funext r
  by_cases member : selected r <;> simp [allowedSourceDegreeExtend, member]

theorem allowed_source_degree_extend_add (selected : R → Prop)
    (first second : {r // selected r} → Nat) :
    allowedSourceDegreeExtend selected (fun r => first r + second r) =
      fun r => allowedSourceDegreeExtend selected first r + allowedSourceDegreeExtend selected second r := by
  funext r
  by_cases member : selected r <;> simp [allowedSourceDegreeExtend, member]

theorem bipartite_allowed_rows_degree_extend (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (selected : R → Prop)
    (edges : {edges : RequiredColumns R T required // HitAllowed rows.elements (RowHit edges) selected}) :
    bipartiteOutDegree targets edges.val.val =
      allowedSourceDegreeExtend selected (bipartiteOutDegree targets (restrictAllowedRows rows selected edges).val) := by
  funext r
  by_cases member : selected r
  · rw [allowedSourceDegreeExtend, dif_pos member]
    rfl
  · rw [allowedSourceDegreeExtend, dif_neg member]
    have absent : ∀ t, ¬ edges.val.val r t :=
      fun t edge => member (edges.property r (rows.complete r) ⟨t, edge⟩)
    simp [bipartiteOutDegree, selectionSize, absent]

theorem bipartite_allowed_polynomial_restrict_coefficient (rows : FiniteListing R)
    (targets : FiniteListing T) (required : T → Prop) (selected : R → Prop) (degree : R → Nat) :
    degreePolynomialCoefficient (bipartiteAllowedDegreePolynomial rows targets required selected) degree =
      degreePolynomialCoefficient (degreePolynomialMapProfile (allowedSourceDegreeExtend selected)
        (bipartiteRequiredDegreePolynomial (subtypeListing rows selected) targets required)) degree := by
  rw [bipartiteAllowedDegreePolynomial, bipartiteRequiredDegreePolynomial,
    degree_polynomial_map_profile_family, degree_family_polynomial_coefficient,
    degree_family_polynomial_coefficient]
  apply weighted_sum_relabel_integer _ _ (bipartiteAllowedRowsLabels rows required selected) _ _
  intro edges
  rw [bipartite_allowed_rows_degree_extend]
  rfl

theorem bipartite_allowed_polynomial_powers_coefficient (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (selected : R → Prop) (degree : R → Nat) :
    degreePolynomialCoefficient
      (bipartiteAllowedDegreePolynomial rows (sumListing free mandatory) MandatoryTarget selected) degree =
      degreePolynomialCoefficient (degreePolynomialMapProfile (allowedSourceDegreeExtend selected)
        (degreePolynomialMultiply
          (degreePolynomialPower (requiredColumnPolynomial (subtypeListing rows selected) False) free.elements.length)
          (degreePolynomialPower (requiredColumnPolynomial (subtypeListing rows selected) True) mandatory.elements.length))) degree := by
  rw [bipartite_allowed_polynomial_restrict_coefficient]
  apply degree_polynomial_map_profile_coefficient_congr _ (allowed_source_degree_extend_injective selected)
  exact bipartite_mandatory_polynomial_powers_coefficient (subtypeListing rows selected) free mandatory

noncomputable def bipartiteFactoredDegreePolynomial (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) : DegreePolynomial R :=
  degreePolynomialSum ((predicateCandidates rows.elements).map (fun selected =>
    degreePolynomialScale (AlternatingSign (rows.elements.length - selectionSize rows.elements selected))
      (degreePolynomialMapProfile (allowedSourceDegreeExtend selected) (degreePolynomialMultiply
        (degreePolynomialPower (requiredColumnPolynomial (subtypeListing rows selected) False) free.elements.length)
        (degreePolynomialPower (requiredColumnPolynomial (subtypeListing rows selected) True) mandatory.elements.length)))))

theorem bipartite_factored_polynomial_coefficient_count (rows : FiniteListing R)
    (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient (bipartiteFactoredDegreePolynomial rows free mandatory) degree =
      (BipartiteCoverageDegreeCount rows free mandatory degree : Int) := by
  rw [← bipartite_source_sieve_polynomial_count]
  unfold bipartiteFactoredDegreePolynomial bipartiteSourceSievePolynomial
  rw [degree_polynomial_coefficient_sum, degree_polynomial_coefficient_sum,
    List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  simp only [Function.comp_def, degree_polynomial_coefficient_scale]
  apply congrArg (fun count => AlternatingSign
    (rows.elements.length - selectionSize rows.elements selected) * count)
  exact (bipartite_allowed_polynomial_powers_coefficient rows free mandatory selected degree).symm

end ReducibleFlow.Formal

