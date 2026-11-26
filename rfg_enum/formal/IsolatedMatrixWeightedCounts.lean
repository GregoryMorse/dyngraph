module
public import RequiredMatrixCoverageCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

theorem matrix_isolated_rows_eq_iff (required : B → Prop) (edges : RequiredColumns A B required)
    (isolated : A → Prop) : matrixIsolatedRows edges = isolated ↔ ∀ a, matrixIsolatedRows edges a ↔ isolated a := by
  constructor
  · intro same a
    exact Iff.of_eq (congrArg (fun flags => flags a) same)
  · intro same
    funext a
    exact propext (same a)

theorem isolated_matrix_tag_filter_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (isolated : A → Prop) :
    ((requiredColumnsListing rows targets required).elements.filter
      (fun edges => decide (matrixIsolatedRows edges = isolated))).length =
      finiteCardinality ⟨fixedIsolatedMatrixListing rows targets required isolated⟩ := by
  rw [cardinality_from_listing _ (fixedIsolatedMatrixListing rows targets required isolated)]
  unfold fixedIsolatedMatrixListing
  rw [subtypeListing_length]
  apply congrArg List.length
  apply List.filter_congr
  intro edges _
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using matrix_isolated_rows_eq_iff required edges isolated

theorem required_matrix_isolation_weighted_sum (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (value : Nat → Int) :
    ((requiredColumnsListing rows targets required).elements.map (fun edges =>
      value (selectionSize rows.elements (matrixIsolatedRows edges)))).sum =
      IntPrefixSum (rows.elements.length + 1) (fun i => (Binomial rows.elements.length i : Int) *
        (CoverageLiftNumber (rows.elements.length - i)
          (targets.elements.length - selectionSize targets.elements required) (selectionSize targets.elements required) : Int) * value i) := by
  have grouped := finite_weighted_grouping_integer (requiredColumnsListing rows targets required).elements
    (predicateListing rows.elements rows.complete) matrixIsolatedRows (fun isolated => value (selectionSize rows.elements isolated))
  refine grouped.trans ?_
  have weights := congrArg List.sum (List.map_congr_left
    (l := (predicateListing rows.elements rows.complete).elements) (fun isolated _ =>
      (show (((requiredColumnsListing rows targets required).elements.filter
          (fun edges => decide (matrixIsolatedRows edges = isolated))).length : Int) *
          value (selectionSize rows.elements isolated) =
        (CoverageLiftNumber (rows.elements.length - selectionSize rows.elements isolated)
          (targets.elements.length - selectionSize targets.elements required) (selectionSize targets.elements required) : Int) *
            value (selectionSize rows.elements isolated) from by
        rw [isolated_matrix_tag_filter_count rows targets required isolated,
          fixed_isolated_matrix_shooting_count rows targets required isolated])))
  refine weights.trans ?_
  have predicates : (predicateListing rows.elements rows.complete).elements = predicateCandidates rows.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup rows.nodup)
  rw [predicates]
  have groupedSizes := subset_integer_size_sum rows (fun i =>
    (CoverageLiftNumber (rows.elements.length - i)
      (targets.elements.length - selectionSize targets.elements required) (selectionSize targets.elements required) : Int) * value i)
  refine groupedSizes.trans ?_
  apply int_prefix_sum_congr
  intro i _
  exact (Int.mul_assoc _ _ _).symm

end ReducibleFlow.Formal

