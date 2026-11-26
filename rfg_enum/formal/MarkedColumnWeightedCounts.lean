module
public import IsolatedMarkedColumns
public import WeightedPiTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

theorem required_matrix_fixed_isolation_sum (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (weight : RequiredColumns A B required → Int) :
    ((requiredColumnsListing rows targets required).elements.map weight).sum =
      ((predicateListing rows.elements rows.complete).elements.map (fun isolated =>
        ((fixedIsolatedMatrixListing rows targets required isolated).elements.map (fun edges => weight edges.val)).sum)).sum := by
  have grouped := weighted_tag_grouping_integer (requiredColumnsListing rows targets required).elements
    (predicateListing rows.elements rows.complete) matrixIsolatedRows weight (fun _ => (1 : Int))
  simp only [Int.mul_one] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro isolated _
  have fixed := weighted_subtype_sum_integer (requiredColumnsListing rows targets required)
    (fun edges => ∀ a, matrixIsolatedRows edges a ↔ isolated a) weight
  refine (congrArg List.sum (List.map_congr_left (fun edges _ =>
    (show (if matrixIsolatedRows edges = isolated then weight edges else 0) =
      (if ∀ a, matrixIsolatedRows edges a ↔ isolated a then weight edges else 0) from by
      rw [propext (matrix_isolated_rows_eq_iff required edges isolated)])))).trans fixed.symm

theorem isolated_marked_column_indicator_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (isolated : A → Prop) (d o : Nat) :
    ((fixedIsolatedMatrixListing rows (optionListing targets) required isolated).elements.map (fun edges =>
      if selectionSize rows.elements (fun a => edges.val.val a none) = d ∧
        selectionSize rows.elements (ColumnOnlyMark edges.val.val) = o then (1 : Int) else 0)).sum =
      (finiteCardinality ⟨isolatedMarkedColumnStratumListing rows targets required isolated d o⟩ : Int) :=
  finite_listing_indicator_count_integer (fixedIsolatedMatrixListing rows (optionListing targets) required isolated) _

theorem isolated_marked_column_kernel_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (isolated : A → Prop) (d o : Nat) :
    (finiteCardinality ⟨isolatedMarkedColumnStratumListing rows targets required isolated d o⟩ : Int) =
      if required none → 0 < d then markedShootingKernel
        (rows.elements.length - selectionSize rows.elements isolated)
        (selectionSize targets.elements (fun b => required (some b)))
        (targets.elements.length - selectionSize targets.elements (fun b => required (some b))) d o else 0 := by
  rw [isolated_marked_column_stratum_formula rows targets required isolated d o]
  by_cases fed : required none → 0 < d
  · rw [if_pos fed, if_pos fed]
    unfold markedShootingKernel
    rw [refined_shooting_kernel_exact, Int.natCast_mul, Int.natCast_mul]
  · rw [if_neg fed, if_neg fed]
    rfl

theorem fixed_isolated_marked_column_weighted_sum (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (isolated : A → Prop) (value : Nat → Nat → Int) :
    ((fixedIsolatedMatrixListing rows (optionListing targets) required isolated).elements.map (fun edges =>
      value (selectionSize rows.elements (fun a => edges.val.val a none))
        (selectionSize rows.elements (ColumnOnlyMark edges.val.val)))).sum =
      IntPrefixSum (rows.elements.length + 1) (fun d => IntPrefixSum (rows.elements.length + 1) (fun o =>
        (if required none → 0 < d then markedShootingKernel
          (rows.elements.length - selectionSize rows.elements isolated)
          (selectionSize targets.elements (fun b => required (some b)))
          (targets.elements.length - selectionSize targets.elements (fun b => required (some b))) d o else 0) * value d o)) := by
  have grouped := integer_pair_weighted_tag_grouping
    (fixedIsolatedMatrixListing rows (optionListing targets) required isolated).elements
    (rows.elements.length + 1) (rows.elements.length + 1)
    (fun edges => selectionSize rows.elements (fun a => edges.val.val a none))
    (fun edges => selectionSize rows.elements (ColumnOnlyMark edges.val.val))
    (fun _ _ => ⟨Nat.lt_succ_of_le (selection_size_bound _ _), Nat.lt_succ_of_le (selection_size_bound _ _)⟩)
    (fun _ => (1 : Int)) value
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply int_prefix_sum_congr
  intro d _
  apply int_prefix_sum_congr
  intro o _
  rw [isolated_marked_column_indicator_count rows targets required isolated d o,
    isolated_marked_column_kernel_count rows targets required isolated d o]

theorem required_marked_column_weighted_sum (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (value : Nat → Nat → Nat → Int) :
    ((requiredColumnsListing rows (optionListing targets) required).elements.map (fun edges =>
      value (selectionSize rows.elements (matrixIsolatedRows edges))
        (selectionSize rows.elements (fun a => edges.val a none))
        (selectionSize rows.elements (ColumnOnlyMark edges.val)))).sum =
      IntPrefixSum (rows.elements.length + 1) (fun i => (Binomial rows.elements.length i : Int) *
        IntPrefixSum (rows.elements.length + 1) (fun d => IntPrefixSum (rows.elements.length + 1) (fun o =>
          (if required none → 0 < d then markedShootingKernel (rows.elements.length - i)
            (selectionSize targets.elements (fun b => required (some b)))
            (targets.elements.length - selectionSize targets.elements (fun b => required (some b))) d o else 0) * value i d o))) := by
  rw [required_matrix_fixed_isolation_sum rows (optionListing targets) required]
  have points := congrArg List.sum (List.map_congr_left
    (l := (predicateListing rows.elements rows.complete).elements) (fun isolated _ => by
      have weights : (fun edges : FixedIsolatedMatrix A (Option B) required isolated =>
          value (selectionSize rows.elements (matrixIsolatedRows edges.val))
            (selectionSize rows.elements (fun a => edges.val.val a none))
            (selectionSize rows.elements (ColumnOnlyMark edges.val.val))) =
          (fun edges => value (selectionSize rows.elements isolated)
            (selectionSize rows.elements (fun a => edges.val.val a none))
            (selectionSize rows.elements (ColumnOnlyMark edges.val.val))) := by
        funext edges
        have same := (matrix_isolated_rows_eq_iff required edges.val isolated).mpr edges.property
        rw [same]
      exact (congrArg (fun weight =>
        ((fixedIsolatedMatrixListing rows (optionListing targets) required isolated).elements.map weight).sum)
          weights).trans (fixed_isolated_marked_column_weighted_sum rows targets required isolated
            (value (selectionSize rows.elements isolated)))))
  refine points.trans ?_
  have predicates : (predicateListing rows.elements rows.complete).elements = predicateCandidates rows.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup rows.nodup)
  rw [predicates]
  exact subset_integer_size_sum rows (fun i =>
    IntPrefixSum (rows.elements.length + 1) (fun d => IntPrefixSum (rows.elements.length + 1) (fun o =>
      (if required none → 0 < d then markedShootingKernel (rows.elements.length - i)
        (selectionSize targets.elements (fun b => required (some b)))
        (targets.elements.length - selectionSize targets.elements (fun b => required (some b))) d o else 0) * value i d o)))

end ReducibleFlow.Formal

