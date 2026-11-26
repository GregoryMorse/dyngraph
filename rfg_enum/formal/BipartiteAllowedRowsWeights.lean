module
public import BipartiteColumnChoices
public import IntegerMarkedProducts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}

open Classical

theorem bipartite_integer_product_constant (labels : List T) (weight : Int) :
    (labels.map (fun _ => weight)).prod = weight ^ labels.length := by
  induction labels with
  | nil => simp
  | cons t labels ih => simp [ih, Int.pow_succ, Int.mul_comm]

def bipartiteAllowedRowsLabels (rows : FiniteListing R) (required : T → Prop) (selected : R → Prop) :
    LabelIso {edges : RequiredColumns R T required // HitAllowed rows.elements (RowHit edges) selected}
      (RequiredColumns {r // selected r} T required) where
  forward := restrictAllowedRows rows selected
  backward := extendAllowedRows rows selected
  left_inverse := extend_restrict_allowed_rows rows selected
  right_inverse := restrict_extend_allowed_rows rows selected

theorem bipartite_allowed_rows_degree_weight (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (selected : R → Prop) (weights : R → Int)
    (edges : {edges : RequiredColumns R T required // HitAllowed rows.elements (RowHit edges) selected}) :
    bipartiteDegreeWeight rows targets edges.val.val weights =
      bipartiteDegreeWeight (subtypeListing rows selected) targets
        (restrictAllowedRows rows selected edges).val (fun r => weights r.val) := by
  rw [bipartite_degree_column_weight, bipartite_degree_column_weight]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t _
  change (rows.elements.map (fun r => if edges.val.val r t then weights r else 1)).prod =
    ((subtypeListing rows selected).elements.map (fun r => if edges.val.val r.val t then weights r.val else 1)).prod
  have restriction := weighted_subtype_product_integer rows selected
    (fun r => if edges.val.val r t then weights r else 1)
  refine Eq.trans ?_ restriction.symm
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  by_cases chosen : selected r
  · simp only [chosen, if_true]
  · have absent : ¬ edges.val.val r t := fun edge => chosen (edges.property r (rows.complete r) ⟨t, edge⟩)
    simp only [chosen, absent, if_false]

theorem bipartite_allowed_rows_weight_sum (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (selected : R → Prop) (weights : R → Int) :
    ((allowedHitListing (requiredColumnsListing rows targets required) rows RowHit selected).elements.map
      (fun edges => bipartiteDegreeWeight rows targets edges.val.val weights)).sum =
      ((requiredColumnsListing (subtypeListing rows selected) targets required).elements.map
        (fun edges => bipartiteDegreeWeight (subtypeListing rows selected) targets edges.val
          (fun r => weights r.val))).sum :=
  weighted_sum_relabel_integer _ _ (bipartiteAllowedRowsLabels rows required selected) _ _
    (fun edges => bipartite_allowed_rows_degree_weight rows targets required selected weights edges)

theorem bipartite_mandatory_columns_weight_product (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (weights : R → Int) :
    ((requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget).elements.map
      (fun edges => bipartiteDegreeWeight rows (sumListing free mandatory) edges.val weights)).sum =
      (rows.elements.map (fun r => 1 + weights r)).prod ^ free.elements.length *
        ((rows.elements.map (fun r => 1 + weights r)).prod - 1) ^ mandatory.elements.length := by
  rw [bipartite_required_columns_product]
  change (((free.elements.map Sum.inl ++ mandatory.elements.map Sum.inr).map
    (fun t => if MandatoryTarget t then (rows.elements.map (fun r => 1 + weights r)).prod - 1
      else (rows.elements.map (fun r => 1 + weights r)).prod)).prod) = _
  rw [List.map_append, List.prod_append, List.map_map, List.map_map]
  simp only [Function.comp_def]
  have freeFactor : (fun f : F => if MandatoryTarget (Sum.inl f : Sum F M) then
      (rows.elements.map (fun r => 1 + weights r)).prod - 1
      else (rows.elements.map (fun r => 1 + weights r)).prod) =
      (fun _ => (rows.elements.map (fun r => 1 + weights r)).prod) := by
    funext f
    rw [if_neg (show ¬ MandatoryTarget (Sum.inl f : Sum F M) from fun h => h)]
  have mandatoryFactor : (fun m : M => if MandatoryTarget (Sum.inr m : Sum F M) then
      (rows.elements.map (fun r => 1 + weights r)).prod - 1
      else (rows.elements.map (fun r => 1 + weights r)).prod) =
      (fun _ => (rows.elements.map (fun r => 1 + weights r)).prod - 1) := by
    funext m
    rw [if_pos (show MandatoryTarget (Sum.inr m : Sum F M) from True.intro)]
  rw [freeFactor, mandatoryFactor]
  rw [bipartite_integer_product_constant, bipartite_integer_product_constant]

theorem bipartite_allowed_rows_weight_product (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (selected : R → Prop) (weights : R → Int) :
    ((allowedHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget)
      rows RowHit selected).elements.map (fun edges =>
        bipartiteDegreeWeight rows (sumListing free mandatory) edges.val.val weights)).sum =
      ((subtypeListing rows selected).elements.map (fun r => 1 + weights r.val)).prod ^ free.elements.length *
        (((subtypeListing rows selected).elements.map (fun r => 1 + weights r.val)).prod - 1) ^ mandatory.elements.length := by
  rw [bipartite_allowed_rows_weight_sum, bipartite_mandatory_columns_weight_product]

theorem bipartite_refined_coverage_evaluation (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (weights : R → Int) :
    ((fullHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit).elements.map
      (fun edges => bipartiteDegreeWeight rows (sumListing free mandatory) edges.val.val weights)).sum =
      ((predicateCandidates rows.elements).map (fun selected =>
        AlternatingSign (rows.elements.length - selectionSize rows.elements selected) *
          ((subtypeListing rows selected).elements.map (fun r => 1 + weights r.val)).prod ^ free.elements.length *
          (((subtypeListing rows selected).elements.map (fun r => 1 + weights r.val)).prod - 1) ^ mandatory.elements.length)).sum := by
  rw [bipartite_coverage_weighted_source_sieve]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [bipartite_allowed_rows_weight_product, Int.mul_assoc]

end ReducibleFlow.Formal

