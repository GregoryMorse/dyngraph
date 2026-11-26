module
public import BipartiteDegreeColumns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {T : Type w}

open Classical

abbrev RequiredColumnChoice (R : Type u) (needed : Prop) :=
  {chosen : R → Prop // needed → ∃ r, chosen r}

abbrev RequiredColumnChoices (R : Type u) (T : Type w) (required : T → Prop) :=
  ∀ t, RequiredColumnChoice R (required t)

def matrixToRequiredColumnChoices (required : T → Prop) (edges : RequiredColumns R T required) :
    RequiredColumnChoices R T required :=
  fun t => ⟨fun r => edges.val r t, edges.property t⟩

def requiredColumnChoicesToMatrix (required : T → Prop) (choices : RequiredColumnChoices R T required) :
    RequiredColumns R T required :=
  ⟨fun r t => (choices t).val r, fun t needed => (choices t).property needed⟩

theorem required_columns_matrix_columns (required : T → Prop) (choices : RequiredColumnChoices R T required) :
    matrixToRequiredColumnChoices required (requiredColumnChoicesToMatrix required choices) = choices := by
  funext t
  exact Subtype.ext rfl

theorem required_columns_columns_matrix (required : T → Prop) (edges : RequiredColumns R T required) :
    requiredColumnChoicesToMatrix required (matrixToRequiredColumnChoices required edges) = edges := by
  exact Subtype.ext rfl

def requiredColumnChoicesLabels (required : T → Prop) :
    LabelIso (RequiredColumns R T required) (RequiredColumnChoices R T required) where
  forward := matrixToRequiredColumnChoices required
  backward := requiredColumnChoicesToMatrix required
  left_inverse := required_columns_columns_matrix required
  right_inverse := required_columns_matrix_columns required

noncomputable def requiredColumnChoiceListing (rows : FiniteListing R) (needed : Prop) :
    FiniteListing (RequiredColumnChoice R needed) :=
  subtypeListing (predicateListing rows.elements rows.complete) _

noncomputable def requiredColumnChoicesListing (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : FiniteListing (RequiredColumnChoices R T required) :=
  generalPiListing targets (fun t => requiredColumnChoiceListing rows (required t))

theorem bipartite_required_column_weight_sum (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (weights : R → Int) :
    ((requiredColumnsListing rows targets required).elements.map (fun edges =>
      bipartiteDegreeWeight rows targets edges.val weights)).sum =
      (targets.elements.map (fun t => ((requiredColumnChoiceListing rows (required t)).elements.map
        (fun chosen => sourceSubsetIntegerWeight rows.elements weights chosen.val)).sum)).prod := by
  have transport := weighted_sum_relabel_integer (requiredColumnsListing rows targets required)
    (requiredColumnChoicesListing rows targets required) (requiredColumnChoicesLabels required)
    (fun edges => bipartiteDegreeWeight rows targets edges.val weights)
    (fun choices => (targets.elements.map (fun t =>
      sourceSubsetIntegerWeight rows.elements weights (choices t).val)).prod)
    (fun edges => by rw [bipartite_degree_column_weight]; rfl)
  refine transport.trans ?_
  exact weighted_pi_sum_general_integer targets (fun t => requiredColumnChoiceListing rows (required t))
    (fun _ chosen => sourceSubsetIntegerWeight rows.elements weights chosen.val)

theorem required_column_choice_weight_sum (rows : FiniteListing R) (needed : Prop) (weights : R → Int) :
    ((requiredColumnChoiceListing rows needed).elements.map (fun chosen =>
      sourceSubsetIntegerWeight rows.elements weights chosen.val)).sum =
      if needed then (rows.elements.map (fun r => 1 + weights r)).prod - 1
      else (rows.elements.map (fun r => 1 + weights r)).prod := by
  unfold requiredColumnChoiceListing
  rw [weighted_subtype_sum_integer]
  have listing : (predicateListing rows.elements rows.complete).elements = predicateCandidates rows.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup rows.nodup)
  rw [listing]
  by_cases mandatory : needed
  · rw [if_pos mandatory]
    have factors : (fun chosen : R → Prop => if needed → ∃ r, chosen r then
        sourceSubsetIntegerWeight rows.elements weights chosen else 0) =
        (fun chosen => if selectionSize rows.elements chosen = 0 then 0 else
          sourceSubsetIntegerWeight rows.elements weights chosen) := by
      funext chosen
      by_cases zero : selectionSize rows.elements chosen = 0
      · have absent : ¬ ∃ r, chosen r := fun ⟨r, hit⟩ =>
          selection_size_zero_no_member zero (rows.complete r) hit
        simp [mandatory, absent, zero]
      · have hit : ∃ r, chosen r := (selection_size_positive_iff_exists rows chosen).mp (by omega)
        simp [mandatory, hit, zero]
    rw [factors]
    exact nonempty_source_subset_integer_product rows.nodup weights
  · simp only [mandatory, false_implies, if_true, if_false]
    exact source_subset_integer_product rows.nodup weights

theorem bipartite_required_columns_product (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (weights : R → Int) :
    ((requiredColumnsListing rows targets required).elements.map (fun edges =>
      bipartiteDegreeWeight rows targets edges.val weights)).sum =
      (targets.elements.map (fun t => if required t then
        (rows.elements.map (fun r => 1 + weights r)).prod - 1
        else (rows.elements.map (fun r => 1 + weights r)).prod)).prod := by
  rw [bipartite_required_column_weight_sum]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t _
  exact required_column_choice_weight_sum rows (required t) weights

end ReducibleFlow.Formal

