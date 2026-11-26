module
public import RefinedCoverageSourceSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def sourceSubsetIntegerWeight (labels : List V) (weights : V → Int) (chosen : V → Prop) : Int :=
  (labels.map (fun v => if chosen v then weights v else 1)).prod

theorem source_subset_integer_weight_insert {v : V} {labels : List V} (fresh : v ∉ labels)
    (weights : V → Int) (chosen : V → Prop) :
    sourceSubsetIntegerWeight (v :: labels) weights (fun x => x = v ∨ chosen x) =
      weights v * sourceSubsetIntegerWeight labels weights chosen := by
  unfold sourceSubsetIntegerWeight
  simp only [List.map_cons, List.prod_cons, eq_self, true_or, if_true]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro x member
  have different : x ≠ v := fun same => fresh (same ▸ member)
  simp [different]

theorem source_subset_integer_weight_erase {v : V} {labels : List V} (fresh : v ∉ labels)
    (weights : V → Int) (chosen : V → Prop) :
    sourceSubsetIntegerWeight (v :: labels) weights (fun x => x ≠ v ∧ chosen x) =
      sourceSubsetIntegerWeight labels weights chosen := by
  unfold sourceSubsetIntegerWeight
  simp only [List.map_cons, List.prod_cons, ne_eq, eq_self, not_true_eq_false,
    false_and, if_false, Int.one_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x member
  have different : x ≠ v := fun same => fresh (same ▸ member)
  simp [different]

theorem source_subset_integer_product {labels : List V} (nodup : labels.Nodup) (weights : V → Int) :
    ((predicateCandidates labels).map (sourceSubsetIntegerWeight labels weights)).sum =
      (labels.map (fun v => 1 + weights v)).prod := by
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def]
    have inserted : (fun chosen =>
        sourceSubsetIntegerWeight (v :: labels) weights (fun x => x = v ∨ chosen x)) =
        (fun chosen => weights v * sourceSubsetIntegerWeight labels weights chosen) :=
      funext (fun chosen => source_subset_integer_weight_insert fresh weights chosen)
    have erased : (fun chosen =>
        sourceSubsetIntegerWeight (v :: labels) weights (fun x => x ≠ v ∧ chosen x)) =
        sourceSubsetIntegerWeight labels weights :=
      funext (fun chosen => source_subset_integer_weight_erase fresh weights chosen)
    rw [inserted, erased, sum_map_mul_left_integer, ih tail]
    simp only [List.map_cons, List.prod_cons, Int.add_mul, Int.one_mul, Int.add_comm]

theorem source_subset_integer_weight_zero {labels : List V} {chosen : V → Prop}
    (zero : selectionSize labels chosen = 0) (weights : V → Int) :
    sourceSubsetIntegerWeight labels weights chosen = 1 := by
  have factors : labels.map (fun v => if chosen v then weights v else 1) =
      labels.map (fun _ => (1 : Int)) := by
    apply List.map_congr_left
    intro v member
    exact if_neg (selection_size_zero_no_member zero member)
  unfold sourceSubsetIntegerWeight
  rw [factors]
  clear zero factors
  induction labels with
  | nil => rfl
  | cons v labels ih => simpa using ih

theorem nonempty_source_subset_integer_product {labels : List V} (nodup : labels.Nodup)
    (weights : V → Int) :
    ((predicateCandidates labels).map (fun chosen => if selectionSize labels chosen = 0 then 0 else
      sourceSubsetIntegerWeight labels weights chosen)).sum =
      (labels.map (fun v => 1 + weights v)).prod - 1 := by
  have split : ∀ chosen : V → Prop,
      sourceSubsetIntegerWeight labels weights chosen =
        (if selectionSize labels chosen = 0 then 0 else sourceSubsetIntegerWeight labels weights chosen) +
        (if selectionSize labels chosen = 0 then 1 else 0) := by
    intro chosen
    by_cases zero : selectionSize labels chosen = 0
    · rw [if_pos zero, if_pos zero, source_subset_integer_weight_zero zero]
      rfl
    · rw [if_neg zero, if_neg zero, Int.add_zero]
  have emptyCount : ((predicateCandidates labels).map (fun chosen =>
      if selectionSize labels chosen = 0 then (1 : Int) else 0)).sum = 1 := by
    rw [sum_map_predicate_integer, predicate_candidates_size_count nodup, binomial_zero_column]
    rfl
  have total := source_subset_integer_product nodup weights
  rw [show ((predicateCandidates labels).map (sourceSubsetIntegerWeight labels weights)).sum =
      ((predicateCandidates labels).map (fun chosen =>
        (if selectionSize labels chosen = 0 then 0 else sourceSubsetIntegerWeight labels weights chosen) +
        (if selectionSize labels chosen = 0 then 1 else 0))).sum
      from congrArg List.sum (List.map_congr_left (fun chosen _ => split chosen)),
    sum_map_add_integer, emptyCount] at total
  omega

end ReducibleFlow.Formal

