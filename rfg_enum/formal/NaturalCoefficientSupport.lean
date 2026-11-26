module
public import CoefficientSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {K : Type u} {X : Type w}

theorem supported_tag_grouping_nat [DecidableEq K] (population : List X) (keys : List K)
    (nodup : keys.Nodup) (tag : X → K) (supported : ∀ x, x ∈ population → tag x ∈ keys)
    (weight : X → Nat) (value : K → Nat) :
    (population.map (fun x => weight x * value (tag x))).sum =
      (keys.map (fun key =>
        (population.map (fun x => if tag x = key then weight x else 0)).sum * value key)).sum := by
  have pointwise : ∀ x, x ∈ population → weight x * value (tag x) =
      (keys.map (fun key => if tag x = key then weight x * value key else 0)).sum := by
    intro x member
    have masks : (fun key => if tag x = key then weight x * value key else 0) =
        (fun key => if key = tag x then weight x * value (tag x) else 0) := by
      funext key
      by_cases same : tag x = key
      · subst key; rfl
      · rw [if_neg same, if_neg (Ne.symm same)]
    rw [masks]
    exact (sum_map_single_weight nodup (tag x) (supported x member) _).symm
  refine (congrArg List.sum (List.map_congr_left (fun x member => pointwise x member))).trans
    ((sum_map_exchange population keys _).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  have factors : (fun x => if tag x = key then weight x * value key else 0) =
      (fun x => (if tag x = key then weight x else 0) * value key) := by
    funext x
    by_cases same : tag x = key <;> simp only [same, if_true, if_false, Nat.zero_mul]
  rw [factors, sum_map_mul_right_nat]

def naturalCoefficientAt [DecidableEq K] (terms : List (K × Nat)) (key : K) : Nat :=
  (terms.map (fun term => if term.fst = key then term.snd else 0)).sum

def aggregateNaturalTerms [DecidableEq K] (terms : List (K × Nat)) : List (K × Nat) :=
  ((uniqueTermKeys (terms.map Prod.fst)).map (fun key => (key, naturalCoefficientAt terms key))).filter
    (fun term => decide (term.snd ≠ 0))

theorem natural_coefficient_support_sum [DecidableEq K] (terms : List (K × Nat)) (value : K → Nat) :
    (((terms.filter (fun term => decide (term.snd ≠ 0))).map
      (fun term => term.snd * value term.fst))).sum =
      (terms.map (fun term => term.snd * value term.fst)).sum := by
  rw [filtered_weighted_sum terms (fun term => term.snd ≠ 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  by_cases nonzero : term.snd ≠ 0
  · rw [if_pos nonzero]
  · have zero : term.snd = 0 := Classical.not_not.mp nonzero
    rw [if_neg nonzero, zero, Nat.zero_mul]

theorem aggregate_natural_terms_sum [DecidableEq K] (terms : List (K × Nat)) (value : K → Nat) :
    (terms.map (fun term => term.snd * value term.fst)).sum =
      ((aggregateNaturalTerms terms).map (fun term => term.snd * value term.fst)).sum := by
  have grouped := supported_tag_grouping_nat terms (uniqueTermKeys (terms.map Prod.fst))
    (unique_term_keys_nodup _) Prod.fst
    (fun term member => (mem_unique_term_keys _).mpr (List.mem_map.mpr ⟨term, member, rfl⟩)) Prod.snd value
  refine grouped.trans ?_
  unfold aggregateNaturalTerms
  rw [natural_coefficient_support_sum, List.map_map]
  rfl

theorem natural_coefficient_at_indicator_sum [DecidableEq K] (terms : List (K × Nat)) (key : K) :
    naturalCoefficientAt terms key =
      (terms.map (fun term => term.snd * (if term.fst = key then 1 else 0))).sum := by
  unfold naturalCoefficientAt
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  by_cases same : term.fst = key <;> simp only [same, if_true, if_false, Nat.mul_one, Nat.mul_zero]

theorem aggregate_natural_coefficient_at [DecidableEq K] (terms : List (K × Nat)) (key : K) :
    naturalCoefficientAt (aggregateNaturalTerms terms) key = naturalCoefficientAt terms key := by
  rw [natural_coefficient_at_indicator_sum, natural_coefficient_at_indicator_sum]
  exact (aggregate_natural_terms_sum terms (fun k => if k = key then 1 else 0)).symm

theorem aggregate_natural_terms_nonzero [DecidableEq K] (terms : List (K × Nat)) (term : K × Nat)
    (member : term ∈ aggregateNaturalTerms terms) : term.snd ≠ 0 :=
  of_decide_eq_true (List.mem_filter.mp member).2

end ReducibleFlow.Formal

