module
public import EndpointCycleVectorCounts

@[expose] public section

/-! Full selected-profile fibers of an actual invariant-subset population.
Their entire cardinality is the genuine cycle-selection binomial, including
empty profiles; no arithmetical normalization is assumed. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem endpoint_selected_profile_vector_injective (profile : NumericCycleProfile)
    (first second : NumericCycleSelectionVector profile)
    (same : (numericCycleSelectedProfile profile first).multiplicity = (numericCycleSelectedProfile profile second).multiplicity) :
    first = second := by
  funext length
  apply Fin.ext
  exact (numeric_selected_profile_multiplicity_at profile first length).symm.trans
    ((congrFun same length.val).trans (numeric_selected_profile_multiplicity_at profile second length))

noncomputable def endpointSelectedProfileFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : NumericCycleProfile) : FiniteListing
      {choice : InvariantPredicate permutation // (actualMarkedNumericProfile vertices permutation choice).multiplicity = selected.multiplicity} :=
  subtypeListing (invariantPredicateListing vertices permutation) _

theorem endpoint_whole_selected_profile_binomial_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (vector : NumericCycleSelectionVector profile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    (finiteCardinality ⟨endpointSelectedProfileFiberListing vertices permutation (numericCycleSelectedProfile profile vector)⟩ : Int) =
      numericCycleSelectionBinomial profile vector := by
  classical
  let selected := numericCycleSelectedProfile profile vector
  let weight : NumericCycleProfile → NumericCycleProfile → Int := fun part _ => if part.multiplicity = selected.multiplicity then 1 else 0
  have invariant : ∀ a b c d, a.multiplicity = b.multiplicity → c.multiplicity = d.multiplicity → weight a c = weight b d := by
    intro a b _ _ same _
    exact congrArg (fun f : Nat → Nat => if f = selected.multiplicity then (1 : Int) else 0) same
  have subtypes := weighted_subtype_sum_integer (invariantPredicateListing vertices permutation)
    (fun choice => (actualMarkedNumericProfile vertices permutation choice).multiplicity = selected.multiplicity) (fun _ => (1 : Int))
  have grouped := endpoint_actual_selection_profile_sum vertices permutation weight invariant
  have numeric := endpoint_profile_selection_sum_compare (actualPermutationNumericProfile vertices permutation) profile inventory
    weight weight invariant invariant invariant
  have rows := congrArg List.sum (List.map_congr_left (l := (numericCycleSelectionVectorListing profile).elements) (fun choice _ => by
    change numericCycleSelectionBinomial profile choice *
      (if (numericCycleSelectedProfile profile choice).multiplicity = selected.multiplicity then (1 : Int) else 0) =
        (if choice = vector then numericCycleSelectionBinomial profile vector else 0)
    by_cases same : choice = vector
    · subst choice
      simp only [selected, ite_true, Int.mul_one]
    · have different : (numericCycleSelectedProfile profile choice).multiplicity ≠ selected.multiplicity :=
        fun equal => same (endpoint_selected_profile_vector_injective profile choice vector equal)
      rw [ite_eq_right different, ite_eq_right same, Int.mul_zero]))
  exact (finite_listing_ones_integer (endpointSelectedProfileFiberListing vertices permutation selected)).symm.trans
    (subtypes.trans (grouped.trans (numeric.trans (rows.trans
      (sum_map_single_integer (numericCycleSelectionVectorListing profile).nodup vector
        ((numericCycleSelectionVectorListing profile).complete vector) (numericCycleSelectionBinomial profile vector))))))

end ReducibleFlow.Formal

