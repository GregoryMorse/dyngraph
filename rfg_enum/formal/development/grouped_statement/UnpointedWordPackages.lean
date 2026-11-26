module
public import UnpointedWordModels
public import UnpointedFunctionalPackages
public import OrdinaryPrimitivePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem c_unpointed_word_fraction_exact (word : List Nat) :
    cUnpointedWordFraction word = (electionAllValidSourceWordCount word : Rat) := by
  unfold cUnpointedWordFraction electionAllValidSourceWordCount
  by_cases positive : ∀ d ∈ word, 0 < d
  · rw [dite_eq_left positive, dite_eq_left positive]
    dsimp only
    let profile := standaloneUnlabeledWordProfile word positive
    change (if numericCycleProfileWeight profile = 0 then 1 else
      cUnpointedCoefficient (numericCycleProfileWeight profile) profile *
        (numericCycleCentralizerFactor profile : Rat)) = _
    by_cases empty : numericCycleProfileWeight profile = 0
    · rw [ite_eq_left empty]
      have massZero : word.sum = 0 := (standalone_unlabeled_word_profile_mass word positive).symm.trans empty
      have wordEmpty := election_cycle_word_ENTIRE_positive_zero_mass_empty word positive massZero
      have noUnit : ¬ 0 < profile.multiplicity 1 := by
        change ¬ 0 < word.count 1
        rw [wordEmpty]
        decide
      have original := election_rmt_all_class_ENTIRE_actual_SOURCE_fraction_IS_TRUE_original_GRAPH_count profile
      rw [electionRMTNativeAllValidProfileFraction, ite_eq_right noUnit, ite_eq_left empty] at original
      exact original
    · rw [ite_eq_right empty,
        c_unpointed_coefficient _ profile (by omega) (Nat.le_refl _), c_unpointed_fixed_bridge]
      simpa only [Rat.intCast_natCast] using
        (election_normalized_integer_ENTIRE_centralizer_cancel (electionNumericAllValidStrongCount profile)
          (numericCycleCentralizerFactor profile) (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)))
  · rw [dite_eq_right positive, dite_eq_right positive]
    rfl

theorem c_unpointed_word_integral (word : List Nat) : (cUnpointedWordFraction word).den = 1 := by
  rw [c_unpointed_word_fraction_exact, ← Rat.intCast_natCast, Rat.den_intCast]

theorem c_unpointed_word_count_exact (word : List Nat) :
    cUnpointedWordCount word = (electionAllValidSourceWordCount word : Int) := by
  rw [cUnpointedWordCount, c_unpointed_word_fraction_exact, ← Rat.intCast_natCast, Rat.num_intCast]

theorem c_unpointed_word_primitive (word : List Nat) :
    cUnpointedWordCount word = electionValidPrimitive .every word := by
  rw [c_unpointed_word_count_exact, election_valid_primitive_bridge]
  rfl

theorem c_every_election_producer_join (word : List Nat) :
    cEveryElectionFixed word = electionPhysicalFixed .every word := by
  have primitive : cUnpointedWordCount = electionValidPrimitive .every := funext c_unpointed_word_primitive
  have ordinary : cOrdinaryPrimitive = electionOrdinaryPrimitive :=
    funext (fun period => funext (c_ordinary_primitive_exact period))
  rw [cEveryElectionFixed, primitive, ordinary]
  rfl

theorem compiled_every_election_package : CompiledEveryElectionSpecification := by
  refine ⟨c_unpointed_word_integral, c_unpointed_word_primitive, c_ordinary_primitive_exact, ?_, ?_⟩
  · intro V finite action
    rw [c_every_election_producer_join]
    exact compact_election_package.fixed V action .every
  · intro n loops
    simp only [cEveryElectionNumerator, c_every_election_producer_join]
    exact compact_election_package.classes n .every loops

#print axioms c_every_election_producer_join
#print axioms compiled_every_election_package
end ReducibleFlow.Statement
