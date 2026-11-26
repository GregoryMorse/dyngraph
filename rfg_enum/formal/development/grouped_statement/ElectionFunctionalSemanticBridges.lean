module
public import ElectionFunctionalSemantics

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem election_strong_physical_bridge {V : Type} (vertices : FiniteListing V)
    (mode : ElectionMode) (action : LabelIso V V) :
    electionStrongPhysical mode action = actualElectionModeStrongFixedNumber mode vertices action := by
  cases mode with
  | some => exact listing_nat_card (electionT2EqOriginalFixedSomeStrongListing vertices action)
  | every => exact (native_card_eq_nat_card _).symm

theorem election_valid_primitive_bridge (mode : ElectionMode) (word : List Nat) :
    electionValidPrimitive mode word =
      (electionSCCSourceWordCount (electionPhysicalModeSCCSourceMode mode) word : Int) := by
  unfold electionValidPrimitive
  rw [election_SCC_ENTIRE_literal_source_word_count_IS_BOTH_MODE_original_unpointed_GRAPH_population]
  have modes : electionSCCSourcePhysicalMode (electionPhysicalModeSCCSourceMode mode) = mode := by
    cases mode <;> rfl
  rw [modes]
  unfold electionModeAllValidSourceWordCount electionModeNumericAllValidStrongCount
  by_cases positive : ∀ d ∈ word, 0 < d
  · rw [dite_eq_left positive, dite_eq_left positive]
    rw [election_strong_physical_bridge
      (numericCycleProfileVertexListing (standaloneUnlabeledWordProfile word positive))]
  · rw [dite_eq_right positive, dite_eq_right positive]
    rfl

theorem election_ordinary_primitive_bridge (period : Nat) (word : List Nat) :
    electionOrdinaryPrimitive period word = electionOrdinarySourceWordContent period word := by
  unfold electionOrdinaryPrimitive electionOrdinarySourceWordContent
  by_cases positive : ∀ d ∈ word, 0 < d
  · rw [dite_eq_left positive, dite_eq_left positive]
    let profile := standaloneUnlabeledWordProfile word positive
    have point : Nat.card (PointedEquivariantRegion (numericCycleProfilePermutation profile)) =
        profile.multiplicity 1 * numericFixedHeaderTable (numericCycleProfileRemoveUnit profile) :=
      (native_card_eq_nat_card _).symm.trans (numeric_pointed_region_table_realization profile)
    have header : standaloneUnlabeledHeaderWordEvaluate (standaloneUnlabeledMsSub word [1])
        (standalone_unlabeled_ms_sub_positive word [1] positive) =
        numericFixedHeaderTable (numericCycleProfileRemoveUnit profile) := by
      unfold standaloneUnlabeledHeaderWordEvaluate
      rw [numeric_fixed_header_evaluate_model]
      apply numeric_fixed_header_table_profile_invariant
      funext d
      change (standaloneUnlabeledMsSub word [1]).count d = removeOrbitInventory word.count 1 d
      rw [standalone_unlabeled_ms_sub_count]
      by_cases same : d = 1
      · subst d
        simp [removeOrbitInventory]
      · simp [removeOrbitInventory, same, Ne.symm same, List.count_cons, List.count_nil]
    unfold standaloneUnlabeledContentNative
    rw [header, point]
    change ((period^(word.length-1) * (word.count 1 * numericFixedHeaderTable
      (numericCycleProfileRemoveUnit profile)) : Nat) : Int) = _
    by_cases absent : word.count 1 = 0
    · simp [absent]
    · simp [absent, Int.natCast_mul, Int.mul_assoc]
  · rw [dite_eq_right positive, dite_eq_right positive]

theorem election_physical_fixed_native (mode : ElectionMode) (word : List Nat) :
    electionPhysicalFixed mode word = electionModeFixedDictionaryEvaluate mode word := by
  unfold electionPhysicalFixed
  have ordinary : electionOrdinaryPrimitive = electionOrdinarySourceWordContent := by
    funext period word
    exact election_ordinary_primitive_bridge period word
  have valid : electionValidPrimitive mode =
      (fun word => (electionSCCSourceWordCount (electionPhysicalModeSCCSourceMode mode) word : Int)) :=
    funext (election_valid_primitive_bridge mode)
  rw [ordinary, valid]
  exact election_fixed_functional_both_modes mode word

theorem election_functional_fixed_count {V : Type} [Finite V] (vertices : FiniteListing V)
    (action : LabelIso V V) (mode : ElectionMode) :
    electionPhysicalFixed mode (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices action)) =
      (Nat.card (FixedElectionGraph mode action) : Int) := by
  rw [election_physical_fixed_native]
  have count := election_BOTH_MODE_fixed_dictionary_evaluate_ENTIRE_original_graph_count mode vertices action
    (actualPermutationNumericProfile vertices action) rfl
  simpa only [native_card_eq_nat_card] using count

#print axioms election_functional_fixed_count
end ReducibleFlow.Statement
