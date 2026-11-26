module
public import RationalPartitionIndexModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
attribute [local instance] cycle_partition_finite

theorem partition_profile_word_roundtrip (n : Nat) (parts : CyclePartition n) :
    standaloneUnlabeledWordProfile (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n parts))
      (unrestricted_profile_word_positive _) = cyclePartitionNumericProfile n parts := by
  have bound : (standaloneUnlabeledWordProfile
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n parts))
      (unrestricted_profile_word_positive _)).bound = (cyclePartitionNumericProfile n parts).bound := by
    change (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n parts)).sum = n
    rw [unrestricted_profile_word_weight, cycle_partition_numeric_profile_weight]
  have counts : (standaloneUnlabeledWordProfile
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n parts))
      (unrestricted_profile_word_positive _)).multiplicity = (cyclePartitionNumericProfile n parts).multiplicity :=
    funext (unrestricted_profile_word_multiplicity _)
  have ext (first second : NumericCycleProfile) (h : first.bound = second.bound)
      (g : first.multiplicity = second.multiplicity) : first = second := by
    cases first
    cases second
    congr 1 <;> assumption
  exact ext _ _ bound counts

theorem python_parts_rat_population_sum (n : Nat) (weight : List Nat → Rat) :
    ((pythonPartsSource n).map weight).sum = populationSum
      (fun parts : CyclePartition n => weight (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n parts))) := by
  letI := gamma_listing_finite (pythonPartsWordListing n)
  letI := Fintype.ofFinite (PythonSourcePartWord n)
  letI := Fintype.ofFinite (CyclePartition n)
  let labels := pythonPartsCyclePartitionLabels n
  let equivalence : PythonSourcePartWord n ≃ CyclePartition n :=
    ⟨labels.forward, labels.backward, labels.left_inverse, labels.right_inverse⟩
  have moved : populationSum (fun word : PythonSourcePartWord n => weight word.val) = populationSum
      (fun parts : CyclePartition n => weight (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n parts))) := by
    unfold populationSum
    apply Fintype.sum_equiv equivalence
    intro word
    exact congrArg weight (python_parts_cycle_partition_word_roundtrip n word.val word.property).symm
  rw [listing_sum (pythonPartsWordListing n)] at moved
  change (((pythonPartsSource n).attach.map (fun word => weight word.val))).sum = _ at moved
  simpa only [List.attach_map_val] using moved

theorem c_count_index_bridge (bound : Nat) (count : NumericCycleProfile → Nat) :
    cCountIndex bound count = electionRationalCycleObservation (electionRMTNativeIndexComponent bound count) := by
  funext observe
  have row (size : Nat) (within : size ≤ bound) :
      ((pythonPartsSource size).map (fun word => electionRMTNativeIndexWordValue count word *
        (if word.sum ≤ bound then observe word else 0))).sum = populationSum
      (fun parts : CyclePartition size =>
        let profile := cyclePartitionNumericProfile size parts
        mkRat (count profile : Int) (numericCycleCentralizerFactor profile) *
          observe (unrestrictedCycleProfileWord profile)) := by
    rw [python_parts_rat_population_sum]
    apply congrArg populationSum
    funext parts
    dsimp only
    have fits : (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size parts)).sum ≤ bound := by
      rw [unrestricted_profile_word_weight, cycle_partition_numeric_profile_weight]
      exact within
    rw [ite_eq_left fits, electionRMTNativeIndexWordValue,
      dite_eq_left (unrestricted_profile_word_positive _), partition_profile_word_roundtrip]
  unfold cCountIndex electionRMTNativeIndexComponent
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation electionRationalCycleCompleteKeys
  simp only [List.map_map, List.map_flatMap, Function.comp_def]
  have flatten (sizes : List Nat) (f : Nat → List Rat) :
      (sizes.flatMap f).sum = (sizes.map (fun size => (f size).sum)).sum := by
    induction sizes with
    | nil => rfl
    | cons size sizes ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [flatten]
  apply congrArg List.sum
  apply List.map_congr_left
  intro size member
  exact (row size (by have inside := List.mem_range.mp member; omega)).symm

#print axioms c_count_index_bridge
end ReducibleFlow.Statement
