module
public import ElectionFunctionalBridges

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem election_source_functional_both_modes (mode : ElectionSCCSourceMode)
    (word : List Nat) (observe : KeyObservation) :
    electionSourceFunctional electionOrdinarySourceWordContent
      (fun gamma => (electionSCCSourceWordCount mode gamma : Int)) word observe =
      weightedTableObservation (electionSCCBlocksSourceDictionary mode word) observe := by
  rw [electionSourceFunctional, electionSCCBlocksSourceDictionary,
    election_mixed_source_dictionary_ENTIRE_whole_observation, ← election_source_step_bridge]
  congr 1
  funext child observation
  by_cases smaller : child.sum < word.sum
  · simp only [smaller, dite_true]
    exact election_source_functional_both_modes mode child observation
  · simp only [smaller, dite_false, weightedTableObservation, List.map_nil, List.sum_nil]
termination_by word.sum

theorem election_assembly_functional_both_modes (mode : ElectionMode)
    (word : List Nat) (observe : KeyObservation) :
    electionAssemblyFunctional electionOrdinarySourceWordContent
      (fun gamma => (electionSCCSourceWordCount (electionPhysicalModeSCCSourceMode mode) gamma : Int)) word observe =
      weightedTableObservation (electionModeAssemblyDictionaryEvaluate mode word) observe := by
  rw [electionAssemblyFunctional, electionModeAssemblyDictionaryEvaluate,
    election_assembly_dictionary_ENTIRE_whole_observation, ← election_assembly_step_bridge]
  have blocks : electionSourceFunctional electionOrdinarySourceWordContent
      (fun gamma => (electionSCCSourceWordCount (electionPhysicalModeSCCSourceMode mode) gamma : Int)) =
      (fun child observation => weightedTableObservation (electionModeNativeSourceDictionary mode child) observation) := by
    funext child observation
    exact election_source_functional_both_modes (electionPhysicalModeSCCSourceMode mode) child observation
  rw [blocks]
  congr 1
  funext child observation
  by_cases smaller : child.sum < word.sum
  · simp only [smaller, dite_true]
    exact election_assembly_functional_both_modes mode child observation
  · simp only [smaller, dite_false, weightedTableObservation, List.map_nil, List.sum_nil]
termination_by word.sum

theorem election_fixed_functional_both_modes (mode : ElectionMode) (word : List Nat) :
    electionFixedFunctional electionOrdinarySourceWordContent
      (fun gamma => (electionSCCSourceWordCount (electionPhysicalModeSCCSourceMode mode) gamma : Int)) word =
      electionModeFixedDictionaryEvaluate mode word := by
  rw [electionFixedFunctional, election_assembly_functional_both_modes]
  unfold weightedTableObservation electionModeFixedDictionaryEvaluate
  simp only [Int.mul_one]

#print axioms election_fixed_functional_both_modes
end ReducibleFlow.Statement
