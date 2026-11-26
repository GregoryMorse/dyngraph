module
public import ElectionFunctionalModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem election_source_step_bridge (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) (observe : KeyObservation) :
    electionSourceStep ordinary valid (fun child observation => weightedTableObservation (blocks child) observation)
      word observe = electionMixedSourceDictionaryLoopValue ordinary valid blocks word observe := by
  rfl

theorem election_assembly_step_bridge (blocks children : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat) (observe : KeyObservation) :
    electionAssemblyStep (fun child observation => weightedTableObservation (blocks child) observation)
      (fun child observation => weightedTableObservation (children child) observation) word observe =
      electionAssemblyDictionaryLoopValue blocks children word observe := by
  rfl

theorem election_source_functional_model (word : List Nat) (observe : KeyObservation) :
    electionSourceFunctional electionOrdinarySourceWordContent
      (fun gamma => (electionAllValidSourceWordCount gamma : Int)) word observe =
      weightedTableObservation (electionMixedSourceDictionaryEvaluate word) observe := by
  rw [electionSourceFunctional, electionMixedSourceDictionaryEvaluate,
    election_mixed_source_dictionary_ENTIRE_whole_observation, ← election_source_step_bridge]
  congr 1
  funext child observation
  by_cases smaller : child.sum < word.sum
  · simp only [smaller, dite_true]
    exact election_source_functional_model child observation
  · simp only [smaller, dite_false, weightedTableObservation, List.map_nil, List.sum_nil]
termination_by word.sum

theorem election_assembly_functional_model (word : List Nat) (observe : KeyObservation) :
    electionAssemblyFunctional electionOrdinarySourceWordContent
      (fun gamma => (electionAllValidSourceWordCount gamma : Int)) word observe =
      weightedTableObservation (electionAssemblyDictionaryEvaluate word) observe := by
  rw [electionAssemblyFunctional, electionAssemblyDictionaryEvaluate,
    election_assembly_dictionary_ENTIRE_whole_observation, ← election_assembly_step_bridge]
  have blocks : electionSourceFunctional electionOrdinarySourceWordContent
      (fun gamma => (electionAllValidSourceWordCount gamma : Int)) =
      (fun child observation => weightedTableObservation (electionMixedSourceDictionaryEvaluate child) observation) := by
    funext child observation
    exact election_source_functional_model child observation
  rw [blocks]
  congr 1
  funext child observation
  by_cases smaller : child.sum < word.sum
  · simp only [smaller, dite_true]
    exact election_assembly_functional_model child observation
  · simp only [smaller, dite_false, weightedTableObservation, List.map_nil, List.sum_nil]
termination_by word.sum

theorem election_fixed_functional_model (word : List Nat) :
    electionFixedFunctional electionOrdinarySourceWordContent
      (fun gamma => (electionAllValidSourceWordCount gamma : Int)) word = electionFixedDictionaryEvaluate word := by
  rw [electionFixedFunctional, election_assembly_functional_model]
  unfold weightedTableObservation electionFixedDictionaryEvaluate
  simp only [Int.mul_one]

#print axioms election_source_functional_model
#print axioms election_assembly_functional_model
end ReducibleFlow.Statement
