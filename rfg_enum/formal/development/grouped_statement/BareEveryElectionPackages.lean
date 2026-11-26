module
public import BareEveryElectionModels
public import ElevenBareUnpointedPackages
public import UnpointedWordPackages

@[expose] public section
namespace ReducibleFlow.Statement

/-- Entire functional equality, including the block's genuine derivative
and the zero-order branch, not only equality of selected coefficients. -/
theorem bare_every_block_tree_native (bound : Nat) :
    blockTreeIndex bareCompleteBlock bound=cUnpointedIndex bound := by
  rw [bare_complete_block_native]
  exact block_tree_index_native bound

theorem bare_every_word_fraction_native (word : List Nat) :
    bareEveryWordFraction word=cUnpointedWordFraction word := by
  unfold bareEveryWordFraction cUnpointedWordFraction cUnpointedCoefficient
  simp only [bare_every_block_tree_native]

theorem bare_every_word_count_native (word : List Nat) :
    bareEveryWordCount word=cUnpointedWordCount word :=
  congrArg Rat.num (bare_every_word_fraction_native word)

theorem bare_every_election_fixed_native (word : List Nat) :
    bareEveryElectionFixed word=cEveryElectionFixed word := by
  unfold bareEveryElectionFixed cEveryElectionFixed
  rw [show bareEveryWordCount=cUnpointedWordCount from funext bare_every_word_count_native]

theorem bare_every_election_numerator_native (loops : Bool) (n : Nat) :
    bareEveryElectionNumerator loops n=cEveryElectionNumerator loops n := by
  unfold bareEveryElectionNumerator cEveryElectionNumerator
  simp only [bare_every_election_fixed_native]

theorem bare_every_election_package : BareEveryElectionSpecification := by
  constructor
  · intro word
    rw [bare_every_word_fraction_native]
    exact compiled_every_election_package.integral word
  · intro word
    rw [bare_every_word_count_native]
    exact compiled_every_election_package.primitive word
  · exact compiled_every_election_package.ordinary
  · intro V finite action
    rw [bare_every_election_fixed_native]
    exact compiled_every_election_package.fixed V action
  · intro n loops
    rw [bare_every_election_numerator_native]
    exact compiled_every_election_package.classes n loops

end ReducibleFlow.Statement
