module
public import GammaInverseModels

/-! Exact mathematical inverse-contraction recurrence, including every block
choice and full returned payload. The source Counter representation is absent
from the new statement and appears only in these transport proofs.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem gamma_partition_census_bridge {V : Type} [Finite V]
    (vertices : FiniteListing V) (nodes : V → GammaNode)
    (periods : ∀ v, 0 < (nodes v).fst)
    (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d)
    (partition : Setoid V) (observe : List GammaNode → Int) :
    gammaPartitionCensus vertices nodes partition observe =
      weightedTableObservation (electionT2PartitionCounterSourceTable vertices nodes partition) observe := by
  letI : ∀ block : Quotient partition, Finite (GammaChoice (PartitionBlock partition block)) :=
    fun block => gamma_choice_finite _
  unfold gammaPartitionCensus
  rw [listing_sum (electionT2PartitionPhysicalChoicesListing vertices partition)]
  apply Eq.trans _
    (election_t2_partition_ENTIRE_ALL_positive_payload_independent_PHYSICAL_SOURCE_census_IS_complete_joint_COUNTER_table
      vertices nodes periods payloads partition observe)
  apply congrArg List.sum
  apply List.map_congr_left
  intro choices _
  unfold electionT2PartitionPhysicalChoiceSourceTerm
  rw [listing_product (quotientListing vertices partition)]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  exact gamma_block_coefficient_bridge (partitionBlockListing vertices partition block)
    (fun v => nodes v.val) (choices block) (fun v => periods v.val) (fun v => payloads v.val)

theorem gamma_cycle_term_bridge {V : Type} [Finite V]
    (vertices : FiniteListing V) (action : LabelIso V V) (base : V)
    (gamma : PermutationOrbit action → List Nat) :
    electionT2RootedGammaAllSelectedCensus vertices action gamma =
      gammaCycleTerm vertices action base gamma := by
  rw [election_t2_original_ALL_selected_ENTIRE_GAMMA_GRAPH_CENSUS_IS_COMPLETE_SOURCE_cycle_term
    vertices action base gamma]
  unfold gammaCycleTerm
  simp only [← listing_nat_card vertices,
    ← listing_nat_card (permutationOrbitListing vertices action), native_factorial_eq]

theorem gamma_inverse_sum_bridge {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat)
    (payloads : ∀ orbit d, d ∈ gamma orbit → 0 < d) :
    (letI := gamma_listing_finite (permutationOrbitListing vertices action);
      gammaInverseSum (permutationOrbitListing vertices action)
        (fun orbit => (finiteOrbitPeriod vertices action orbit, gamma orbit))
        electionT2NumericReturnedGammaSomeCensus) =
      electionT2OriginalFullGammaStrictPartitionRecurrenceSum vertices action gamma := by
  let cycles := permutationOrbitListing vertices action
  letI := gamma_listing_finite cycles
  unfold gammaInverseSum electionT2OriginalFullGammaStrictPartitionRecurrenceSum
  rw [listing_sum (subtypeListing (unrootedPartitionListing cycles)
    (fun partition => partition ≠ discretePartition (PermutationOrbit action)))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [gamma_partition_census_bridge cycles _
    (fun orbit => finite_orbit_period_positive vertices action orbit) payloads]
  simp only [cycles, AlternatingSign, ← listing_nat_card]

theorem gamma_partition_word_length {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    (gammaPartitionWord cycles nodes partition choices).length = Nat.card (Quotient partition) := by
  unfold gammaPartitionWord
  rw [List.length_map, ← listing_nat_card]

theorem gamma_partition_word_strictly_shorter {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (different : partition ≠ discretePartition I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    (gammaPartitionWord cycles nodes partition choices).length < Nat.card I := by
  rw [gamma_partition_word_length, listing_nat_card (quotientListing cycles partition),
    listing_nat_card cycles]
  exact election_t2_original_ENTIRE_NONDISCRETE_partition_HAS_strictly_FEWER_original_BLOCKS
    cycles partition different

theorem gamma_inverse_package : GammaInverseSpecification := by
  intro V finite vertices base action large gamma payloads
  have input :=
    election_t2_original_ENTIRE_arbitrary_GAMMA_INPUT_GRAPH_census_IS_same_canonical_numeric_SOURCE_sorted_state_operator
      vertices action gamma
  have recurrence :=
    election_t2_original_ENTIRE_full_GAMMA_INPUT_numeric_CENSUS_HAS_exact_INVERSE_CONTRACTION_recurrence_over_ALL_strictly_SHORTER_partition_COUNTER_states
      vertices base action (by simpa only [← listing_nat_card vertices] using large) gamma payloads
  have actual := input.trans recurrence
  rw [gamma_cycle_term_bridge vertices action base gamma,
    ← gamma_inverse_sum_bridge vertices action gamma payloads] at actual
  simpa only [AlternatingSign, ← listing_nat_card (permutationOrbitListing vertices action)] using actual

#print axioms gamma_inverse_package
#print axioms gamma_partition_word_strictly_shorter
end ReducibleFlow.Statement
