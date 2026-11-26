module
public import GammaWordRecurrenceModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

theorem gamma_word_assembly_bridge (word : List GammaNode)
    (periods : ∀ node ∈ word, 0 < node.fst)
    (payloads : ∀ node ∈ word, ∀ d ∈ node.snd, 0 < d)
    (observe : List GammaNode → Int) :
    gammaWordAssembly word observe = electionT2NumericFullPartitionCounterSourceCensus word observe := by
  unfold gammaWordAssembly electionT2NumericFullPartitionCounterSourceCensus
    electionT2FullPartitionCounterSourceCensus
  rw [listing_sum (unrootedPartitionListing (finListing word.length))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact gamma_partition_census_bridge (finListing word.length) (fun i => word[i.val])
    (fun i => periods _ (List.getElem_mem i.isLt))
    (fun i => payloads _ (List.getElem_mem i.isLt)) partition observe

theorem gamma_word_inverse_observation_bridge (total : Nat) :
    gammaWordInverseObservation total gammaNumericCensus = electionT2GammaInverseAssemblyValue total := by
  funext word
  simp only [gammaWordInverseObservation, electionT2GammaInverseAssemblyValue,
    AlternatingSign, gamma_numeric_census_bridge]

theorem gamma_numeric_census_permutation (first second : List GammaNode) (same : first.Perm second) :
    gammaNumericCensus first = gammaNumericCensus second := by
  simpa only [gamma_numeric_census_bridge] using
    election_t2_numeric_GAMMA_WORD_ENTIRE_genuine_census_preserves_ALL_complete_WORD_permutations first second same

/-- The whole signed inverse sum can be evaluated on the original word
positions, rather than reconstructing its physical cyclic atlas. -/
theorem gamma_atlas_inverse_sum_word (word : List GammaNode)
    (valid : GammaWordValid word) :
    let sizes := fun i : Fin word.length => (word[i.val]).fst
    let positive := fun i : Fin word.length => (valid _ (List.getElem_mem i.isLt)).1
    let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
    let action := cyclicAtlasPermutation sizes positive
    let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]).snd
    gammaInverseSum (permutationOrbitListing vertices action)
      (fun orbit => (gammaPeriod action orbit, payload orbit)) gammaNumericCensus =
      gammaWordAssembly word (gammaWordInverseObservation word.length gammaNumericCensus) := by
  dsimp only
  let sizes := fun i : Fin word.length => (word[i.val]).fst
  let positive := fun i : Fin word.length => (valid _ (List.getElem_mem i.isLt)).1
  let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
  let action := cyclicAtlasPermutation sizes positive
  let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]).snd
  let cycles := permutationOrbitListing vertices action
  let labels := cyclicAtlasOrbitIndexLabels sizes positive
  have length : cycles.elements.length = word.length :=
    (permutation_orbit_listing_length_atlas vertices (finListing word.length) action sizes positive
      ⟨LabelIso.identity _,fun _ => rfl⟩).trans (fin_listing_length word.length)
  have values : ∀ orbit, (finiteOrbitPeriod vertices action orbit,payload orbit) = word[(labels.forward orbit).val] := by
    intro orbit
    apply Prod.ext
    · exact election_t2_canonical_ENTIRE_actual_root_PERIOD_IS_original_index_SIZE
        (finListing word.length) sizes positive orbit
    · rfl
  have payloadPositive : ∀ orbit d, d ∈ payload orbit → 0 < d :=
    fun orbit => (valid _ (List.getElem_mem (labels.forward orbit).isLt)).2.2
  have inverse := gamma_inverse_sum_bridge vertices action payload payloadPositive
  have numeric : gammaNumericCensus = electionT2NumericReturnedGammaSomeCensus :=
    funext gamma_numeric_census_bridge
  simp only [← gamma_period_bridge vertices] at inverse
  rw [← numeric] at inverse
  change gammaInverseSum cycles (fun orbit => (gammaPeriod action orbit,payload orbit)) gammaNumericCensus = _
  rw [inverse,
    election_t2_original_ENTIRE_full_GAMMA_STRICT_partition_recurrence_IS_complete_ASSEMBLY_with_exact_input_stratum_skipped]
  change electionT2FullPartitionCounterSourceCensus cycles
    (fun orbit => (finiteOrbitPeriod vertices action orbit,payload orbit))
    (electionT2GammaInverseAssemblyValue cycles.elements.length) = _
  rw [length]
  rw [election_t2_actual_FULL_PARTITION_COUNTER_ENTIRE_GAMMA_census_relabels_BOTH_complete_original_PHYSICAL_populations
    cycles (finListing word.length) labels _ (fun i => word[i.val]) values
    (fun orbit => finite_orbit_period_positive vertices action orbit) payloadPositive
    (electionT2GammaInverseAssemblyValue word.length)
    (election_t2_GAMMA_inverse_ASSEMBLY_observation_preserves_EVERY_complete_WORD_permutation word.length)]
  rw [gamma_word_assembly_bridge word (fun node member => (valid node member).1)
    (fun node member => (valid node member).2.2), gamma_word_inverse_observation_bridge]
  rfl

end ReducibleFlow.Statement
