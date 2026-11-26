module
public import GammaWordRecurrencePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

theorem gamma_word_indices (word : List GammaNode) :
    (finListing word.length).elements.map (fun i => word[i.val]) = word := by
  simp only [finListing,List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_getElem]

theorem gamma_word_physical_card (word : List GammaNode) :
    Nat.card (CyclicAtlasVertex (fun i : Fin word.length => (word[i.val]).fst)) =
      (word.map Prod.fst).sum := by
  rw [listing_nat_card (cyclicAtlasVertexListing (finListing word.length) _),
    cyclic_atlas_vertex_listing_length]
  have indexed := congrArg (fun items : List GammaNode => items.map Prod.fst) (gamma_word_indices word)
  simpa only [List.map_map,Function.comp_def] using congrArg List.sum indexed

/-- The closed cycle factor uses only the original word's periods and
payload lengths, even when periods or payloads repeat. -/
theorem gamma_atlas_cycle_word (root : GammaNode) (rest : List GammaNode)
    (valid : GammaWordValid (root::rest)) :
    let word := root::rest
    let sizes := fun i : Fin word.length => (word[i.val]).fst
    let positive := fun i : Fin word.length => (valid _ (List.getElem_mem i.isLt)).1
    let action := cyclicAtlasPermutation sizes positive
    let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]).snd
    gammaPhysicalCycle action (cyclicAtlasOrigin sizes positive 0) payload = gammaWordCycle word := by
  dsimp only
  let word := root::rest
  let sizes := fun i : Fin word.length => (word[i.val]).fst
  let positive := fun i : Fin word.length => (valid _ (List.getElem_mem i.isLt)).1
  let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
  let action := cyclicAtlasPermutation sizes positive
  let labels := cyclicAtlasOrbitIndexLabels sizes positive
  let payload := fun orbit => (word[(labels.forward orbit).val]).snd
  let cycles := permutationOrbitListing vertices action
  have period : ∀ orbit, gammaPeriod action orbit = sizes (labels.forward orbit) := by
    intro orbit
    exact (gamma_period_bridge vertices action orbit).trans
      (election_t2_canonical_ENTIRE_actual_root_PERIOD_IS_original_index_SIZE
        (finListing word.length) sizes positive orbit)
  have basePeriod : gammaPeriod action (permutationOrbitOf action (cyclicAtlasOrigin sizes positive 0)) = root.fst := by
    rw [period]
    rfl
  have orbitCard : Nat.card (PermutationOrbit action) = word.length :=
    (listing_nat_card cycles).trans
      ((permutation_orbit_listing_length_atlas vertices (finListing word.length) action sizes positive
        ⟨LabelIso.identity _,fun _ => rfl⟩).trans (fin_listing_length word.length))
  have subsets : populationProduct (fun orbit : PermutationOrbit action => 2 ^ (payload orbit).length - 1) =
      (word.map (fun node => 2 ^ node.snd.length - 1)).prod := by
    rw [listing_product cycles]
    apply (weighted_product_relabel cycles (finListing word.length) labels
      (fun orbit => 2 ^ (payload orbit).length - 1)
      (fun i => 2 ^ (word[i.val]).snd.length - 1) (fun _ => rfl)).trans
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun items : List GammaNode => (items.map (fun node => 2 ^ node.snd.length - 1)).prod)
        (gamma_word_indices word)
  have uniform : (∀ orbit, sizes (labels.forward orbit) = root.fst) ↔
      ∀ node ∈ word, node.fst = root.fst := by
    constructor
    · intro same node member
      obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp member
      simpa only [labels.right_inverse] using same (labels.backward ⟨i,bound⟩)
    · intro same orbit
      exact same _ (List.getElem_mem (labels.forward orbit).isLt)
  change gammaPhysicalCycle action (cyclicAtlasOrigin sizes positive 0) payload = gammaWordCycle word
  unfold gammaPhysicalCycle
  rw [gamma_word_physical_card word,orbitCard,subsets,basePeriod]
  simp only [period]
  rw [uniform]
  simp only [word,gammaWordCycle,List.length_cons,Nat.add_sub_cancel]

/-- Complete inverse contraction on the original period/payload positions.
The arithmetic right side contains neither a physical permutation action
nor a graph population; repeated occurrences and all partition blocks remain. -/
theorem gamma_word_recurrence (word : List GammaNode) (valid : GammaWordValid word)
    (large : 2 ≤ (word.map Prod.fst).sum) :
    gammaNumericCensus word = (-1 : Int) ^ (word.length+1) * gammaWordCycle word +
      gammaWordAssembly word (gammaWordInverseObservation word.length gammaNumericCensus) := by
  cases word with
  | nil => simp only [List.map_nil,List.sum_nil] at large; omega
  | cons root rest =>
    let word := root::rest
    let sizes := fun i : Fin word.length => (word[i.val]).fst
    let positive := fun i : Fin word.length => (valid _ (List.getElem_mem i.isLt)).1
    let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
    let action := cyclicAtlasPermutation sizes positive
    let labels := cyclicAtlasOrbitIndexLabels sizes positive
    let payload := fun orbit => (word[(labels.forward orbit).val]).snd
    have actualLarge : 2 ≤ Nat.card (CyclicAtlasVertex sizes) := by
      rw [gamma_word_physical_card word]
      exact large
    have orbitCard : Nat.card (PermutationOrbit action) = word.length :=
      (listing_nat_card (permutationOrbitListing vertices action)).trans
        ((permutation_orbit_listing_length_atlas vertices (finListing word.length) action sizes positive
          ⟨LabelIso.identity _,fun _ => rfl⟩).trans (fin_listing_length word.length))
    have equation := gamma_physical_package.recurrence _ vertices (cyclicAtlasOrigin sizes positive 0)
      action actualLarge payload (fun orbit => (valid _ (List.getElem_mem (labels.forward orbit).isLt)).2.2)
    rw [orbitCard,gamma_atlas_cycle_word root rest valid,gamma_atlas_inverse_sum_word word valid] at equation
    change gammaNumericCensus word = _
    unfold gammaNumericCensus
    rw [dite_eq_left positive]
    exact equation

end ReducibleFlow.Statement
