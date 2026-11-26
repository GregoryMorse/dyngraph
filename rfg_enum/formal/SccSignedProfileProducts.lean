module
public import SccSignedProfileCounts
public import GgfProfileConvolutionExports

@[expose] public section

/-! Every actual graph/permutation/subset at a profile pair contributes
the full signed-left/class/binomial/native-D/cross coefficient. The
complete merged operator is identified with ALL such weighted graphs. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def sccSourceProfileProductFixed (loops : Bool) (left right : NumericCycleProfile) : Int :=
  sccSourceProfileFixedSigned loops left *
    (2 ^ unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord right) : Nat) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord right) : Nat)

theorem scc_source_profile_fixed_signed_product (vertices : FiniteListing V) (selected : V → Prop)
    (loops : Bool) (left right : NumericCycleProfile)
    (permutation : GgfCutProfilePermutation vertices selected left right) :
    ((rootedGraphInvariantListing vertices
      (GgfCutFamily selected (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation.val.val).elements.map
      (fun graph => sccSourceSelectedGraphSign vertices permutation.val.val loops
        ⟨ggfCutPermutationSelected permutation.val, graph⟩)).sum =
      sccSourceProfileProductFixed loops left right := by
  let mark := ggfCutPermutationSelected permutation.val
  let leftAtlas := ggfNumericProfileAtlas (subtypeListing vertices selected)
    (ggfCutPermutationSplit permutation.val).fst left permutation.property.1
  let rightAtlas := ggfNumericProfileAtlas (subtypeListing vertices (fun v => ¬ selected v))
    (ggfCutPermutationSplit permutation.val).snd right permutation.property.2
  have factor := scc_source_selected_whole_native_factors vertices permutation.val.val loops mark
    (numericCycleProfileIndexListing left) (numericCycleProfileIndexListing right)
    (numericCycleProfileIndexLength left) (numeric_cycle_profile_index_positive left)
    (numericCycleProfileIndexLength right) (numeric_cycle_profile_index_positive right) leftAtlas rightAtlas
  have first := scc_source_profile_fixed_signed_count (subtypeListing vertices selected)
    (ggfCutPermutationSplit permutation.val).fst loops left permutation.property.1
  change ((rootedGraphInvariantListing vertices
      (GgfCutFamily selected (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) permutation.val.val).elements.map
      (fun graph => sccSourceSelectedGraphSign vertices permutation.val.val loops ⟨mark, graph⟩)).sum =
    sccSourceDiscreteSignedCount (subtypeListing vertices selected) (ggfCutPermutationSplit permutation.val).fst loops *
      (2 ^ unrestrictedGraphCycleExponent loops (unrestrictedCycleProfileWord right) : Nat) *
      (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord right) : Nat) at factor
  rw [first] at factor
  exact factor.trans (by
    unfold sccSourceProfileProductFixed
    rw [unrestricted_graph_source_exponent_model])

noncomputable def sccSourceProfileProductListing (vertices : FiniteListing V)
    (loops : Bool) (left right : NumericCycleProfile) :=
  sigmaListing (ggfSizedCutProfilePermutationListing vertices left right) (fun data =>
    rootedGraphInvariantListing vertices
      (GgfCutFamily data.fst.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) data.snd.val.val)

noncomputable def sccSourceProfileProductWeight (vertices : FiniteListing V)
    (loops : Bool) (left right : NumericCycleProfile)
    (data : Sigma (fun pair : Sigma (fun selected : {selected : V → Prop //
      selectionSize vertices.elements selected = numericCycleProfileWeight left} =>
        GgfCutProfilePermutation vertices selected.val left right) =>
      {graph : GgfCutGraph pair.fst.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops) //
        PermutationInvariant pair.snd.val.val graph.val})) : Int :=
  sccSourceSelectedGraphSign vertices data.fst.snd.val.val loops ⟨ggfCutPermutationSelected data.fst.snd.val, data.snd⟩

noncomputable def sccSourceProfileProductCell (n : Nat) (loops : Bool) (left right : NumericCycleProfile) : Int :=
  (Binomial n (numericCycleProfileWeight left) : Int) * sccSourceProfileSignedCell loops left *
    (unrestrictedGraphCICell loops right : Nat) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord right) : Nat)

theorem scc_source_profile_whole_signed_product (vertices : FiniteListing V)
    (loops : Bool) (left right : NumericCycleProfile)
    (size : vertices.elements.length = numericCycleProfileWeight left + numericCycleProfileWeight right) :
    ((sccSourceProfileProductListing vertices loops left right).elements.map
      (sccSourceProfileProductWeight vertices loops left right)).sum =
      sccSourceProfileProductCell vertices.elements.length loops left right := by
  let pairs := ggfSizedCutProfilePermutationListing vertices left right
  have expanded := weighted_sigma_sum_integer pairs (fun data =>
    rootedGraphInvariantListing vertices
      (GgfCutFamily data.fst.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) data.snd.val.val)
    (sccSourceProfileProductWeight vertices loops left right)
  have rows := congrArg List.sum (List.map_congr_left (l := pairs.elements)
    (fun data _ => scc_source_profile_fixed_signed_product vertices data.fst.val loops left right data.snd))
  refine expanded.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ pairs,
    ggf_sized_cut_profile_binomial_factor vertices left right size]
  unfold sccSourceProfileProductFixed sccSourceProfileProductCell sccSourceProfileSignedCell unrestrictedGraphCICell
  simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

noncomputable def sccSourceSignedProfileSeries (loops : Bool) : GgfProfileSeries :=
  fun n partition => sccSourceProfileSignedCell loops (cyclePartitionNumericProfile n partition)

theorem scc_source_complete_merged_profile_count (loops : Bool) (n : Nat) (key : List Nat) :
    ggfProfileConvolution (sccSourceSignedProfileSeries loops) (ggfUnrestrictedProfileSeries loops) n key =
      IntPrefixSum (n + 1) (fun i =>
        ((oeisArithmeticCyclePartitionListing (n - i)).elements.map (fun rightPartition =>
          ((oeisArithmeticCyclePartitionListing i).elements.map (fun leftPartition =>
            if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile i leftPartition) ++
                unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - i) rightPartition)) = key then
              ((sccSourceProfileProductListing (finListing n) loops
                (cyclePartitionNumericProfile i leftPartition)
                (cyclePartitionNumericProfile (n - i) rightPartition)).elements.map
                (sccSourceProfileProductWeight (finListing n) loops
                  (cyclePartitionNumericProfile i leftPartition)
                  (cyclePartitionNumericProfile (n - i) rightPartition))).sum
            else 0)).sum)).sum) := by
  unfold ggfProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightPartition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftPartition _
  split
  · have size : (finListing n).elements.length =
        numericCycleProfileWeight (cyclePartitionNumericProfile i.val leftPartition) +
          numericCycleProfileWeight (cyclePartitionNumericProfile (n - i.val) rightPartition) := by
      rw [fin_listing_length, cycle_partition_numeric_profile_weight, cycle_partition_numeric_profile_weight]
      have within := i.isLt
      omega
    rw [scc_source_profile_whole_signed_product (finListing n) loops _ _ size]
    unfold sccSourceSignedProfileSeries ggfUnrestrictedProfileSeries sccSourceProfileProductCell
    rw [fin_listing_length, cycle_partition_numeric_profile_weight]
    simp only [Int.mul_assoc, Int.mul_left_comm]
  · rfl

end ReducibleFlow.Formal

