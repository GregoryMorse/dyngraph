module
public import StrongSetSections
public import GgfInverseSccModel
public import SccSignedCutProducts
public import FixedMarkedSinkCounting

@[expose] public section

/-! Whole actual signed SCC count as a SET of nonempty strong blocks.
The sign is per orbit of blocks under the actual permutation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def strongSetBlockOrbitCount (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  (equivariantPartitionBlockOrbitListing vertices partition).elements.length

theorem strong_set_extract_orbit_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} {loops : Bool} (graph : StrongSetFixedGraph permutation loops) :
    sccSourceGraphOrbitCount vertices permutation graph.val.val graph.property =
      strongSetBlockOrbitCount vertices (strongSetFixedExtract graph).fst := by
  let labels := equivariantOrbitLabels (LabelIso.identity (Component graph.val.val))
    (sccSourceComponentPermutation permutation graph.val.val graph.property)
    (equivariantPartitionBlockPermutation (strongSetFixedExtract graph).fst)
    (by
      intro C
      induction C using Quotient.inductionOn with
      | h _ => rfl)
  exact bijection_listing_length (sccSourceOrbitListing vertices permutation graph.val.val graph.property)
    (equivariantPartitionBlockOrbitListing vertices (strongSetFixedExtract graph).fst)
    labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem strong_set_whole_signed_reindex (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    sccSourceDiscreteSignedCount vertices permutation loops =
      ((strongSetEquivariantDataListing vertices permutation loops).elements.map (fun data =>
        AlternatingSign (strongSetBlockOrbitCount vertices data.fst))).sum :=
  weighted_sum_relabel_integer
    (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation)
    (strongSetEquivariantDataListing vertices permutation loops)
    (strongSetFixedLabels permutation loops) _ _
    (fun graph => congrArg AlternatingSign (strong_set_extract_orbit_count vertices graph))

theorem strong_set_whole_signed_partition_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    sccSourceDiscreteSignedCount vertices permutation loops =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        AlternatingSign (strongSetBlockOrbitCount vertices partition) *
          (finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition⟩ : Int))).sum := by
  have sigmaSum := weighted_sigma_sum_integer (equivariantSetPartitionListing vertices permutation)
    (strongSetCovariantAtomsListing vertices loops)
    (fun data : StrongSetEquivariantData permutation loops =>
      AlternatingSign (strongSetBlockOrbitCount vertices data.fst))
  have rowSums := congrArg List.sum (List.map_congr_left
    (l := (equivariantSetPartitionListing vertices permutation).elements)
    (fun partition _ => finite_listing_constant_integer
      (strongSetCovariantAtomsListing vertices loops partition)
      (AlternatingSign (strongSetBlockOrbitCount vertices partition))))
  exact (strong_set_whole_signed_reindex vertices permutation loops).trans (sigmaSum.trans rowSums)


theorem strong_set_whole_signed_section_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    sccSourceDiscreteSignedCount vertices permutation loops =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        AlternatingSign (strongSetBlockOrbitCount vertices partition) *
          (finiteCardinality ⟨strongSetAtomSectionListing vertices partition loops⟩ : Int))).sum := by
  have rows := congrArg List.sum (List.map_congr_left
    (l := (equivariantSetPartitionListing vertices permutation).elements) (fun partition _ =>
      congrArg (fun n : Nat => AlternatingSign (strongSetBlockOrbitCount vertices partition) * (n : Int))
        (strong_set_actual_section_cardinality vertices partition loops)))
  exact (strong_set_whole_signed_partition_count vertices permutation loops).trans rows

theorem strong_set_actual_inverse_native_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (partition : CyclePartition row) :
    ggfDictionaryLookup ((ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile row partition) : Int) *
        ((equivariantSetPartitionListing
          (numericCycleProfileVertexListing (cyclePartitionNumericProfile row partition))
          (numericCycleProfilePermutation (cyclePartitionNumericProfile row partition))).elements.map (fun blocks =>
            AlternatingSign (strongSetBlockOrbitCount
              (numericCycleProfileVertexListing (cyclePartitionNumericProfile row partition)) blocks) *
              (finiteCardinality ⟨strongSetAtomSectionListing
                (numericCycleProfileVertexListing (cyclePartitionNumericProfile row partition)) blocks loops⟩ : Int))).sum := by
  rw [ggf_source_inverse_actual_scc_profile_getter loops bound row bounded partition]
  exact congrArg (fun value : Int =>
    (arithmeticCycleClassWeight (cyclePartitionNumericProfile row partition) : Int) * value)
    (strong_set_whole_signed_section_count
      (numericCycleProfileVertexListing (cyclePartitionNumericProfile row partition))
      (numericCycleProfilePermutation (cyclePartitionNumericProfile row partition)) loops)

/-- Every atom in this full SET representation has a physical vertex.
The vacuous Strong graph on an empty carrier is never an atom here. -/
theorem strong_set_all_actual_atoms_nonempty {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetEquivariantData permutation loops) (C : Quotient data.fst.val) :
    Nonempty (PartitionBlock data.fst.val C) := strong_set_block_nonempty data.fst.val C

end ReducibleFlow.Formal

