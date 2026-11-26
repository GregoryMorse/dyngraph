module
public import StrongSetMonodromy

@[expose] public section

/-! Whole signed SET product uses actual nonempty Strong graphs invariant
under each physical return permutation. Its native inverse getter is exact. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem strong_set_atom_fixed_iff (permutation : LabelIso V V) {loops : Bool} (atom : StrongSetAtom V loops) :
    strongSetTransportAtom permutation atom = atom ↔ PermutationInvariant permutation atom.val := by
  constructor
  · intro same a b
    have edge := congrArg (fun graph => graph.val (permutation.forward a) (permutation.forward b)) same
    change atom.val (permutation.backward (permutation.forward a))
      (permutation.backward (permutation.forward b)) = atom.val (permutation.forward a) (permutation.forward b) at edge
    rw [permutation.left_inverse, permutation.left_inverse] at edge
    exact Iff.of_eq edge
  · intro invariant
    apply Subtype.ext
    funext a b
    apply propext
    have edge := invariant (permutation.backward a) (permutation.backward b)
    rw [permutation.right_inverse, permutation.right_inverse] at edge
    exact edge

abbrev StrongSetInvariantAtom (permutation : LabelIso V V) (loops : Bool) :=
  {atom : StrongSetAtom V loops // PermutationInvariant permutation atom.val}

def strongSetReturnInvariantLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso (StrongSetReturnFixed permutation loops) (StrongSetInvariantAtom permutation loops) where
  forward atom := ⟨atom.val, (strong_set_atom_fixed_iff permutation atom.val).mp atom.property⟩
  backward atom := ⟨atom.val, (strong_set_atom_fixed_iff permutation atom.val).mpr atom.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def strongSetInvariantAtomListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) : FiniteListing (StrongSetInvariantAtom permutation loops) :=
  rootedGraphInvariantListing vertices (fun E => Strong E ∧ sccSourceLoopFamily loops E) permutation

noncomputable def strongSetOrbitInvariantAtomLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) :
    LabelIso (StrongSetOrbitFamily vertices partition loops orbit)
      (StrongSetInvariantAtom (strongSetOrbitReturn vertices partition orbit) loops) :=
  (strongSetOrbitMonodromyLabels vertices partition loops orbit).trans
    (strongSetReturnInvariantLabels (strongSetOrbitReturn vertices partition orbit) loops)

theorem strong_set_actual_orbit_monodromy_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) :
    finiteCardinality ⟨strongSetOrbitFamilyListing vertices partition loops orbit⟩ =
      finiteCardinality ⟨strongSetInvariantAtomListing
        (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (strongSetOrbitReturn vertices partition orbit) loops⟩ :=
  cardinality_bijection _ _ (strongSetOrbitInvariantAtomLabels vertices partition loops orbit).forward
    (strongSetOrbitInvariantAtomLabels vertices partition loops orbit).backward
    (strongSetOrbitInvariantAtomLabels vertices partition loops orbit).left_inverse
    (strongSetOrbitInvariantAtomLabels vertices partition loops orbit).right_inverse

noncomputable def strongSetMonodromyPartitionProduct (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) : Nat :=
  ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
    finiteCardinality ⟨strongSetInvariantAtomListing
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit) loops⟩)).prod

theorem strong_set_whole_actual_monodromy_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :
    finiteCardinality ⟨strongSetAtomSectionListing vertices partition loops⟩ =
      strongSetMonodromyPartitionProduct vertices partition loops := by
  have rows := congrArg List.prod (List.map_congr_left
    (l := (equivariantPartitionBlockOrbitListing vertices partition).elements)
    (fun orbit _ => strong_set_actual_orbit_monodromy_count vertices partition loops orbit))
  exact (strong_set_whole_orbit_product vertices partition loops).trans rows

theorem strong_set_whole_signed_monodromy_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    sccSourceDiscreteSignedCount vertices permutation loops =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        AlternatingSign (strongSetBlockOrbitCount vertices partition) *
          (strongSetMonodromyPartitionProduct vertices partition loops : Int))).sum := by
  have rows := congrArg List.sum (List.map_congr_left
    (l := (equivariantSetPartitionListing vertices permutation).elements) (fun partition _ =>
      congrArg (fun n : Nat => AlternatingSign (strongSetBlockOrbitCount vertices partition) * (n : Int))
        (strong_set_whole_actual_monodromy_product vertices partition loops)))
  exact (strong_set_whole_signed_section_count vertices permutation loops).trans rows

theorem strong_set_actual_monodromy_native_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (partition : CyclePartition row) :
    ggfDictionaryLookup ((ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile row partition) : Int) *
        ((equivariantSetPartitionListing
          (numericCycleProfileVertexListing (cyclePartitionNumericProfile row partition))
          (numericCycleProfilePermutation (cyclePartitionNumericProfile row partition))).elements.map (fun blocks =>
            AlternatingSign (strongSetBlockOrbitCount
              (numericCycleProfileVertexListing (cyclePartitionNumericProfile row partition)) blocks) *
              (strongSetMonodromyPartitionProduct
                (numericCycleProfileVertexListing (cyclePartitionNumericProfile row partition)) blocks loops : Int))).sum := by
  rw [ggf_source_inverse_actual_scc_profile_getter loops bound row bounded partition]
  exact congrArg (fun value : Int =>
    (arithmeticCycleClassWeight (cyclePartitionNumericProfile row partition) : Int) * value)
    (strong_set_whole_signed_monodromy_count
      (numericCycleProfileVertexListing (cyclePartitionNumericProfile row partition))
      (numericCycleProfilePermutation (cyclePartitionNumericProfile row partition)) loops)

/-- The return-fixed Strong atom is on an actual nonempty base block. -/
theorem strong_set_monodromy_base_nonempty {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (orbit : StrongSetBlockOrbit partition) :
    Nonempty (PartitionBlock partition.val (strongSetOrbitBase partition orbit)) :=
  strong_set_block_nonempty partition.val _

end ReducibleFlow.Formal

