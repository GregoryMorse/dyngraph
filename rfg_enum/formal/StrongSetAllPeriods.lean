module
public import StrongSetAnchorSignedCounts
public import StrongClassDilationWeights
public import BlockOrbitPeriodDecomposition

@[expose] public section

/-! Every possible block period in the whole single-orbit graph family.
The bound follows from the actual finite partition, for arbitrary order. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

abbrev StrongSetSingleOrbitGraph (permutation : LabelIso V V) (anchor : V) (loops : Bool) :=
  {graph : StrongSetFixedGraph permutation loops //
    PartitionSingleBlockOrbit (strongSetFixedExtract graph).fst anchor}

def strongSetSingleOrbitGraphLabels (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    LabelIso (StrongSetSingleOrbitGraph permutation anchor loops)
      (StrongSetSingleOrbitPopulation permutation anchor loops) where
  forward graph := ⟨⟨(strongSetFixedExtract graph.val).fst, graph.property⟩, (strongSetFixedExtract graph.val).snd⟩
  backward population := by
    let data : StrongSetEquivariantData permutation loops := ⟨population.fst.val, population.snd⟩
    refine ⟨strongSetFixedReconstruct data, ?_⟩
    have parts := congrArg Sigma.fst (strong_set_covariant_atoms_roundtrip data)
    change PartitionSingleBlockOrbit (strongSetFixedExtract (strongSetFixedReconstruct data)).fst anchor
    rw [parts]
    exact population.fst.property
  left_inverse graph := Subtype.ext (strong_set_fixed_graph_roundtrip graph.val)
  right_inverse population := by
    have injective : ∀ (first second : StrongSetSingleOrbitPopulation permutation anchor loops),
        (Sigma.mk first.fst.val first.snd : StrongSetEquivariantData permutation loops) =
          Sigma.mk second.fst.val second.snd → first = second := by
      intro ⟨⟨firstPartition, firstProperty⟩, firstAtoms⟩ ⟨⟨secondPartition, secondProperty⟩, secondAtoms⟩ same
      change (Sigma.mk firstPartition firstAtoms : StrongSetEquivariantData permutation loops) =
        Sigma.mk secondPartition secondAtoms at same
      cases same
      rfl
    exact injective _ population
      (strong_set_covariant_atoms_roundtrip (Sigma.mk population.fst.val population.snd))

noncomputable def strongSetSingleOrbitGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    FiniteListing (StrongSetSingleOrbitGraph permutation anchor loops) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation) _

theorem strong_set_single_orbit_whole_literal_graph_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    finiteCardinality ⟨strongSetSingleOrbitGraphListing vertices permutation anchor loops⟩ =
      strongSetSingleOrbitCount vertices permutation anchor loops :=
  cardinality_bijection _ _ (strongSetSingleOrbitGraphLabels permutation anchor loops).forward
    (strongSetSingleOrbitGraphLabels permutation anchor loops).backward
    (strongSetSingleOrbitGraphLabels permutation anchor loops).left_inverse
    (strongSetSingleOrbitGraphLabels permutation anchor loops).right_inverse

theorem strong_set_anchor_whole_literal_graph_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    sccSourceDiscreteSignedCount vertices permutation loops =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          -(finiteCardinality ⟨strongSetSingleOrbitGraphListing (subtypeListing vertices selected.val.val)
            (invariantSubsetPermutation permutation selected.val) ⟨anchor, selected.property⟩ loops⟩ : Int) *
          sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) loops)).sum := by
  rw [strong_set_anchor_whole_signed_convolution vertices permutation anchor loops]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [strong_set_single_orbit_whole_literal_graph_count]

theorem strong_set_single_orbit_all_period_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    strongSetSingleOrbitCount vertices permutation anchor loops =
      NatPrefixSum vertices.elements.length (fun length =>
        exactStrongSingleOrbitNumber vertices permutation length anchor loops) := by
  rw [strong_set_single_orbit_count_partition_sum]
  have periods := single_block_orbit_period_weighted_sum vertices permutation anchor
    (fun partition => finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition⟩)
  refine periods.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact (exact_strong_single_orbit_whole_sum vertices permutation length.val anchor loops).symm

theorem strong_set_single_orbit_full_numeric_count (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (anchor : V) (loops : Bool) :
    finiteCardinality ⟨strongSetSingleOrbitGraphListing vertices permutation anchor loops⟩ =
      NatPrefixSum vertices.elements.length (numericStrongSingleOrbitContent loops profile) := by
  rw [strong_set_single_orbit_whole_literal_graph_count, strong_set_single_orbit_all_period_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact numeric_strong_single_orbit_content_model vertices cycles permutation sizes positive atlas profile same length.val anchor loops

theorem strong_set_single_orbit_whole_class_source_sum (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (anchor : V) (loops : Bool) :
    arithmeticCycleClassWeight profile *
      finiteCardinality ⟨strongSetSingleOrbitGraphListing vertices permutation anchor loops⟩ =
      NatPrefixSum vertices.elements.length (fun length =>
        let _ : Decidable (NumericCycleProfileDivisible profile (length + 1)) :=
          inferInstanceAs (Decidable (∀ index : Fin (profile.bound + 1),
            0 < profile.multiplicity index.val → length + 1 ∣ index.val))
        if NumericCycleProfileDivisible profile (length + 1) then
          nativeFactorialDilationFactor (numericCycleProfileWeight profile) (length + 1) *
            (arithmeticCycleClassWeight (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) *
              actualStrongProfileCount loops (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)))
        else 0) := by
  classical
  have cycleCount := numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same
  have nonempty : numericCycleProfileCycleCount profile ≠ 0 := by
    rw [cycleCount]
    exact Nat.ne_of_gt (finite_listing_positive cycles (atlas.labels.forward anchor).fst)
  rw [strong_set_single_orbit_full_numeric_count vertices cycles permutation sizes positive atlas profile same anchor loops]
  unfold NatPrefixSum
  rw [← sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  dsimp only
  by_cases divisible : NumericCycleProfileDivisible profile (length.val + 1)
  · rw [ite_eq_left divisible]
    exact strong_single_orbit_class_count_dilation loops profile length.val nonempty divisible
  · rw [ite_eq_right divisible]
    unfold numericStrongSingleOrbitContent
    rw [ite_eq_right nonempty, ite_eq_right divisible, Nat.mul_zero]

end ReducibleFlow.Formal

