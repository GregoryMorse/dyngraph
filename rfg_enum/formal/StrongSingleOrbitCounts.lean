module
public import SingleOrbitStrongCoordinates
public import SingleBlockOrbitAnchorIndependence
public import NormalizedCycleAtlasContribution

@[expose] public section

/-! Exact full single-block-orbit Strong populations and their genuine
phase factor, independent of the anchor and without any header guard. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

abbrev ExactStrongSingleOrbitPopulation (permutation : LabelIso V V) (length : Nat) (anchor : V) (loops : Bool) :=
  Sigma (fun partition : ExactSingleBlockOrbitPartition permutation length anchor =>
    StrongSetCovariantAtoms partition.val loops)

noncomputable def exactStrongSingleOrbitPopulationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) (loops : Bool) :
    FiniteListing (ExactStrongSingleOrbitPopulation permutation length anchor loops) :=
  sigmaListing (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition => strongSetCovariantAtomsListing vertices loops partition.val)

noncomputable def exactStrongSingleOrbitNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) (loops : Bool) : Nat :=
  finiteCardinality ⟨exactStrongSingleOrbitPopulationListing vertices permutation length anchor loops⟩

theorem exact_strong_single_orbit_whole_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) (loops : Bool) :
    exactStrongSingleOrbitNumber vertices permutation length anchor loops =
      ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
        finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition.val⟩)).sum :=
  cardinality_sigma (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition => ⟨strongSetCovariantAtomsListing vertices loops partition.val⟩)
    ⟨exactStrongSingleOrbitPopulationListing vertices permutation length anchor loops⟩

theorem exact_strong_single_orbit_anchor_independent (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (first second : V) (loops : Bool) :
    exactStrongSingleOrbitNumber vertices permutation length first loops =
      exactStrongSingleOrbitNumber vertices permutation length second loops := by
  have sums := weighted_sum_relabel (exactSingleBlockOrbitListing vertices permutation length first)
    (exactSingleBlockOrbitListing vertices permutation length second)
    (exactSingleBlockOrbitAnchorLabels permutation length first second)
    (fun partition => finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition.val⟩)
    (fun partition => finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition.val⟩)
    (fun _ => rfl)
  exact (exact_strong_single_orbit_whole_sum vertices permutation length first loops).trans
    (sums.trans (exact_strong_single_orbit_whole_sum vertices permutation length second loops).symm)

theorem exact_strong_single_orbit_cycle_formula {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (loops : Bool) :
    exactStrongSingleOrbitNumber vertices permutation length
      (atlas.labels.backward (orbitCycleOrigin length sizes 0)) loops =
      (length + 1) ^ slots * finiteCardinality ⟨strongSetInvariantAtomListing
        (returnCycleVertexListing sizes) (returnCyclePermutation sizes) loops⟩ := by
  let anchor := atlas.labels.backward (orbitCycleOrigin length sizes 0)
  let labels := exactSingleBlockOrbitLabels permutation length anchor
  have reindexed := weighted_sum_relabel (exactSingleBlockOrbitListing vertices permutation length anchor)
    (singleOrbitPartitionListing permutation length sizes atlas) labels
    (fun partition => finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition.val⟩)
    (fun partition => finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops
      (singleOrbitEquivariantPartition partition)⟩) (fun _ => rfl)
  have entries := congrArg List.sum (List.map_congr_left
    (l := (singleOrbitPartitionListing permutation length sizes atlas).elements) (fun partition _ =>
      (single_orbit_strong_atoms_count vertices partition loops).trans
        (atlas_assigned_strong_family_count vertices permutation length sizes atlas
          (singleOrbitPartitionAssignment partition) loops)))
  have count := (exact_strong_single_orbit_whole_sum vertices permutation length anchor loops).trans
    (reindexed.trans (entries.trans (sum_map_constant _ _)))
  have size := (cardinality_from_listing ⟨singleOrbitPartitionListing permutation length sizes atlas⟩
    (singleOrbitPartitionListing permutation length sizes atlas)).symm.trans
      (single_orbit_partition_count permutation length sizes atlas)
  exact count.trans (congrArg (· * _) size)

theorem exact_strong_single_orbit_normalized_formula {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) (loops : Bool) :
    exactStrongSingleOrbitNumber vertices permutation length anchor loops =
      (length + 1) ^ slots * finiteCardinality ⟨strongSetInvariantAtomListing
        (returnCycleVertexListing sizes) (returnCyclePermutation sizes) loops⟩ :=
  (exact_strong_single_orbit_anchor_independent vertices permutation length anchor
    (atlas.labels.backward (orbitCycleOrigin length sizes 0)) loops).trans
      (exact_strong_single_orbit_cycle_formula vertices permutation length sizes atlas loops)

theorem exact_strong_single_orbit_general_cycle_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (anchor : V) (loops : Bool) :
    exactStrongSingleOrbitNumber vertices permutation length anchor loops =
      (length + 1) ^ (cycles.elements.length - 1) * finiteCardinality ⟨strongSetInvariantAtomListing
        (returnCycleVertexListing (normalizedCycleOffsets cycles witness sizes length))
        (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length)) loops⟩ :=
  exact_strong_single_orbit_normalized_formula vertices permutation length
    (normalizedCycleOffsets cycles witness sizes length)
    (normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides) anchor loops


/-- Literal invariant SCC-discrete graphs whose ACTUAL maximal SCCs form
one orbit of exact period length+1. The anchor merely selects a phase. -/
abbrev ExactStrongSingleOrbitGraph (permutation : LabelIso V V) (length : Nat) (anchor : V) (loops : Bool) :=
  {graph : StrongSetFixedGraph permutation loops //
    PartitionSingleBlockOrbit (strongSetFixedExtract graph).fst anchor ∧
      ExactPermutationPeriod (equivariantPartitionBlockPermutation (strongSetFixedExtract graph).fst)
        (Quotient.mk (strongSetFixedExtract graph).fst.val anchor) (length + 1)}

def exactStrongPopulationUnderlying {permutation : LabelIso V V} {length : Nat} {anchor : V} {loops : Bool}
    (population : ExactStrongSingleOrbitPopulation permutation length anchor loops) : StrongSetEquivariantData permutation loops :=
  ⟨population.fst.val, population.snd⟩

def exactStrongGraphToPopulation {permutation : LabelIso V V} {length : Nat} {anchor : V} {loops : Bool}
    (graph : ExactStrongSingleOrbitGraph permutation length anchor loops) :
    ExactStrongSingleOrbitPopulation permutation length anchor loops :=
  ⟨⟨(strongSetFixedExtract graph.val).fst, graph.property⟩, (strongSetFixedExtract graph.val).snd⟩

def exactStrongPopulationToGraph {permutation : LabelIso V V} {length : Nat} {anchor : V} {loops : Bool}
    (population : ExactStrongSingleOrbitPopulation permutation length anchor loops) :
    ExactStrongSingleOrbitGraph permutation length anchor loops := by
  let data := exactStrongPopulationUnderlying population
  let graph := strongSetFixedReconstruct data
  have parts : (strongSetFixedExtract graph).fst = population.fst.val :=
    congrArg Sigma.fst (strong_set_covariant_atoms_roundtrip data)
  refine ⟨graph, ?_⟩
  change PartitionSingleBlockOrbit (strongSetFixedExtract graph).fst anchor ∧
    ExactPermutationPeriod (equivariantPartitionBlockPermutation (strongSetFixedExtract graph).fst)
      (Quotient.mk (strongSetFixedExtract graph).fst.val anchor) (length + 1)
  rw [parts]
  exact population.fst.property

theorem exact_strong_population_underlying_injective
    {permutation : LabelIso V V} {length : Nat} {anchor : V} {loops : Bool}
    (first second : ExactStrongSingleOrbitPopulation permutation length anchor loops)
    (same : exactStrongPopulationUnderlying first = exactStrongPopulationUnderlying second) : first = second := by
  obtain ⟨⟨firstPartition, firstProperty⟩, firstAtoms⟩ := first
  obtain ⟨⟨secondPartition, secondProperty⟩, secondAtoms⟩ := second
  change (Sigma.mk firstPartition firstAtoms : StrongSetEquivariantData permutation loops) =
    Sigma.mk secondPartition secondAtoms at same
  cases same
  rfl

theorem exact_strong_graph_population_roundtrip
    {permutation : LabelIso V V} {length : Nat} {anchor : V} {loops : Bool}
    (graph : ExactStrongSingleOrbitGraph permutation length anchor loops) :
    exactStrongPopulationToGraph (exactStrongGraphToPopulation graph) = graph :=
  Subtype.ext (strong_set_fixed_graph_roundtrip graph.val)

theorem exact_strong_population_graph_roundtrip
    {permutation : LabelIso V V} {length : Nat} {anchor : V} {loops : Bool}
    (population : ExactStrongSingleOrbitPopulation permutation length anchor loops) :
    exactStrongGraphToPopulation (exactStrongPopulationToGraph population) = population :=
  exact_strong_population_underlying_injective _ population
    (strong_set_covariant_atoms_roundtrip (exactStrongPopulationUnderlying population))

def exactStrongSingleOrbitGraphLabels (permutation : LabelIso V V) (length : Nat) (anchor : V) (loops : Bool) :
    LabelIso (ExactStrongSingleOrbitGraph permutation length anchor loops)
      (ExactStrongSingleOrbitPopulation permutation length anchor loops) where
  forward := exactStrongGraphToPopulation
  backward := exactStrongPopulationToGraph
  left_inverse := exact_strong_graph_population_roundtrip
  right_inverse := exact_strong_population_graph_roundtrip

noncomputable def exactStrongSingleOrbitGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) (loops : Bool) :
    FiniteListing (ExactStrongSingleOrbitGraph permutation length anchor loops) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation) _

theorem exact_strong_single_orbit_literal_graph_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) (loops : Bool) :
    finiteCardinality ⟨exactStrongSingleOrbitGraphListing vertices permutation length anchor loops⟩ =
      exactStrongSingleOrbitNumber vertices permutation length anchor loops :=
  cardinality_bijection _ _ (exactStrongSingleOrbitGraphLabels permutation length anchor loops).forward
    (exactStrongSingleOrbitGraphLabels permutation length anchor loops).backward
    (exactStrongSingleOrbitGraphLabels permutation length anchor loops).left_inverse
    (exactStrongSingleOrbitGraphLabels permutation length anchor loops).right_inverse

end ReducibleFlow.Formal

