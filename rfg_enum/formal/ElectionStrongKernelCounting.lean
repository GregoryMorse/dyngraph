module
public import ElectionAssemblyValidity
public import WeightedIntegerPiSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

abbrev StrongGraphHeaderPairs (V : Type u) :=
  Sigma (fun graph : StrongSimpleGraph V => ValidHeader graph.val)

noncomputable def strongGraphHeaderPairListing (vertices : FiniteListing V) :
    FiniteListing (StrongGraphHeaderPairs V) :=
  sigmaListing (strongSimpleGraphListing vertices) (fun graph => validHeaderListing vertices graph.val)

def strongGraphHeaderPairLabels (V : Type u) : LabelIso (StrongGraphHeaderPairs V) (PointedRegion V) where
  forward pair := ⟨pair.snd.val, ⟨pair.fst.val, pair.fst.property.1, pair.fst.property.2, pair.snd.property⟩⟩
  backward pair := ⟨⟨pair.snd.val, pair.snd.property.1, pair.snd.property.2.1⟩, ⟨pair.fst, pair.snd.property.2.2⟩⟩
  left_inverse := by intro ⟨⟨_, _, _⟩, ⟨_, _⟩⟩; rfl
  right_inverse := by intro ⟨_, ⟨_, _, _, _⟩⟩; rfl

theorem strong_header_weight_sum_listing (vertices : FiniteListing V) :
    ((strongSimpleGraphListing vertices).elements.map
      (fun graph => ValidHeaderNumber vertices graph.val)).sum =
        vertices.elements.length * StrongRootNumber vertices.elements.length := by
  have summed := cardinality_sigma (strongSimpleGraphListing vertices)
    (fun graph => ⟨validHeaderListing vertices graph.val⟩) ⟨strongGraphHeaderPairListing vertices⟩
  have moved := cardinality_bijection ⟨strongGraphHeaderPairListing vertices⟩ ⟨pointedRegionListing vertices⟩
    (strongGraphHeaderPairLabels V).forward (strongGraphHeaderPairLabels V).backward
    (strongGraphHeaderPairLabels V).left_inverse (strongGraphHeaderPairLabels V).right_inverse
  exact summed.symm.trans (moved.trans (pointed_region_count vertices))

def transportStrongElectionKernelGraph (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) (labels : LabelIso V W)
    (graph : StrongElectionKernelGraph mode V) : StrongElectionKernelGraph mode W :=
  ⟨⟨transportedRelation labels graph.val.val,
    graph_iso_strong (transportedRelationIso labels graph.val.val) graph.val.property.1,
    fun v => graph.val.property.2 (labels.backward v)⟩,
    (finite_strong_election_mode_iso source target mode
      (transportedRelationIso labels graph.val.val) graph.val.property.1).mp graph.property⟩

theorem strong_election_kernel_transport_roundtrip (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) (labels : LabelIso V W) (graph : StrongElectionKernelGraph mode V) :
    transportStrongElectionKernelGraph target source mode labels.symm
      (transportStrongElectionKernelGraph source target mode labels graph) = graph :=
  Subtype.ext (Subtype.ext (transported_relation_roundtrip labels graph.val.val))

theorem strong_election_kernel_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) (labels : LabelIso V W) :
    finiteCardinality ⟨strongElectionKernelListing source mode⟩ =
      finiteCardinality ⟨strongElectionKernelListing target mode⟩ :=
  cardinality_bijection _ _ (transportStrongElectionKernelGraph source target mode labels)
    (transportStrongElectionKernelGraph target source mode labels.symm)
    (strong_election_kernel_transport_roundtrip source target mode labels)
    (strong_election_kernel_transport_roundtrip target source mode labels.symm)

theorem strong_election_kernel_count_by_size (vertices : FiniteListing V) (mode : ElectionMode) :
    finiteCardinality ⟨strongElectionKernelListing vertices mode⟩ =
      StrongElectionKernelNumber mode vertices.elements.length :=
  strong_election_kernel_count_relabel vertices (finListing vertices.elements.length) mode (listingLabelIso vertices)

noncomputable def electionUnmarkedBlockKernel (n : Nat) : Int := (n * StrongRootNumber n : Nat)

noncomputable def electionMarkedBlockKernel (mode : ElectionMode) (n : Nat) : Int :=
  (StrongElectionKernelNumber mode n : Int) - electionUnmarkedBlockKernel n

theorem strong_election_ordinary_kernel_listing (vertices : FiniteListing V) :
    ((strongSimpleGraphListing vertices).elements.map
      (fun graph => (ValidHeaderNumber vertices graph.val : Int))).sum =
        electionUnmarkedBlockKernel vertices.elements.length :=
  (sum_map_nat_cast _ _).trans (congrArg (fun n : Nat => (n : Int)) (strong_header_weight_sum_listing vertices))

theorem strong_election_correction_kernel_listing (vertices : FiniteListing V) (mode : ElectionMode) :
    ((strongSimpleGraphListing vertices).elements.map (strongElectionCorrection vertices mode)).sum =
      electionMarkedBlockKernel mode vertices.elements.length := by
  have split : ((strongSimpleGraphListing vertices).elements.map (strongElectionKernelIndicator mode)).sum =
      ((strongSimpleGraphListing vertices).elements.map (fun graph =>
        (ValidHeaderNumber vertices graph.val : Int) + strongElectionCorrection vertices mode graph)).sum :=
    congrArg List.sum (List.map_congr_left (fun graph _ => strong_election_pointwise_split vertices mode graph))
  rw [sum_map_add_integer] at split
  have kernel := strong_election_kernel_indicator_sum vertices mode
  rw [strong_election_kernel_count_by_size vertices mode] at kernel
  have ordinary := strong_election_ordinary_kernel_listing vertices
  unfold electionMarkedBlockKernel
  omega

end ReducibleFlow.Formal

