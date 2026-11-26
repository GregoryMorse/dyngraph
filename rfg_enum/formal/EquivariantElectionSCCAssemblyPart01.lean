module
public import ElectionAssemblyCounting
public import EquivariantPartitionBlocks

public import SingleBlockOrbitAnchorIndependence
public import ActualStrongRootFixedFormula

public import CyclicAssignedStrongFamilies
public import TerminalPortValidity

public import ElectionAssemblyHeaderWeights
public import SignedElectionAssemblyFormula

public import IntegerMarkedProducts

public import ElectionAssemblyFibers
public import AnchorMassVectorAssembly
public import DependentPiLabelTransport

public import ElectionHeaderChoiceReindexing
public import EquivariantMarkedHeaderRelabeling

public import FiniteOrbitInventoryKernel

public import EquivariantInventoryTables
public import EquivariantAcyclicInventoryConfigurations

public import SingleOrbitPartitionRegionCoordinates

public import EquivariantAcyclicInventoryKernel

public import InvariantSubsetOrbitCounting
public import AnchorKernelAssembly

public import EquivariantAcyclicInventoryConvolution

public import EquivariantAcyclicHistogramRecurrence

public import StrongSetAnchorSignedCounts

public import StandaloneUnlabeledCfgFilteredLoops
public import NumericAnchoredVectorRecurrences

public import StandaloneUnlabeledCfgBRows

public import MarkedRemainderSourceLayers

public import IntegerProductSigmaReindexing

public import NumericInvariantVectorSummation

public import RationalSeriesNormalization
public import CyclicCentralizerDilation
public import RationalDivisorReindexing

public import SeseNormalizedBijectionCounts
public import MarkedGrammarRelabeling

public import FocusMarkedComponents
public import FocusForestSpecies
public import StrongSetOrbitCharts

public import StrongSingleOrbitNumeric
public import StrongClassDilationWeights

public import SeseBlockPhiCounts

public import TwoHeaderMassRelabeling

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def electionRelationFixed (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b,E a b ↔ E (permutation.forward a) (permutation.forward b)

/-- The independent SCC data retain covariance of the actual partition,
all internal region arcs and every physical cross arc separately. -/
def ElectionSCCAssemblyFixed (permutation : LabelIso V V) (data : ElectionSCCAssembly V) : Prop :=
  (∀ a b,data.partition.r a b ↔ data.partition.r (permutation.forward a) (permutation.forward b)) ∧
  (∀ a b,electionPartitionLocal data.partition data.regions a b ↔
    electionPartitionLocal data.partition data.regions (permutation.forward a) (permutation.forward b)) ∧
  (∀ a b,data.cross a b ↔ data.cross (permutation.forward a) (permutation.forward b))

theorem election_assembly_internal_ENTIRE_physical_coordinates (data : ElectionSCCAssembly V) (a b : V) :
    electionPartitionLocal data.partition data.regions a b ↔ data.partition.r a b ∧ data.relation a b := by
  constructor
  · intro edge
    exact ⟨election_partition_local_same data.partition data.regions edge,Or.inl edge⟩
  · rintro ⟨same,edge⟩
    exact edge.elim id (fun cross => False.elim (data.cross_outside a b cross same))

theorem election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V) :
    electionRelationFixed permutation data.relation ↔ ElectionSCCAssemblyFixed permutation data := by
  constructor
  · intro fixed
    let iso : GraphIso data.relation data.relation :=
      ⟨permutation.forward,permutation.backward,permutation.left_inverse,permutation.right_inverse,fixed⟩
    have partition : ∀ a b,data.partition.r a b ↔ data.partition.r (permutation.forward a) (permutation.forward b) := by
      intro a b
      rw [←election_assembly_scc_iff data a b,←election_assembly_scc_iff data (permutation.forward a) (permutation.forward b)]
      exact ⟨fun h => ⟨(iso_reach_iff iso).mp h.1,(iso_reach_iff iso).mp h.2⟩,
        fun h => ⟨(iso_reach_iff iso).mpr h.1,(iso_reach_iff iso).mpr h.2⟩⟩
    refine ⟨partition,?_,?_⟩
    · intro a b
      rw [election_assembly_internal_ENTIRE_physical_coordinates,election_assembly_internal_ENTIRE_physical_coordinates]
      exact and_congr (partition a b) (fixed a b)
    · intro a b
      constructor
      · intro edge
        have outside : ¬data.partition.r (permutation.forward a) (permutation.forward b) :=
          fun same => data.cross_outside a b edge ((partition a b).mpr same)
        exact (election_assembly_cross_iff data _ _ outside).mp ((fixed a b).mp (Or.inr edge))
      · intro edge
        have outside : ¬data.partition.r a b :=
          fun same => data.cross_outside _ _ edge ((partition a b).mp same)
        exact (election_assembly_cross_iff data a b outside).mp ((fixed a b).mpr (Or.inr edge))
  · rintro ⟨_partition,localArcs,cross⟩ a b
    exact or_congr (localArcs a b) (cross a b)

abbrev FixedElectionGraph (mode : ElectionMode) (permutation : LabelIso V V) :=
  {graph : ElectionGraph mode V // electionRelationFixed permutation graph.val}

abbrev FixedElectionSCCAssembly (mode : ElectionMode) (permutation : LabelIso V V) :=
  {data : ValidElectionAssembly mode V // ElectionSCCAssemblyFixed permutation data.val}

noncomputable def fixedElectionGraphListing (vertices : FiniteListing V) (mode : ElectionMode)
    (permutation : LabelIso V V) : FiniteListing (FixedElectionGraph mode permutation) :=
  subtypeListing (electionGraphListing vertices mode) _

noncomputable def fixedElectionSCCAssemblyListing (vertices : FiniteListing V) (mode : ElectionMode)
    (permutation : LabelIso V V) : FiniteListing (FixedElectionSCCAssembly mode permutation) :=
  subtypeListing (validElectionAssemblyListing vertices mode) _

def fixedElectionGraphToSCCAssembly (vertices : FiniteListing V) (mode : ElectionMode)
    (permutation : LabelIso V V) (graph : FixedElectionGraph mode permutation) : FixedElectionSCCAssembly mode permutation :=
  ⟨electionGraphToAssembly vertices mode graph.val,
    (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation _).mp
      (by change electionRelationFixed permutation (canonicalElectionSCCAssembly graph.val.val graph.val.property.1).relation
          rw [canonical_election_assembly_relation]
          exact graph.property)⟩

def fixedElectionSCCAssemblyToGraph (vertices : FiniteListing V) (mode : ElectionMode)
    (permutation : LabelIso V V) (data : FixedElectionSCCAssembly mode permutation) : FixedElectionGraph mode permutation :=
  ⟨electionAssemblyToGraph vertices mode data.val,
    (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val.val).mpr data.property⟩

theorem fixed_election_assembly_ENTIRE_original_graph_inverse (vertices : FiniteListing V) (mode : ElectionMode)
    (permutation : LabelIso V V) (graph : FixedElectionGraph mode permutation) :
    fixedElectionSCCAssemblyToGraph vertices mode permutation (fixedElectionGraphToSCCAssembly vertices mode permutation graph)=graph :=
  Subtype.ext (election_assembly_graph_roundtrip vertices mode graph.val)

theorem fixed_election_graph_ENTIRE_independent_SCC_data_inverse (vertices : FiniteListing V) (mode : ElectionMode)
    (permutation : LabelIso V V) (data : FixedElectionSCCAssembly mode permutation) :
    fixedElectionGraphToSCCAssembly vertices mode permutation (fixedElectionSCCAssemblyToGraph vertices mode permutation data)=data :=
  Subtype.ext (election_graph_assembly_roundtrip vertices mode data.val)

/-- Complete fixed graphs and independent valid SCC assemblies have BOTH
inverse maps for every permutation and either election mode. The fixed-data
side retains physical partition/internal/cross covariance, not an assumed
component grammar or a conjugated-by-definition allocation action. -/
def fixedElectionSCCAssemblyLabels (vertices : FiniteListing V) (mode : ElectionMode)
    (permutation : LabelIso V V) : LabelIso (FixedElectionGraph mode permutation) (FixedElectionSCCAssembly mode permutation) where
  forward := fixedElectionGraphToSCCAssembly vertices mode permutation
  backward := fixedElectionSCCAssemblyToGraph vertices mode permutation
  left_inverse := fixed_election_assembly_ENTIRE_original_graph_inverse vertices mode permutation
  right_inverse := fixed_election_graph_ENTIRE_independent_SCC_data_inverse vertices mode permutation

theorem actual_fixed_election_ENTIRE_original_graph_independent_SCC_assembly_count
    (vertices : FiniteListing V) (mode : ElectionMode) (permutation : LabelIso V V) :
    finiteCardinality ⟨fixedElectionGraphListing vertices mode permutation⟩=
      finiteCardinality ⟨fixedElectionSCCAssemblyListing vertices mode permutation⟩ :=
  cardinality_bijection _ _ (fixedElectionSCCAssemblyLabels vertices mode permutation).forward
    (fixedElectionSCCAssemblyLabels vertices mode permutation).backward
    (fixedElectionSCCAssemblyLabels vertices mode permutation).left_inverse
    (fixedElectionSCCAssemblyLabels vertices mode permutation).right_inverse

/-- The actual component permutation and its physical coordinate formula are
derived from an original fixed graph; no equivariant partition premise is
supplied by the counting argument. -/
def fixedElectionSCCPartition (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) : EquivariantSetPartition permutation :=
  ⟨data.partition,((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data).mp fixed).1⟩

theorem fixed_election_SCC_ENTIRE_actual_component_forward (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) (v : V) :
    (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).forward
      (Quotient.mk data.partition v)=Quotient.mk data.partition (permutation.forward v) := rfl

/-- Every actual representative SCC is carried to its next component with
all internal arcs and physical vertices preserved. Isomorphic child SCCs
are allowed to be permuted; no pointwise-fixed-component premise is used. -/
def fixedElectionSCCFiberGraphIso (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) (C : Quotient data.partition) :
    GraphIso (data.regions C).val
      (data.regions ((equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).forward C)).val where
  forward a := ⟨permutation.forward a.val,
    congrArg (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).forward a.property⟩
  backward b := ⟨permutation.backward b.val,
    (congrArg (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).backward b.property).trans
      ((equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).left_inverse C)⟩
  left_inverse a := Subtype.ext (permutation.left_inverse a.val)
  right_inverse b := Subtype.ext (permutation.right_inverse b.val)
  edge_iff a b :=
    (election_partition_local_iff data.partition data.regions C a b).symm.trans
      ((((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data).mp fixed).2.1 a.val b.val).trans
        (election_partition_local_iff data.partition data.regions
          ((equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).forward C)
          ⟨permutation.forward a.val,congrArg (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).forward a.property⟩
          ⟨permutation.forward b.val,congrArg (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).forward b.property⟩))

theorem fixed_election_SCC_ENTIRE_fiber_physical_forward (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (C : Quotient data.partition) (a : ElectionPartitionFiber data.partition C) :
    ((fixedElectionSCCFiberGraphIso permutation data fixed C).forward a).val=permutation.forward a.val := rfl

end ReducibleFlow.Formal


-- FR716: actual component-orbit no-cross/source sieve and complete ordinary orbit phase/W content.

set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

/-- The actual condensation of independent SCC data, with the component
permutation derived from the fixed ORIGINAL graph. Every physical cross
edge is retained; no within-orbit edges have been deleted by definition. -/
def fixedElectionSCCCrossGraphIso (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) :
    GraphIso (BlockCross data.cross (Quotient.mk data.partition)) (BlockCross data.cross (Quotient.mk data.partition)) where
  forward := (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).forward
  backward := (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).backward
  left_inverse := (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).left_inverse
  right_inverse := (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).right_inverse
  edge_iff := by
    intro C D
    let blocks := equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)
    have cross := ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data).mp fixed).2.2
    constructor
    · rintro ⟨different,a,b,first,second,edge⟩
      exact ⟨fun same => different (label_iso_injective blocks same),permutation.forward a,permutation.forward b,
        congrArg blocks.forward first,congrArg blocks.forward second,(cross a b).mp edge⟩
    · rintro ⟨different,a,b,first,second,edge⟩
      have oldEdge := (cross (permutation.backward a) (permutation.backward b)).mpr
        (by simpa only [permutation.right_inverse] using edge)
      exact ⟨fun same => different (congrArg blocks.forward same),permutation.backward a,permutation.backward b,
        (congrArg blocks.backward first).trans (blocks.left_inverse C),
        (congrArg blocks.backward second).trans (blocks.left_inverse D),oldEdge⟩

theorem fixed_election_SCC_ENTIRE_no_component_orbit_cross_arcs (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (a b : V) (same : SamePermutationOrbit (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))
      (Quotient.mk data.partition a) (Quotient.mk data.partition b)) : ¬data.cross a b := by
  intro edge
  have different : Quotient.mk data.partition a≠Quotient.mk data.partition b :=
    fun equal => data.cross_outside a b edge (Quotient.exact equal)
  exact acyclic_no_edge_within_permutation_orbit (quotientListing vertices data.partition) data.cross_acyclic
    (fixedElectionSCCCrossGraphIso permutation data fixed) same ⟨different,a,b,rfl,rfl,edge⟩

theorem fixed_election_SCC_ENTIRE_no_original_edges_between_distinct_orbit_members (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (a b : V) (different : ¬data.partition.r a b)
    (same : SamePermutationOrbit (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))
      (Quotient.mk data.partition a) (Quotient.mk data.partition b)) : ¬data.relation a b :=
  fun edge => fixed_election_SCC_ENTIRE_no_component_orbit_cross_arcs vertices permutation data fixed a b same
    ((election_assembly_cross_iff data a b different).mp edge)

theorem fixed_election_SCC_ENTIRE_component_orbit_condensation_acyclic (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) :
    Acyclic (PermutationOrbitRelation (BlockCross data.cross (Quotient.mk data.partition))
      (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))) :=
  acyclic_implies_orbit_acyclic (quotientListing vertices data.partition) data.cross_acyclic
    (fixedElectionSCCCrossGraphIso permutation data fixed)

theorem fixed_election_SCC_ENTIRE_source_component_orbit_iff (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) (C : Quotient data.partition) :
    Source (PermutationOrbitRelation (BlockCross data.cross (Quotient.mk data.partition))
      (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)))
      (permutationOrbitOf (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) C) ↔
      Source (BlockCross data.cross (Quotient.mk data.partition)) C :=
  permutation_orbit_source_iff
    (permutation:=equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))
    (E:=BlockCross data.cross (Quotient.mk data.partition))
    (fixedElectionSCCCrossGraphIso permutation data fixed).edge_iff C

noncomputable def fixedElectionSCCOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) :=
  quotientListing (quotientListing vertices data.partition)
    (permutationOrbitSetoid (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)))

/-- Selecting a source event really selects WHOLE SCC orbits, with no
assumed source closure, chosen orbit representative or discarded cross edge. -/
theorem fixed_election_SCC_ENTIRE_selected_source_orbits_iff (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (selected : PermutationOrbit (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) → Prop) :
    SelectionHit (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
      (Source (PermutationOrbitRelation (BlockCross data.cross (Quotient.mk data.partition))
        (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)))) selected ↔
      ∀ C,selected (permutationOrbitOf (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) C) →
        Source (BlockCross data.cross (Quotient.mk data.partition)) C :=
  source_orbit_selection_iff (quotientListing vertices data.partition)
    (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))
    (fixedElectionSCCCrossGraphIso permutation data fixed).edge_iff selected

noncomputable def fixedElectionSCCSourceOrbitSieve (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) : Int := by
  classical
  exact if (fixedElectionSCCOrbitListing vertices permutation data fixed).elements=[] then 1 else
    NonemptyContainedSieve (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
      (Source (PermutationOrbitRelation (BlockCross data.cross (Quotient.mk data.partition))
        (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))))

theorem fixed_election_SCC_ENTIRE_actual_source_orbit_signed_sieve (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) :
    fixedElectionSCCSourceOrbitSieve vertices permutation data fixed=1 := by
  classical
  unfold fixedElectionSCCSourceOrbitSieve
  by_cases empty : (fixedElectionSCCOrbitListing vertices permutation data fixed).elements=[]
  · rw [ite_eq_left empty]
  · rw [ite_eq_right empty,signed_nonempty_contained_sieve (fixedElectionSCCOrbitListing vertices permutation data fixed).nodup]
    have nonempty : Nonempty (PermutationOrbit (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))) := by
      cases word : (fixedElectionSCCOrbitListing vertices permutation data fixed).elements with
      | nil => exact False.elim (empty word)
      | cons first rest => exact ⟨first⟩
    obtain ⟨source,isSource⟩ := finite_acyclic_has_source (fixedElectionSCCOrbitListing vertices permutation data fixed)
      (fixed_election_SCC_ENTIRE_component_orbit_condensation_acyclic vertices permutation data fixed) nonempty
    exact ite_eq_left ⟨source,(fixedElectionSCCOrbitListing vertices permutation data fixed).complete source,isSource⟩

/-- Entire ORIGINAL fixed-graph count with invariant-source inclusion--
exclusion over the recovered physical SCC orbits, at ALL orders including
the empty graph. No orbit-edge absence or component grammar is a premise. -/
theorem actual_fixed_election_ENTIRE_original_graph_source_orbit_sieve (vertices : FiniteListing V)
    (mode : ElectionMode) (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices mode permutation⟩:Int)=
      ((fixedElectionSCCAssemblyListing vertices mode permutation).elements.map (fun data =>
        fixedElectionSCCSourceOrbitSieve vertices permutation data.val.val
          ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val.val).mpr data.property))).sum := by
  rw [actual_fixed_election_ENTIRE_original_graph_independent_SCC_assembly_count vertices mode permutation,
    ←finite_listing_ones_integer (fixedElectionSCCAssemblyListing vertices mode permutation)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  exact (fixed_election_SCC_ENTIRE_actual_source_orbit_signed_sieve vertices permutation data.val.val _).symm

/-- Exact ordinary component-orbit content, including the recovered phase
factor and f1 multiplicity, joined to the existing ORIGINAL W evaluator.
The representative fixed point is only a chart; it exists precisely in
the nonzero f1 case, with the zero case proved separately below. -/
theorem equivariant_election_ordinary_orbit_ENTIRE_phase_fixed_point_W_content {slots : Nat}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) (h : ReturnCycleVertex sizes) (fixed : (returnCyclePermutation sizes).forward h=h) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor=
      (length+1)^slots * (returnFixedCycleListing sizes).elements.length *
        numericFixedHeaderTable (actualPermutationNumericProfile
          (subtypeListing (returnCycleVertexListing sizes) (fun v => v≠h))
          (fixedRootComplementPermutation (returnCyclePermutation sizes) h fixed)) := by
  have root := (actual_strong_rooted_region_fixed_count (returnCycleVertexListing sizes) h (returnCyclePermutation sizes)).symm.trans
    (actual_strong_rooted_numeric_fixed_count (returnCycleVertexListing sizes) h (returnCyclePermutation sizes) fixed)
  rw [exact_single_orbit_number_normalized_formula vertices permutation length sizes atlas anchor,
    pointed_equivariant_region_count _ _ fixed,return_cycle_fixed_point_count,root]
  exact (Nat.mul_assoc _ _ _).symm

theorem equivariant_election_ordinary_orbit_ENTIRE_no_fixed_point_content_zero {slots : Nat}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) (noFixed : ∀ h : ReturnCycleVertex sizes,(returnCyclePermutation sizes).forward h≠h) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor=0 := by
  rw [exact_single_orbit_number_normalized_formula vertices permutation length sizes atlas anchor,
    pointed_equivariant_region_no_fixed_points (returnCycleVertexListing sizes) (returnCyclePermutation sizes) noFixed,Nat.mul_zero]

end ReducibleFlow.Formal

/-! FR717: actual every-source SCC return graphs and root-free all-valid orbit phase content. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}

def strongAtomAllRootsValid {loops : Bool} (atom : StrongSetAtom V loops) : Prop :=
  ∀ root,T1T2Collapse atom.val root

theorem strong_atom_all_roots_valid_ENTIRE_transport_iff (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) {loops : Bool} (atom : StrongSetAtom V loops) :
    strongAtomAllRootsValid atom ↔ strongAtomAllRootsValid (strongSetTransportAtom labels atom) := by
  constructor
  · exact graph_iso_every_header target (transportedRelationIso labels atom.val) atom.property.1
  · exact graph_iso_every_header source (transportedRelationIso labels atom.val).symm
      (strongSetTransportAtom labels atom).property.1

abbrev AllValidStrongInvariantAtom (permutation : LabelIso V V) :=
  {atom : StrongSetInvariantAtom permutation false // strongAtomAllRootsValid atom.val}

noncomputable def allValidStrongInvariantAtomListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (AllValidStrongInvariantAtom permutation) := subtypeListing (strongSetInvariantAtomListing vertices permutation false) _

abbrev AllValidStrongOrbitFamily (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (orbit : StrongSetBlockOrbit partition) :=
  {family : StrongSetOrbitFamily vertices partition false orbit // ∀ k,strongAtomAllRootsValid (family.val k)}

noncomputable def allValidStrongOrbitFamilyListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (orbit : StrongSetBlockOrbit partition) :
    FiniteListing (AllValidStrongOrbitFamily vertices partition orbit) :=
  subtypeListing (strongSetOrbitFamilyListing vertices partition false orbit) _

/-- Validity of EVERY root in EVERY actual SCC in this orbit is equivalent
to validity of every root in its single actual return-invariant graph.
The forward condition supplies no fixed vertex or chosen valid header. -/
theorem all_valid_strong_orbit_ENTIRE_actual_return_iff (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (orbit : StrongSetBlockOrbit partition)
    (family : StrongSetOrbitFamily vertices partition false orbit) :
    (∀ k,strongAtomAllRootsValid (family.val k)) ↔
      strongAtomAllRootsValid ((strongSetOrbitInvariantAtomLabels vertices partition false orbit).forward family).val := by
  let labels := strongSetOrbitInvariantAtomLabels vertices partition false orbit
  have reconstructed k : strongSetTransportAtom (strongSetOrbitChart vertices partition orbit k)
      (labels.forward family).val=family.val k := by
    have same := congrArg (fun f => f.val k) (labels.left_inverse family)
    exact same
  have transfer k := strong_atom_all_roots_valid_ENTIRE_transport_iff
    (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
    (partitionBlockListing vertices partition.val ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit,k⟩))
    (strongSetOrbitChart vertices partition orbit k) (labels.forward family).val
  constructor
  · intro all
    let zero : Fin (StrongSetBlockCyclePeriod vertices partition orbit) :=
      ⟨0,finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit⟩
    have valid := all zero
    rw [←reconstructed zero] at valid
    exact (transfer zero).mpr valid
  · intro base k
    rw [←reconstructed k]
    exact (transfer k).mp base

noncomputable def allValidStrongOrbitReturnLabels (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (orbit : StrongSetBlockOrbit partition) :
    LabelIso (AllValidStrongOrbitFamily vertices partition orbit)
      (AllValidStrongInvariantAtom (strongSetOrbitReturn vertices partition orbit)) where
  forward family := ⟨(strongSetOrbitInvariantAtomLabels vertices partition false orbit).forward family.val,
    (all_valid_strong_orbit_ENTIRE_actual_return_iff vertices partition orbit family.val).mp family.property⟩
  backward atom := ⟨(strongSetOrbitInvariantAtomLabels vertices partition false orbit).backward atom.val,
    (all_valid_strong_orbit_ENTIRE_actual_return_iff vertices partition orbit _).mpr
      (by rw [(strongSetOrbitInvariantAtomLabels vertices partition false orbit).right_inverse];exact atom.property)⟩
  left_inverse family := Subtype.ext ((strongSetOrbitInvariantAtomLabels vertices partition false orbit).left_inverse family.val)
  right_inverse atom := Subtype.ext ((strongSetOrbitInvariantAtomLabels vertices partition false orbit).right_inverse atom.val)

theorem actual_all_valid_SCC_orbit_ENTIRE_return_graph_fiber_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (orbit : StrongSetBlockOrbit partition) :
    finiteCardinality ⟨allValidStrongOrbitFamilyListing vertices partition orbit⟩=
      finiteCardinality ⟨allValidStrongInvariantAtomListing
        (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (strongSetOrbitReturn vertices partition orbit)⟩ :=
  cardinality_bijection _ _ (allValidStrongOrbitReturnLabels vertices partition orbit).forward
    (allValidStrongOrbitReturnLabels vertices partition orbit).backward
    (allValidStrongOrbitReturnLabels vertices partition orbit).left_inverse
    (allValidStrongOrbitReturnLabels vertices partition orbit).right_inverse

/-- Original recovered fixed graph supplies this actual covariant strong
section. Partition, physical regions and vertex action are retained. -/
def fixedElectionSCCStrongSection (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) :
    StrongSetAtomSection (fixedElectionSCCPartition permutation data fixed) false := by
  refine ⟨data.regions,?_⟩
  apply (strong_set_covariance_section_iff (fixedElectionSCCPartition permutation data fixed) false data.regions).mp
  intro C a b
  exact (fixedElectionSCCFiberGraphIso permutation data fixed C).edge_iff a b

noncomputable def fixedElectionSCCRegionOrbitFamily (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    StrongSetOrbitFamily vertices (fixedElectionSCCPartition permutation data fixed) false orbit :=
  (strongSetOrbitProductLabels vertices (fixedElectionSCCPartition permutation data fixed) false).forward
    (fixedElectionSCCStrongSection permutation data fixed) orbit

theorem fixed_election_SCC_orbit_ENTIRE_actual_region_at (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (k : Fin (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit)) :
    (fixedElectionSCCRegionOrbitFamily vertices permutation data fixed orbit).val k=
      data.regions ((strongSetBlockCycleLabels vertices (fixedElectionSCCPartition permutation data fixed)).forward ⟨orbit,k⟩) := rfl

/-- A selected ORIGINAL every-election source orbit supplies EVERY valid
root in every member's actual SCC graph, hence a genuine member of the
marked all-valid orbit population. No hereditary grammar/closure premise. -/
noncomputable def fixedEveryElectionSourceOrbitFamily (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : FixedElectionSCCAssembly .every permutation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data.val.val
      ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val.val).mpr data.property)))
    (source : Source (PermutationOrbitRelation (BlockCross data.val.val.cross (Quotient.mk data.val.val.partition))
      (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data.val.val
        ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val.val).mpr data.property)))) orbit) :
    AllValidStrongOrbitFamily vertices (fixedElectionSCCPartition permutation data.val.val
      ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val.val).mpr data.property)) orbit := by
  let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val.val).mpr data.property
  let partition := fixedElectionSCCPartition permutation data.val.val fixed
  refine ⟨fixedElectionSCCRegionOrbitFamily vertices permutation data.val.val fixed orbit,?_⟩
  intro k
  rw [fixed_election_SCC_orbit_ENTIRE_actual_region_at]
  let C := (strongSetBlockCycleLabels vertices partition).forward ⟨orbit,k⟩
  have member : permutationOrbitOf (equivariantPartitionBlockPermutation partition) C=orbit :=
    finite_orbit_position_member (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit k
  have originalSource : Source (BlockCross data.val.val.cross (Quotient.mk data.val.val.partition)) C := by
    apply (fixed_election_SCC_ENTIRE_source_component_orbit_iff permutation data.val.val fixed C).mp
    rw [member]
    exact source
  exact data.val.property.2 C originalSource

abbrev AllValidCyclicAssignedStrongFamily {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :=
  {family : CyclicAssignedStrongFamily assignment false // ∀ k,strongAtomAllRootsValid (family.val k)}

noncomputable def allValidCyclicAssignedStrongFamilyListing {slots length : Nat}
    {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) :
    FiniteListing (AllValidCyclicAssignedStrongFamily assignment) :=
  subtypeListing (cyclicAssignedStrongFamilyListing assignment false) _

theorem all_valid_cyclic_assigned_strong_ENTIRE_return_iff {slots length : Nat}
    {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes)
    (family : CyclicAssignedStrongFamily assignment false) :
    (∀ k,strongAtomAllRootsValid (family.val k)) ↔
      strongAtomAllRootsValid ((cyclicAssignedStrongInvariantLabels assignment false).forward family).val := by
  let labels := cyclicAssignedStrongInvariantLabels assignment false
  have reconstructed k : strongSetTransportAtom (assignmentRegionChart assignment k)
      (labels.forward family).val=family.val k :=
    congrArg (fun f => f.val k) (labels.left_inverse family)
  have transfer k := strong_atom_all_roots_valid_ENTIRE_transport_iff
    (assignmentZeroRegionListing assignment) (assignmentRegionListing assignment k)
    (assignmentRegionChart assignment k) (labels.forward family).val
  constructor
  · intro all
    have valid := all 0
    rw [←reconstructed 0] at valid
    exact (transfer 0).mpr valid
  · intro base k
    rw [←reconstructed k]
    exact (transfer k).mp base

noncomputable def allValidCyclicAssignedStrongReturnLabels {slots length : Nat}
    {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (AllValidCyclicAssignedStrongFamily assignment)
      (AllValidStrongInvariantAtom (assignmentReturnPermutation assignment)) where
  forward family := ⟨(cyclicAssignedStrongInvariantLabels assignment false).forward family.val,
    (all_valid_cyclic_assigned_strong_ENTIRE_return_iff assignment family.val).mp family.property⟩
  backward atom := ⟨(cyclicAssignedStrongInvariantLabels assignment false).backward atom.val,
    (all_valid_cyclic_assigned_strong_ENTIRE_return_iff assignment _).mpr
      (by rw [(cyclicAssignedStrongInvariantLabels assignment false).right_inverse];exact atom.property)⟩
  left_inverse family := Subtype.ext ((cyclicAssignedStrongInvariantLabels assignment false).left_inverse family.val)
  right_inverse atom := Subtype.ext ((cyclicAssignedStrongInvariantLabels assignment false).right_inverse atom.val)

def allValidStrongInvariantTransportLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    LabelIso (AllValidStrongInvariantAtom first) (AllValidStrongInvariantAtom second) where
  forward atom := ⟨(strongInvariantTransportLabels labels first second commutes false).forward atom.val,
    (strong_atom_all_roots_valid_ENTIRE_transport_iff source target labels atom.val.val).mp atom.property⟩
  backward atom := ⟨(strongInvariantTransportLabels labels first second commutes false).backward atom.val,
    (strong_atom_all_roots_valid_ENTIRE_transport_iff target source labels.symm atom.val.val).mp atom.property⟩
  left_inverse atom := Subtype.ext ((strongInvariantTransportLabels labels first second commutes false).left_inverse atom.val)
  right_inverse atom := Subtype.ext ((strongInvariantTransportLabels labels first second commutes false).right_inverse atom.val)

noncomputable def allValidCyclicAssignedStrongCanonicalLabels {slots length : Nat}
    {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (AllValidCyclicAssignedStrongFamily assignment)
      (AllValidStrongInvariantAtom (returnCyclePermutation sizes)) :=
  (allValidCyclicAssignedStrongReturnLabels assignment).trans
    (allValidStrongInvariantTransportLabels (assignmentZeroRegionListing assignment) (returnCycleVertexListing sizes)
      (assignmentBlockLabels assignment).symm (assignmentReturnPermutation assignment) (returnCyclePermutation sizes)
      (conjugate_backward_commutes (assignmentBlockLabels assignment) (returnCyclePermutation sizes)
        (assignmentReturnPermutation assignment) (assignment_block_return_commutes assignment)))

theorem all_valid_cyclic_assigned_strong_ENTIRE_canonical_return_count {slots length : Nat}
    {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) :
    finiteCardinality ⟨allValidCyclicAssignedStrongFamilyListing assignment⟩=
      finiteCardinality ⟨allValidStrongInvariantAtomListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ :=
  cardinality_bijection _ _ (allValidCyclicAssignedStrongCanonicalLabels assignment).forward
    (allValidCyclicAssignedStrongCanonicalLabels assignment).backward
    (allValidCyclicAssignedStrongCanonicalLabels assignment).left_inverse
    (allValidCyclicAssignedStrongCanonicalLabels assignment).right_inverse

/-- Independent actual cyclic vertex allocations and every-root-valid strong
graphs on all regions. No root, fixed vertex or fixed-point hypothesis. -/
def AllValidCyclicOrbitRegionData {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  Sigma (fun assignment : CyclicOrbitAssignment length sizes => AllValidCyclicAssignedStrongFamily assignment)

noncomputable def allValidCyclicOrbitRegionDataListing {slots : Nat}
    (length : Nat) (sizes : Fin (slots + 1) → Nat) : FiniteListing (AllValidCyclicOrbitRegionData length sizes) :=
  sigmaListing (cyclicOrbitAssignmentListing length sizes) allValidCyclicAssignedStrongFamilyListing

/-- All-order marked unpointed orbit content, including fixed-point-free
return permutations: the phase factor times the literal all-valid strong
return-graph population. This is not yet the whole election recurrence. -/
theorem equivariant_election_marked_orbit_ENTIRE_unpointed_phase_all_valid_content {slots : Nat}
    (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    finiteCardinality ⟨allValidCyclicOrbitRegionDataListing length sizes⟩=
      (length+1)^slots * finiteCardinality ⟨allValidStrongInvariantAtomListing
        (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ := by
  have count := cardinality_sigma (cyclicOrbitAssignmentListing length sizes)
    (fun assignment => ⟨allValidCyclicAssignedStrongFamilyListing assignment⟩)
    ⟨allValidCyclicOrbitRegionDataListing length sizes⟩
  have grouped := count.trans ((congrArg List.sum (List.map_congr_left (fun assignment _ =>
    all_valid_cyclic_assigned_strong_ENTIRE_canonical_return_count assignment))).trans (sum_map_constant _ _))
  have size := (cardinality_from_listing ⟨cyclicOrbitAssignmentListing length sizes⟩
    (cyclicOrbitAssignmentListing length sizes)).symm.trans (cyclic_orbit_assignment_count length sizes)
  exact grouped.trans (congrArg (· * _) size)

/-- Literal fixed points of the ORIGINAL everywhere-valid strong graph
population. The all-root predicate uses the original RootSubsetGraph,
not an assumed grammar or a pointed substitute. -/
def allValidStrongInvariantOriginalGraphLabels (permutation : LabelIso V V) :
    LabelIso (AllValidStrongInvariantAtom permutation)
      {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant permutation graph.val} where
  forward atom := ⟨⟨atom.val.val.val,atom.val.val.property.1,atom.val.val.property.2,
    fun h _ => atom.property h⟩,atom.val.property⟩
  backward graph := ⟨⟨⟨graph.val.val,graph.val.property.1,graph.val.property.2.1⟩,graph.property⟩,
    fun h => graph.val.property.2.2 h True.intro⟩
  left_inverse _atom := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inverse _graph := Subtype.ext (Subtype.ext rfl)

noncomputable def actualAllValidStrongFixedNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨subtypeListing (rootSubsetGraphListing vertices (fun _ => True))
    (fun graph => PermutationInvariant permutation graph.val)⟩

theorem all_valid_strong_invariant_ENTIRE_original_graph_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    finiteCardinality ⟨allValidStrongInvariantAtomListing vertices permutation⟩=
      actualAllValidStrongFixedNumber vertices permutation :=
  cardinality_bijection _ _ (allValidStrongInvariantOriginalGraphLabels permutation).forward
    (allValidStrongInvariantOriginalGraphLabels permutation).backward
    (allValidStrongInvariantOriginalGraphLabels permutation).left_inverse
    (allValidStrongInvariantOriginalGraphLabels permutation).right_inverse

theorem equivariant_election_marked_orbit_ENTIRE_phase_original_Vall_content {slots : Nat}
    (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    finiteCardinality ⟨allValidCyclicOrbitRegionDataListing length sizes⟩=
      (length+1)^slots * actualAllValidStrongFixedNumber (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes) := by
  rw [equivariant_election_marked_orbit_ENTIRE_unpointed_phase_all_valid_content,
    all_valid_strong_invariant_ENTIRE_original_graph_count]

/-- The COMPLETE original every-election source clause is exactly
all-root validity of each source orbit's actual return-invariant graph.
Both directions use the full physical component-cycle atlas. -/
theorem fixed_election_SCC_ENTIRE_original_source_validity_return_graph_iff (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) :
    ElectionAssemblySourcesValid .every data ↔
      ∀ orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed),
        Source (PermutationOrbitRelation (BlockCross data.cross (Quotient.mk data.partition))
          (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))) orbit →
        strongAtomAllRootsValid ((strongSetOrbitInvariantAtomLabels vertices
          (fixedElectionSCCPartition permutation data fixed) false orbit).forward
          (fixedElectionSCCRegionOrbitFamily vertices permutation data fixed orbit)).val := by
  let partition := fixedElectionSCCPartition permutation data fixed
  let labels := strongSetBlockCycleLabels vertices partition
  constructor
  · intro valid orbit source
    apply (all_valid_strong_orbit_ENTIRE_actual_return_iff vertices partition orbit _).mp
    intro k
    rw [fixed_election_SCC_orbit_ENTIRE_actual_region_at]
    apply valid
    apply (fixed_election_SCC_ENTIRE_source_component_orbit_iff permutation data fixed _).mp
    change Source _ (permutationOrbitOf (equivariantPartitionBlockPermutation partition)
      (labels.forward ⟨orbit,k⟩))
    have member : permutationOrbitOf (equivariantPartitionBlockPermutation partition)
        (labels.forward ⟨orbit,k⟩)=orbit :=
      finite_orbit_position_member (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition) orbit k
    rw [member]
    exact source
  · intro valid C source
    let point := labels.backward C
    have coordinate : labels.forward ⟨point.fst,point.snd⟩=C := labels.right_inverse C
    have member : permutationOrbitOf (equivariantPartitionBlockPermutation partition) C=point.fst := by
      rw [←coordinate]
      exact finite_orbit_position_member (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition) point.fst point.snd
    have orbitSource : Source (PermutationOrbitRelation (BlockCross data.cross (Quotient.mk data.partition))
        (equivariantPartitionBlockPermutation partition)) point.fst := by
      rw [←member]
      exact (fixed_election_SCC_ENTIRE_source_component_orbit_iff permutation data fixed C).mpr source
    have all := (all_valid_strong_orbit_ENTIRE_actual_return_iff vertices partition point.fst
      (fixedElectionSCCRegionOrbitFamily vertices permutation data fixed point.fst)).mpr (valid point.fst orbitSource)
    have atComponent := all point.snd
    rw [fixed_election_SCC_orbit_ENTIRE_actual_region_at] at atComponent
    exact Eq.mp (congrArg (fun D => ∀ root,T1T2Collapse (data.regions D).val root) coordinate) atComponent

end ReducibleFlow.Formal
/-! FR718: entire original fixed-graph two-color SCC-orbit count and actual signed return-graph/header fibers. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

theorem election_relation_fixed_ENTIRE_power (permutation : LabelIso V V)
    {E : V → V → Prop} (fixed : electionRelationFixed permutation E) (n : Nat) :
    electionRelationFixed (permutation.power n) E := by
  induction n with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih =>
    intro a b
    rw [label_power_succ_apply,label_power_succ_apply]
    exact (ih a b).trans (fixed _ _)

/-- Entry transport uses every original physical cross arc and the literal
vertex action. No header covariance assumption is supplied. -/
theorem fixed_election_SCC_entry_ENTIRE_physical_power_transport (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (n : Nat) (C D : Quotient data.partition)
    (labels : LabelIso (ElectionPartitionFiber data.partition C) (ElectionPartitionFiber data.partition D))
    (coordinates : ∀ h,(labels.forward h).val=(permutation.power n).forward h.val)
    (h : ElectionPartitionFiber data.partition C) (entry : ElectionAssemblyEntryAt data C h) :
    ElectionAssemblyEntryAt data D (labels.forward h) := by
  have cross := ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data).mp fixed).2.2
  have crossPower := election_relation_fixed_ENTIRE_power permutation cross n
  intro a b edge member
  let x := labels.backward ⟨b,member⟩
  have position : (permutation.power n).forward x.val=b :=
    (coordinates x).symm.trans (congrArg Subtype.val (labels.right_inverse ⟨b,member⟩))
  have original : data.cross ((permutation.power n).backward a) x.val :=
    (crossPower _ _).mpr (by rw [(permutation.power n).right_inverse,position];exact edge)
  exact position.symm.trans ((congrArg (permutation.power n).forward
    (entry _ _ original x.property)).trans (coordinates h).symm)

theorem fixed_election_SCC_orbit_ENTIRE_actual_base_graph (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    ((strongSetOrbitInvariantAtomLabels vertices (fixedElectionSCCPartition permutation data fixed) false orbit).forward
      (fixedElectionSCCRegionOrbitFamily vertices permutation data fixed orbit)).val.val=
      (data.regions (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)).val := rfl

abbrev FixedElectionSCCOrbitAcceptedHeader (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :=
  {h : ElectionAcceptedHeader data (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit) //
    (strongSetOrbitReturn vertices (fixedElectionSCCPartition permutation data fixed) orbit).forward h.val.val=h.val.val}

noncomputable def fixedElectionSCCOrbitAcceptedHeaderListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    FiniteListing (FixedElectionSCCOrbitAcceptedHeader vertices permutation data fixed orbit) :=
  subtypeListing (electionAcceptedHeaderListing vertices data
    (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)) _

noncomputable def fixedElectionSCCOrbitAcceptedHeaderNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) : Nat :=
  finiteCardinality ⟨fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit⟩

/-- The original non-source entry header is fixed by the ACTUAL full
component-orbit return action, because that action preserves incoming arcs
and the physical entry header is unique. -/
theorem fixed_election_SCC_non_source_ENTIRE_actual_return_fixes_entry (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (nonSource : ¬ Source (BlockCross data.cross (Quotient.mk data.partition))
      (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit))
    (h : ElectionPartitionFiber data.partition (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit))
    (entry : ElectionAssemblyEntryAt data _ h) :
    (strongSetOrbitReturn vertices (fixedElectionSCCPartition permutation data fixed) orbit).forward h=h := by
  let partition := fixedElectionSCCPartition permutation data fixed
  exact election_non_source_entry_unique data _ nonSource _ h
    (fixed_election_SCC_entry_ENTIRE_physical_power_transport permutation data fixed
      (StrongSetBlockCyclePeriod vertices partition orbit) _ _ (strongSetOrbitReturn vertices partition orbit)
      (strong_set_orbit_return_value vertices partition orbit) h entry) entry

theorem fixed_election_SCC_non_source_ENTIRE_actual_ordinary_orbit_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (nonSource : ¬ Source (BlockCross data.cross (Quotient.mk data.partition))
      (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)) :
    fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit=
      if ∃ h : ElectionPartitionFiber data.partition
          (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit),
        ElectionAssemblyEntryAt data _ h ∧ T1T2Collapse (data.regions _).val h then 1 else 0 := by
  let C := strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit
  have same : fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit=
      ElectionAcceptedHeaderNumber vertices data C :=
    cardinality_bijection _ _ Subtype.val
      (fun h => ⟨h,fixed_election_SCC_non_source_ENTIRE_actual_return_fixes_entry vertices permutation data fixed orbit
        nonSource h.val.val h.property⟩)
      (fun _ => Subtype.ext rfl) (fun _ => rfl)
  exact same.trans (election_non_source_accepted_header_count vertices data C nonSource)

def fixedElectionSCCPhysicalPowerGraphIso (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (n : Nat) (C D : Quotient data.partition)
    (labels : LabelIso (ElectionPartitionFiber data.partition C) (ElectionPartitionFiber data.partition D))
    (coordinates : ∀ h,(labels.forward h).val=(permutation.power n).forward h.val) :
    GraphIso (data.regions C).val (data.regions D).val where
  forward := labels.forward
  backward := labels.backward
  left_inverse := labels.left_inverse
  right_inverse := labels.right_inverse
  edge_iff a b := (election_assembly_local_iff data C a b).symm.trans
    ((election_relation_fixed_ENTIRE_power permutation fixed n a.val b.val).trans
      (by rw [←coordinates a,←coordinates b];exact election_assembly_local_iff data D _ _))

def fixedElectionSCCOrbitSource (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) : Prop :=
  Source (PermutationOrbitRelation (BlockCross data.cross (Quotient.mk data.partition))
    (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))) orbit

theorem fixed_election_SCC_orbit_ENTIRE_base_source_iff (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    Source (BlockCross data.cross (Quotient.mk data.partition))
      (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit) ↔
      fixedElectionSCCOrbitSource permutation data fixed orbit := by
  have same := fixed_election_SCC_ENTIRE_source_component_orbit_iff permutation data fixed
    (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)
  have member : permutationOrbitOf (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))
      (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)=orbit :=
    permutation_orbit_representative_member
      (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) orbit
  rw [member] at same
  exact same.symm

theorem fixed_election_SCC_orbit_ENTIRE_cell_valid_physical_transport (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (k : Fin (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit))
    (valid : ElectionAssemblyCellValid .every data
      (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)) :
    ElectionAssemblyCellValid .every data
      ((strongSetBlockCycleLabels vertices (fixedElectionSCCPartition permutation data fixed)).forward ⟨orbit,k⟩) := by
  let partition := fixedElectionSCCPartition permutation data fixed
  let C := strongSetOrbitBase partition orbit
  let D := (strongSetBlockCycleLabels vertices partition).forward ⟨orbit,k⟩
  let labels := strongSetOrbitChart vertices partition orbit k
  let iso := fixedElectionSCCPhysicalPowerGraphIso permutation data fixed k.val C D labels
    (strong_set_orbit_chart_value vertices partition orbit k)
  have targetMember : permutationOrbitOf (equivariantPartitionBlockPermutation partition) D=orbit :=
    finite_orbit_position_member (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition) orbit k
  have targetSource : Source (BlockCross data.cross (Quotient.mk data.partition)) D ↔
      fixedElectionSCCOrbitSource permutation data fixed orbit := by
    have same := fixed_election_SCC_ENTIRE_source_component_orbit_iff permutation data fixed D
    rw [targetMember] at same
    exact same.symm
  change ElectionAssemblyCellValid .every data C at valid
  change ElectionAssemblyCellValid .every data D
  unfold ElectionAssemblyCellValid at valid ⊢
  by_cases source : Source (BlockCross data.cross (Quotient.mk data.partition)) D
  · have baseSource := (fixed_election_SCC_orbit_ENTIRE_base_source_iff permutation data fixed orbit).mpr
      (targetSource.mp source)
    rw [ite_eq_left source]
    rw [ite_eq_left baseSource] at valid
    exact graph_iso_every_header (partitionBlockListing vertices data.partition D) iso
      (data.regions C).property.1 valid
  · have nonBaseSource : ¬ Source (BlockCross data.cross (Quotient.mk data.partition)) C :=
      fun baseSource => source (targetSource.mpr
        ((fixed_election_SCC_orbit_ENTIRE_base_source_iff permutation data fixed orbit).mp baseSource))
    rw [ite_eq_right source]
    rw [ite_eq_right nonBaseSource] at valid
    obtain ⟨h,entry,collapse⟩ := valid
    refine ⟨labels.forward h,fixed_election_SCC_entry_ENTIRE_physical_power_transport permutation data fixed
      k.val C D labels (strong_set_orbit_chart_value vertices partition orbit k) h entry,?_⟩
    exact (finite_graph_iso_collapse_iff (partitionBlockListing vertices data.partition C)
      (partitionBlockListing vertices data.partition D) iso h ((data.regions C).property.1 h)).mp collapse

/-- A condition at one actual representative per component orbit recovers
EVERY original SCC cell condition, including all original incoming arcs.
The independent orbit population supplies no componentwise-fixed premise. -/
theorem fixed_election_SCC_ENTIRE_original_cells_all_orbits_iff (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) :
    (∀ orbit,ElectionAssemblyCellValid .every data
      (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)) ↔
      ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid .every data := by
  constructor
  · intro valid
    apply (election_assembly_cells_valid_iff .every data).mp
    intro C
    let labels := strongSetBlockCycleLabels vertices (fixedElectionSCCPartition permutation data fixed)
    let point := labels.backward C
    have atComponent := fixed_election_SCC_orbit_ENTIRE_cell_valid_physical_transport vertices permutation data fixed
      point.fst point.snd (valid point.fst)
    exact Eq.mp (congrArg (ElectionAssemblyCellValid .every data) (labels.right_inverse C)) atComponent
  · intro valid orbit
    exact (election_assembly_cells_valid_iff .every data).mpr valid _

/-- Signed marking corrects ONLY entire source component orbits. Its
ordinary term counts actual return-fixed accepted entry headers. -/
noncomputable def fixedElectionSCCOrbitSourceCorrection (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) : Int :=
  if fixedElectionSCCOrbitSource permutation data fixed orbit then
    (if StrongElectionModeValid .every
      (data.regions (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)).val then 1 else 0) -
      (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int)
  else 0

theorem fixed_election_SCC_orbit_ENTIRE_ordinary_marked_cell_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int) +
        fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed orbit=
      if ElectionAssemblyCellValid .every data
        (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit) then 1 else 0 := by
  unfold fixedElectionSCCOrbitSourceCorrection ElectionAssemblyCellValid
  by_cases source : fixedElectionSCCOrbitSource permutation data fixed orbit
  · have baseSource := (fixed_election_SCC_orbit_ENTIRE_base_source_iff permutation data fixed orbit).mpr source
    rw [ite_eq_left source,ite_eq_left baseSource]
    omega
  · have nonBaseSource := fun baseSource => source
      ((fixed_election_SCC_orbit_ENTIRE_base_source_iff permutation data fixed orbit).mp baseSource)
    rw [ite_eq_right source,ite_eq_right nonBaseSource,Int.add_zero,
      fixed_election_SCC_non_source_ENTIRE_actual_ordinary_orbit_count vertices permutation data fixed orbit nonBaseSource]
    split <;> rfl

noncomputable def fixedElectionSCCOrbitMarkingSum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) : Int :=
  signedBinaryProductSum (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
    (fun orbit => (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int))
    (fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed)

/-- Exact two-color expansion of the ORIGINAL fixed graph's every-election
indicator, over whole actual component orbits. Non-source ordinary
weights are derived from unique physical entries, not postulated. -/
theorem fixed_election_SCC_ENTIRE_original_indicator_two_color_orbit_expansion (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) :
    fixedElectionSCCOrbitMarkingSum vertices permutation data fixed=electionAssemblyIndicator .every data := by
  refine (signed_binary_product_expansion (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
    (fixedElectionSCCOrbitListing vertices permutation data fixed).nodup
    (fun orbit => (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int))
    (fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed)).trans ?_
  have rows := List.map_congr_left
    (l:=(fixedElectionSCCOrbitListing vertices permutation data fixed).elements)
    (fun orbit _ => fixed_election_SCC_orbit_ENTIRE_ordinary_marked_cell_weight vertices permutation data fixed orbit)
  refine (congrArg List.prod rows).trans ((signed_indicator_product
    (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
    (fun orbit => ElectionAssemblyCellValid .every data
      (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit))).trans ?_)
  have allIff : AllHit (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
      (fun orbit => ElectionAssemblyCellValid .every data
        (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)) ↔
      ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid .every data :=
    (Iff.intro (fun all orbit => all orbit ((fixedElectionSCCOrbitListing vertices permutation data fixed).complete orbit))
      (fun all orbit _ => all orbit)).trans
        (fixed_election_SCC_ENTIRE_original_cells_all_orbits_iff vertices permutation data fixed)
  unfold electionAssemblyIndicator
  by_cases valid : ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid .every data
  · rw [ite_eq_left (allIff.mpr valid),ite_eq_left valid]
  · rw [ite_eq_right (fun all => valid (allIff.mp all)),ite_eq_right valid]

theorem fixed_election_SCC_ENTIRE_non_source_marked_orbit_zero (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) → Prop)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) (selected : marked orbit)
    (nonSource : ¬ fixedElectionSCCOrbitSource permutation data fixed orbit) :
    signedMarkedProduct (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
      (fun orbit => (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int))
      (fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed) marked=0 :=
  signed_marked_product_zero_at (fixedElectionSCCOrbitListing vertices permutation data fixed).elements _ _ marked orbit
    ((fixedElectionSCCOrbitListing vertices permutation data fixed).complete orbit) selected
    (by unfold fixedElectionSCCOrbitSourceCorrection;rw [ite_eq_right nonSource])

abbrev FixedElectionUnderlyingSCCAssembly (permutation : LabelIso V V) :=
  {data : ElectionSCCAssembly V // ElectionSCCAssemblyFixed permutation data}

noncomputable def fixedElectionUnderlyingSCCAssemblyListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (FixedElectionUnderlyingSCCAssembly permutation) :=
  subtypeListing (electionAssemblyListing vertices) _

theorem actual_fixed_election_ENTIRE_original_graph_indicator_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements.map
        (fun data => electionAssemblyIndicator .every data.val)).sum := by
  let listing := fixedElectionUnderlyingSCCAssemblyListing vertices permutation
  let valid := fun data : FixedElectionUnderlyingSCCAssembly permutation =>
    ElectionAssemblyNonSourceValid data.val ∧ ElectionAssemblySourcesValid .every data.val
  have reordered : finiteCardinality ⟨subtypeListing listing valid⟩=
      finiteCardinality ⟨fixedElectionSCCAssemblyListing vertices .every permutation⟩ :=
    cardinality_bijection _ _
      (fun data => ⟨⟨data.val.val,data.property⟩,data.val.property⟩)
      (fun data => ⟨⟨data.val.val,data.property⟩,data.val.property⟩)
      (fun _ => Subtype.ext (Subtype.ext rfl)) (fun _ => Subtype.ext (Subtype.ext rfl))
  have filtered := weighted_subtype_sum_integer listing valid (fun _ => 1)
  have ones := finite_listing_ones_integer (subtypeListing listing valid)
  have counted := (actual_fixed_election_ENTIRE_original_graph_independent_SCC_assembly_count vertices .every permutation).trans
    reordered.symm
  exact (congrArg (fun n : Nat => (n : Int)) counted).trans (ones.symm.trans filtered)

/-- ENTIRE original fixed every-election graph count, including empty
graphs, as the signed two-color sum on independent fixed SCC assemblies
and WHOLE actual component orbits. All cross arcs remain physical. -/
theorem actual_fixed_election_ENTIRE_original_graph_two_color_orbit_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements.map (fun data =>
        fixedElectionSCCOrbitMarkingSum vertices permutation data.val
          ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property))).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_indicator_sum vertices permutation).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  exact (fixed_election_SCC_ENTIRE_original_indicator_two_color_orbit_expansion vertices permutation data.val _).symm

abbrev ReturnFixedValidHeader (permutation : LabelIso V V) (E : V → V → Prop) :=
  {h : ValidHeader E // permutation.forward h.val=h.val}

noncomputable def returnFixedValidHeaderListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (E : V → V → Prop) : FiniteListing (ReturnFixedValidHeader permutation E) :=
  subtypeListing (validHeaderListing vertices E) _

noncomputable def returnFixedValidHeaderNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (E : V → V → Prop) : Nat :=
  finiteCardinality ⟨returnFixedValidHeaderListing vertices permutation E⟩

/-- At an actual source orbit the entry condition is vacuous. BOTH maps
identify its ordinary accepted fiber with the original graph's valid
headers fixed by the full physical return permutation. -/
def fixedElectionSCCSourceOrbitHeaderLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (source : fixedElectionSCCOrbitSource permutation data fixed orbit) :
    LabelIso (FixedElectionSCCOrbitAcceptedHeader vertices permutation data fixed orbit)
      (ReturnFixedValidHeader (strongSetOrbitReturn vertices (fixedElectionSCCPartition permutation data fixed) orbit)
        (data.regions (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)).val) where
  forward h := ⟨h.val.val,h.property⟩
  backward h := ⟨⟨h.val,election_source_entry_vacuous data _
    ((fixed_election_SCC_orbit_ENTIRE_base_source_iff permutation data fixed orbit).mpr source) h.val.val⟩,h.property⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext rfl

theorem fixed_election_SCC_source_ENTIRE_actual_ordinary_return_fiber_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (source : fixedElectionSCCOrbitSource permutation data fixed orbit) :
    fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit=
      returnFixedValidHeaderNumber
        (partitionBlockListing vertices data.partition (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit))
        (strongSetOrbitReturn vertices (fixedElectionSCCPartition permutation data fixed) orbit)
        (data.regions (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)).val :=
  cardinality_bijection _ _ (fixedElectionSCCSourceOrbitHeaderLabels vertices permutation data fixed orbit source).forward
    (fixedElectionSCCSourceOrbitHeaderLabels vertices permutation data fixed orbit source).backward
    (fixedElectionSCCSourceOrbitHeaderLabels vertices permutation data fixed orbit source).left_inverse
    (fixedElectionSCCSourceOrbitHeaderLabels vertices permutation data fixed orbit source).right_inverse

def invariantStrongGraphFixedHeaderLabels (permutation : LabelIso V V) :
    LabelIso (Sigma (fun atom : StrongSetInvariantAtom permutation false => ReturnFixedValidHeader permutation atom.val.val))
      (PointedEquivariantRegion permutation) where
  forward data := ⟨⟨data.snd.val.val,data.snd.property⟩,
    ⟨⟨data.fst.val.val,data.fst.val.property.1,data.fst.val.property.2,data.snd.val.property⟩,data.fst.property⟩⟩
  backward region := ⟨⟨⟨region.snd.val.val,region.snd.val.property.1,region.snd.val.property.2.1⟩,region.snd.property⟩,
    ⟨⟨region.fst.val,region.snd.val.property.2.2⟩,region.fst.property⟩⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- Exact graph/header incidence count on the genuine unpointed strong
return-graph population. Summing its fixed valid headers recovers the
ordinary pointed-region kernel; no fixed-root existence premise. -/
theorem invariant_strong_graph_ENTIRE_actual_fixed_valid_header_mass (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ((strongSetInvariantAtomListing vertices permutation false).elements.map
      (fun atom => returnFixedValidHeaderNumber vertices permutation atom.val.val)).sum=
      finiteCardinality ⟨pointedEquivariantRegionListing vertices permutation⟩ := by
  let listing := sigmaListing (strongSetInvariantAtomListing vertices permutation false)
    (fun atom => returnFixedValidHeaderListing vertices permutation atom.val.val)
  have counted := cardinality_sigma (strongSetInvariantAtomListing vertices permutation false)
    (fun atom => ⟨returnFixedValidHeaderListing vertices permutation atom.val.val⟩) ⟨listing⟩
  have fibers : finiteCardinality ⟨listing⟩=finiteCardinality ⟨pointedEquivariantRegionListing vertices permutation⟩ :=
    cardinality_bijection _ _ (invariantStrongGraphFixedHeaderLabels permutation).forward
      (invariantStrongGraphFixedHeaderLabels permutation).backward
      (invariantStrongGraphFixedHeaderLabels permutation).left_inverse
      (invariantStrongGraphFixedHeaderLabels permutation).right_inverse
  exact counted.symm.trans fibers

theorem invariant_strong_graph_ENTIRE_actual_all_valid_indicator_mass (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ((strongSetInvariantAtomListing vertices permutation false).elements.map
      (fun atom => if strongAtomAllRootsValid atom.val then (1 : Int) else 0)).sum=
      (actualAllValidStrongFixedNumber vertices permutation : Int) := by
  have filtered := weighted_subtype_sum_integer (strongSetInvariantAtomListing vertices permutation false)
    (fun atom => strongAtomAllRootsValid atom.val) (fun _ => 1)
  have ones := finite_listing_ones_integer (allValidStrongInvariantAtomListing vertices permutation)
  exact filtered.symm.trans (ones.trans (congrArg (fun n : Nat => (n : Int))
    (all_valid_strong_invariant_ENTIRE_original_graph_count vertices permutation)))

/-- The marked return content is the ACTUAL all-valid fixed graph count
minus the ACTUAL ordinary pointed-region count. This is derived by both
incidence inverses, not assumed as a colored-population specification. -/
theorem equivariant_election_marked_return_ENTIRE_actual_Vall_minus_ordinary (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ((strongSetInvariantAtomListing vertices permutation false).elements.map (fun atom =>
      (if strongAtomAllRootsValid atom.val then (1 : Int) else 0) -
        (returnFixedValidHeaderNumber vertices permutation atom.val.val : Int))).sum=
      (actualAllValidStrongFixedNumber vertices permutation : Int) -
        (finiteCardinality ⟨pointedEquivariantRegionListing vertices permutation⟩ : Int) := by
  simp only [Int.sub_eq_add_neg]
  rw [sum_map_add_integer,sum_map_neg_integer,
    invariant_strong_graph_ENTIRE_actual_all_valid_indicator_mass,sum_map_nat_cast,
    invariant_strong_graph_ENTIRE_actual_fixed_valid_header_mass]

/-- Join the signed marked weight in the ENTIRE fixed-graph two-color sum
to its ACTUAL return-invariant graph and physical return-header fiber. -/
theorem fixed_election_SCC_source_ENTIRE_marked_actual_return_graph_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (source : fixedElectionSCCOrbitSource permutation data fixed orbit) :
    fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed orbit=
      (if strongAtomAllRootsValid
        ((strongSetOrbitInvariantAtomLabels vertices (fixedElectionSCCPartition permutation data fixed) false orbit).forward
          (fixedElectionSCCRegionOrbitFamily vertices permutation data fixed orbit)).val then (1 : Int) else 0) -
        (returnFixedValidHeaderNumber
          (partitionBlockListing vertices data.partition (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit))
          (strongSetOrbitReturn vertices (fixedElectionSCCPartition permutation data fixed) orbit)
          ((strongSetOrbitInvariantAtomLabels vertices (fixedElectionSCCPartition permutation data fixed) false orbit).forward
            (fixedElectionSCCRegionOrbitFamily vertices permutation data fixed orbit)).val.val : Int) := by
  unfold fixedElectionSCCOrbitSourceCorrection
  rw [ite_eq_left source]
  exact congrArg (fun n : Nat =>
    (if StrongElectionModeValid .every
      (data.regions (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)).val then (1 : Int) else 0) -
      (n : Int)) (fixed_election_SCC_source_ENTIRE_actual_ordinary_return_fiber_count vertices permutation data fixed orbit source)

end ReducibleFlow.Formal
/-! FR719: BOTH global physical header/orbit-return inverses and ENTIRE original fixed-graph colored physical-header count. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

/-- Independent actual accepted header choices in EVERY member SCC of
one whole component orbit, constrained by the literal physical action.
Each choice retains both original root validity and incoming-cross entry. -/
abbrev FixedElectionSCCWholeOrbitHeaders (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :=
  {headers : (k : Fin (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit)) →
      ElectionAcceptedHeader data ((strongSetBlockCycleLabels vertices
        (fixedElectionSCCPartition permutation data fixed)).forward ⟨orbit,k⟩) //
    ∀ k,(headers ((cyclicPermutation (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit)
      (finite_orbit_period_positive (quotientListing vertices data.partition)
        (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) orbit)).forward k)).val.val.val=
      permutation.forward (headers k).val.val.val}

noncomputable def fixedElectionSCCWholeOrbitHeaderListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    FiniteListing (FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit) :=
  subtypeListing (generalPiListing
    (finListing (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit))
    (fun k => electionAcceptedHeaderListing vertices data ((strongSetBlockCycleLabels vertices
      (fixedElectionSCCPartition permutation data fixed)).forward ⟨orbit,k⟩))) _

/-- ALL coordinates of the actual orbit's headers are forced by the
original physical permutation word. No coordinate order is assumed. -/
theorem fixed_election_SCC_whole_header_orbit_ENTIRE_physical_word (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (headers : FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit)
    (k : Fin (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit)) :
    (headers.val k).val.val.val=(permutation.power k.val).forward
      (headers.val ⟨0,finite_orbit_period_positive (quotientListing vertices data.partition)
        (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) orbit⟩).val.val.val := by
  let partition := fixedElectionSCCPartition permutation data fixed
  let period := StrongSetBlockCyclePeriod vertices partition orbit
  have positive : 0<period := finite_orbit_period_positive (quotientListing vertices data.partition)
    (equivariantPartitionBlockPermutation partition) orbit
  let zero : Fin period := ⟨0,positive⟩
  let action := cyclicPermutation period positive
  have all : ∀ n,∀ bound : n<period,(headers.val ⟨n,bound⟩).val.val.val=
      (permutation.power n).forward (headers.val zero).val.val.val := by
    intro n
    induction n with
    | zero => intro bound; rfl
    | succ n ih =>
      intro bound
      let previous : Fin period := ⟨n,by omega⟩
      have next : action.forward previous=(⟨n+1,bound⟩ : Fin period) := by
        apply Fin.ext
        exact (cyclic_permutation_value period positive previous).trans (Nat.mod_eq_of_lt bound)
      exact (congrArg (fun j => (headers.val j).val.val.val) next).symm.trans
        ((headers.property previous).trans ((congrArg permutation.forward (ih previous.isLt)).trans
          (label_power_succ_apply permutation n (headers.val zero).val.val.val).symm))
  exact all k.val k.isLt

theorem fixed_election_SCC_whole_header_orbit_ENTIRE_actual_return_fixed (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (headers : FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit) :
    (strongSetOrbitReturn vertices (fixedElectionSCCPartition permutation data fixed) orbit).forward
      (headers.val ⟨0,finite_orbit_period_positive (quotientListing vertices data.partition)
        (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) orbit⟩).val.val=
      (headers.val ⟨0,finite_orbit_period_positive (quotientListing vertices data.partition)
        (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) orbit⟩).val.val := by
  let partition := fixedElectionSCCPartition permutation data fixed
  let period := StrongSetBlockCyclePeriod vertices partition orbit
  have positive : 0<period := finite_orbit_period_positive (quotientListing vertices data.partition)
    (equivariantPartitionBlockPermutation partition) orbit
  let zero : Fin period := ⟨0,positive⟩
  let last : Fin period := ⟨period-1,by omega⟩
  have final : last.val+1=period := by dsimp [last];omega
  have next : (cyclicPermutation period positive).forward last=zero := by
    apply Fin.ext
    change ((cyclicPermutation period positive).forward last).val=0
    rw [cyclic_permutation_value,final,Nat.mod_self]
  have wrap := (congrArg (fun j => (headers.val j).val.val.val) next).symm.trans
    ((headers.property last).trans ((congrArg permutation.forward
      (fixed_election_SCC_whole_header_orbit_ENTIRE_physical_word vertices permutation data fixed orbit headers last)).trans
      (label_power_succ_apply permutation last.val (headers.val zero).val.val.val).symm))
  apply Subtype.ext
  exact (strong_set_orbit_return_value vertices partition orbit (headers.val zero).val.val).trans
    ((congrArg (fun n => (permutation.power n).forward (headers.val zero).val.val.val) final).symm.trans wrap.symm)

noncomputable def fixedElectionSCCWholeOrbitHeadersToReturn (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (headers : FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit) :
    FixedElectionSCCOrbitAcceptedHeader vertices permutation data fixed orbit :=
  ⟨headers.val ⟨0,finite_orbit_period_positive (quotientListing vertices data.partition)
    (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) orbit⟩,
    fixed_election_SCC_whole_header_orbit_ENTIRE_actual_return_fixed vertices permutation data fixed orbit headers⟩

noncomputable def fixedElectionSCCWholeOrbitHeadersFromReturn (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (header : FixedElectionSCCOrbitAcceptedHeader vertices permutation data fixed orbit) :
    FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit := by
  let partition := fixedElectionSCCPartition permutation data fixed
  let period := StrongSetBlockCyclePeriod vertices partition orbit
  have positive : 0<period := finite_orbit_period_positive (quotientListing vertices data.partition)
    (equivariantPartitionBlockPermutation partition) orbit
  let C := strongSetOrbitBase partition orbit
  let chart := strongSetOrbitChart vertices partition orbit
  let h := header.val.val.val
  refine ⟨fun k => ⟨⟨(chart k).forward h,?_⟩,?_⟩,?_⟩
  · let D := (strongSetBlockCycleLabels vertices partition).forward ⟨orbit,k⟩
    exact (finite_graph_iso_collapse_iff (partitionBlockListing vertices data.partition C)
      (partitionBlockListing vertices data.partition D)
      (fixedElectionSCCPhysicalPowerGraphIso permutation data fixed k.val C D (chart k)
        (strong_set_orbit_chart_value vertices partition orbit k)) h ((data.regions C).property.1 h)).mp header.val.val.property
  · exact fixed_election_SCC_entry_ENTIRE_physical_power_transport permutation data fixed k.val C _ (chart k)
      (strong_set_orbit_chart_value vertices partition orbit k) h header.val.property
  · intro k
    let next := (cyclicPermutation period positive).forward k
    let step := strongSetOrbitPhysicalStep vertices partition orbit k
    have same : step.forward ((chart k).forward h)=(chart next).forward h := by
      by_cases beforeLast : k.val+1<period
      · exact congrArg (fun labels => labels.forward h)
          (strong_set_orbit_chart_next vertices partition orbit k beforeLast)
      · have last : k.val+1=period := by have bound : k.val<period := k.isLt;omega
        exact (congrArg (fun labels => labels.forward h)
          (strong_set_orbit_chart_wrap vertices partition orbit k last)).trans
            (congrArg (chart next).forward header.property)
    exact (congrArg Subtype.val same).symm.trans
      (strong_set_orbit_step_value vertices partition orbit k ((chart k).forward h))

noncomputable def fixedElectionSCCWholeOrbitHeaderReturnLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    LabelIso (FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit)
      (FixedElectionSCCOrbitAcceptedHeader vertices permutation data fixed orbit) where
  forward := fixedElectionSCCWholeOrbitHeadersToReturn vertices permutation data fixed orbit
  backward := fixedElectionSCCWholeOrbitHeadersFromReturn vertices permutation data fixed orbit
  left_inverse headers := by
    apply Subtype.ext
    funext k
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (strong_set_orbit_chart_value vertices (fixedElectionSCCPartition permutation data fixed) orbit k _).trans
      (fixed_election_SCC_whole_header_orbit_ENTIRE_physical_word vertices permutation data fixed orbit headers k).symm
  right_inverse _ := rfl

/-- Independent full physical header families and independent return-fixed
accepted headers have BOTH reconstruction maps and the same exact count. -/
theorem fixed_election_SCC_whole_header_orbit_ENTIRE_actual_return_fiber_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    finiteCardinality ⟨fixedElectionSCCWholeOrbitHeaderListing vertices permutation data fixed orbit⟩=
      fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit :=
  cardinality_bijection _ _ (fixedElectionSCCWholeOrbitHeaderReturnLabels vertices permutation data fixed orbit).forward
    (fixedElectionSCCWholeOrbitHeaderReturnLabels vertices permutation data fixed orbit).backward
    (fixedElectionSCCWholeOrbitHeaderReturnLabels vertices permutation data fixed orbit).left_inverse
    (fixedElectionSCCWholeOrbitHeaderReturnLabels vertices permutation data fixed orbit).right_inverse

/-- Original accepted header assignments on ALL actual SCCs, with the
literal physical covariance. This population is defined independently
from the orbit/return reconstruction. -/
abbrev FixedElectionSCCAllAcceptedHeaders (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) :=
  {headers : (C : Quotient data.partition) → ElectionAcceptedHeader data C //
    ∀ C,(headers ((equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)).forward C)).val.val.val=
      permutation.forward (headers C).val.val.val}

noncomputable def fixedElectionSCCAllAcceptedHeaderListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) :
    FiniteListing (FixedElectionSCCAllAcceptedHeaders permutation data fixed) :=
  subtypeListing (generalPiListing (quotientListing vertices data.partition)
    (electionAcceptedHeaderListing vertices data)) _

noncomputable def fixedElectionSCCAllHeadersToOrbits (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (headers : FixedElectionSCCAllAcceptedHeaders permutation data fixed) :
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) →
      FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit := by
  let partition := fixedElectionSCCPartition permutation data fixed
  let labels := strongSetBlockCycleLabels vertices partition
  intro orbit
  refine ⟨fun k => headers.val (labels.forward ⟨orbit,k⟩),?_⟩
  intro k
  exact (congrArg (fun C => (headers.val C).val.val.val)
    (finite_orbit_coordinates_vertex_commutes (quotientListing vertices data.partition)
      (equivariantPartitionBlockPermutation partition) ⟨orbit,k⟩)).trans (headers.property (labels.forward ⟨orbit,k⟩))

noncomputable def fixedElectionSCCAllHeadersFromOrbits (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (headers : (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) →
      FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit) :
    FixedElectionSCCAllAcceptedHeaders permutation data fixed := by
  let partition := fixedElectionSCCPartition permutation data fixed
  let labels := strongSetBlockCycleLabels vertices partition
  let fiber := fun C => ElectionAcceptedHeader data C
  let assembled := dependentPiPushforward labels fiber (fun point => (headers point.fst).val point.snd)
  have atForward point : assembled (labels.forward point)=(headers point.fst).val point.snd :=
    dependent_pi_pushforward_at_forward labels fiber (fun point => (headers point.fst).val point.snd) point
  refine ⟨assembled,?_⟩
  intro C
  obtain ⟨point,rfl⟩ : ∃ point,labels.forward point=C := ⟨labels.backward C,labels.right_inverse C⟩
  let next := (cyclicAtlasPermutation (StrongSetBlockCyclePeriod vertices partition)
    (finite_orbit_period_positive (quotientListing vertices data.partition)
      (equivariantPartitionBlockPermutation partition))).forward point
  have commutes : labels.forward next=(equivariantPartitionBlockPermutation partition).forward (labels.forward point) :=
    finite_orbit_coordinates_vertex_commutes (quotientListing vertices data.partition)
      (equivariantPartitionBlockPermutation partition) point
  exact (congrArg (fun D => (assembled D).val.val.val) commutes).symm.trans
    ((congrArg (fun h => h.val.val.val) (atForward next)).trans
      ((headers point.fst).property point.snd |>.trans
        (congrArg (fun h => permutation.forward h.val.val.val) (atForward point)).symm))

noncomputable def fixedElectionSCCAllHeaderOrbitLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) :
    LabelIso (FixedElectionSCCAllAcceptedHeaders permutation data fixed)
      ((orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) →
        FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit) where
  forward := fixedElectionSCCAllHeadersToOrbits vertices permutation data fixed
  backward := fixedElectionSCCAllHeadersFromOrbits vertices permutation data fixed
  left_inverse headers := Subtype.ext
    (dependent_pi_push_pull (strongSetBlockCycleLabels vertices (fixedElectionSCCPartition permutation data fixed))
      (fun C => ElectionAcceptedHeader data C) headers.val)
  right_inverse headers := by
    funext orbit
    apply Subtype.ext
    funext k
    exact dependent_pi_pushforward_at_forward
      (strongSetBlockCycleLabels vertices (fixedElectionSCCPartition permutation data fixed))
      (fun C => ElectionAcceptedHeader data C) (fun point => (headers point.fst).val point.snd) ⟨orbit,k⟩

/-- Global original accepted header assignments factor over actual whole
component orbits, with BOTH global reconstruction maps and exact counts. -/
theorem fixed_election_SCC_ALL_physical_headers_ENTIRE_actual_orbit_product (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) :
    finiteCardinality ⟨fixedElectionSCCAllAcceptedHeaderListing vertices permutation data fixed⟩=
      ((fixedElectionSCCOrbitListing vertices permutation data fixed).elements.map
        (fun orbit => fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit)).prod := by
  let indices := fixedElectionSCCOrbitListing vertices permutation data fixed
  let fibers := fixedElectionSCCWholeOrbitHeaderListing vertices permutation data fixed
  let labels := fixedElectionSCCAllHeaderOrbitLabels vertices permutation data fixed
  have product := (cardinality_bijection ⟨fixedElectionSCCAllAcceptedHeaderListing vertices permutation data fixed⟩
    ⟨generalPiListing indices fibers⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans
      (cardinality_pi_general indices (fun orbit => ⟨fibers orbit⟩) ⟨generalPiListing indices fibers⟩)
  exact product.trans (congrArg List.prod (List.map_congr_left (fun orbit _ =>
    fixed_election_SCC_whole_header_orbit_ENTIRE_actual_return_fiber_count vertices permutation data fixed orbit)))

noncomputable def fixedElectionSCCUnmarkedWholeHeaderListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) → Prop) :
    FiniteListing ((orbit : {orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) // ¬ marked orbit}) →
      FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit.val) :=
  generalPiListing (subtypeListing (fixedElectionSCCOrbitListing vertices permutation data fixed) (fun orbit => ¬ marked orbit))
    (fun orbit => fixedElectionSCCWholeOrbitHeaderListing vertices permutation data fixed orbit.val)

theorem fixed_election_SCC_unmarked_physical_headers_ENTIRE_actual_orbit_product (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) → Prop) :
    finiteCardinality ⟨fixedElectionSCCUnmarkedWholeHeaderListing vertices permutation data fixed marked⟩=
      ((subtypeListing (fixedElectionSCCOrbitListing vertices permutation data fixed) (fun orbit => ¬ marked orbit)).elements.map
        (fun orbit => fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit.val)).prod := by
  have product := cardinality_pi_general
    (subtypeListing (fixedElectionSCCOrbitListing vertices permutation data fixed) (fun orbit => ¬ marked orbit))
    (fun orbit => ⟨fixedElectionSCCWholeOrbitHeaderListing vertices permutation data fixed orbit.val⟩)
    ⟨fixedElectionSCCUnmarkedWholeHeaderListing vertices permutation data fixed marked⟩
  exact product.trans (congrArg List.prod (List.map_congr_left (fun orbit _ =>
    fixed_election_SCC_whole_header_orbit_ENTIRE_actual_return_fiber_count vertices permutation data fixed orbit.val)))

/-- Literal signed marked source corrections times the counted independent
unmarked WHOLE physical header families. No family is defined by the
inverse of the original graph extraction. -/
noncomputable def fixedElectionSCCPhysicalColoredWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) → Prop) : Int :=
  ((subtypeListing (fixedElectionSCCOrbitListing vertices permutation data fixed) marked).elements.map
    (fun orbit => fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed orbit.val)).prod *
    (finiteCardinality ⟨fixedElectionSCCUnmarkedWholeHeaderListing vertices permutation data fixed marked⟩ : Int)

theorem fixed_election_SCC_ENTIRE_two_color_actual_physical_header_fibers (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) → Prop) :
    signedMarkedProduct (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
      (fun orbit => (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int))
      (fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed) marked=
        fixedElectionSCCPhysicalColoredWeight vertices permutation data fixed marked := by
  classical
  refine (@signed_marked_product_subtype_split
    (StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed))
    (fixedElectionSCCOrbitListing vertices permutation data fixed)
    (fun orbit => (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int))
    (fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed) marked
      (fun orbit => Classical.propDecidable (marked orbit))).trans ?_
  unfold fixedElectionSCCPhysicalColoredWeight
  apply congrArg (fun n : Int =>
    ((subtypeListing (fixedElectionSCCOrbitListing vertices permutation data fixed) marked).elements.map
      (fun orbit => fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed orbit.val)).prod * n)
  exact (product_map_nat_cast _ _).trans (congrArg (fun n : Nat => (n : Int))
    (fixed_election_SCC_unmarked_physical_headers_ENTIRE_actual_orbit_product vertices permutation data fixed marked).symm)

/-- ENTIRE original fixed every-election graph count as independently
counted physical unmarked header families with genuine signed marked
source-return weights, including all empty cases. -/
theorem actual_fixed_election_ENTIRE_original_graph_colored_physical_header_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements.map (fun data : FixedElectionUnderlyingSCCAssembly permutation =>
        let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
        ((predicateCandidates (fixedElectionSCCOrbitListing vertices permutation data.val fixed).elements).map
          (fun marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data.val fixed) → Prop =>
            fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked)).sum)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_two_color_orbit_sum vertices permutation).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  unfold fixedElectionSCCOrbitMarkingSum signedBinaryProductSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  exact fixed_election_SCC_ENTIRE_two_color_actual_physical_header_fibers vertices permutation data.val _ marked

end ReducibleFlow.Formal
/-! FR720: BOTH original fixed-SCC/independent physical partition-return-cross inverses and complete colored graph-count regrouping. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

/-- Independent original physical cross edges on an actual equivariant
partition. All original outside-block and acyclic-condensation conditions
are retained; no strong-region or header choice occurs in this type. -/
abbrev FixedElectionPartitionCrossGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :=
  {cross : ElectionPartitionCrossGraph partition.val // electionRelationFixed permutation cross.val}

noncomputable def fixedElectionPartitionCrossGraphListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (FixedElectionPartitionCrossGraph partition) :=
  subtypeListing (electionPartitionCrossGraphListing vertices partition.val) _

def fixedElectionAssemblyFromIndependent {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (cross : FixedElectionPartitionCrossGraph partition) : FixedElectionUnderlyingSCCAssembly permutation := by
  let data := electionPartitionAssembly partition.val regions.val cross.val
  refine ⟨data,partition.property,?_,cross.property⟩
  exact strong_set_covariance_invariant
    ⟨partition,(strongSetSectionLabels partition false).backward regions⟩

abbrev FixedElectionIndependentFiberRows (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    StrongSetAtomSection partition false × FixedElectionPartitionCrossGraph partition)

def fixedElectionIndependentFiberLabels (permutation : LabelIso V V) :
    LabelIso (FixedElectionUnderlyingSCCAssembly permutation) (FixedElectionIndependentFiberRows permutation) where
  forward data :=
    let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
    ⟨⟨data.val.partition,data.property.1⟩,
      fixedElectionSCCStrongSection permutation data.val fixed,
      ⟨⟨data.val.cross,data.val.cross_outside,data.val.cross_acyclic⟩,data.property.2.2⟩⟩
  backward data := fixedElectionAssemblyFromIndependent data.fst data.snd.fst data.snd.snd
  left_inverse data := by rcases data with ⟨⟨partition,regions,cross,outside,acyclic⟩,invariant⟩;rfl
  right_inverse data := by rcases data with ⟨⟨partition,invariant⟩,⟨regions,coherent⟩,⟨⟨cross,outside,acyclic⟩,fixed⟩⟩;rfl

noncomputable def fixedElectionIndependentFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (FixedElectionIndependentFiberRows permutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (fun partition =>
    productListing (strongSetAtomSectionListing vertices partition false)
      (fixedElectionPartitionCrossGraphListing vertices partition))

/-- Arbitrary signed weights transport over BOTH independent fixed-data
inverse maps and then separate over the full original partition, strong
regions and physical cross populations. -/
theorem fixed_election_assembly_ENTIRE_independent_partition_region_cross_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (weight : FixedElectionUnderlyingSCCAssembly permutation → Int) :
    ((fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements.map weight).sum=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((strongSetAtomSectionListing vertices partition false).elements.map (fun regions =>
          ((fixedElectionPartitionCrossGraphListing vertices partition).elements.map
            (fun cross => weight (fixedElectionAssemblyFromIndependent partition regions cross))).sum)).sum)).sum := by
  let targetWeight := fun data : FixedElectionIndependentFiberRows permutation =>
    weight (fixedElectionAssemblyFromIndependent data.fst data.snd.fst data.snd.snd)
  have transported := weighted_sum_relabel_integer (fixedElectionUnderlyingSCCAssemblyListing vertices permutation)
    (fixedElectionIndependentFiberListing vertices permutation) (fixedElectionIndependentFiberLabels permutation)
    weight targetWeight (fun data => congrArg weight ((fixedElectionIndependentFiberLabels permutation).left_inverse data).symm)
  refine transported.trans ?_
  unfold fixedElectionIndependentFiberListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact weighted_product_sum_integer _ _ _

theorem fixed_election_assembly_ENTIRE_independent_partition_region_cross_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    finiteCardinality ⟨fixedElectionUnderlyingSCCAssemblyListing vertices permutation⟩=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        finiteCardinality ⟨strongSetAtomSectionListing vertices partition false⟩ *
          finiteCardinality ⟨fixedElectionPartitionCrossGraphListing vertices partition⟩)).sum := by
  have transported := cardinality_bijection ⟨fixedElectionUnderlyingSCCAssemblyListing vertices permutation⟩
    ⟨fixedElectionIndependentFiberListing vertices permutation⟩
    (fixedElectionIndependentFiberLabels permutation).forward (fixedElectionIndependentFiberLabels permutation).backward
    (fixedElectionIndependentFiberLabels permutation).left_inverse (fixedElectionIndependentFiberLabels permutation).right_inverse
  have partitioned := cardinality_sigma (equivariantSetPartitionListing vertices permutation)
    (fun partition => ⟨productListing (strongSetAtomSectionListing vertices partition false)
      (fixedElectionPartitionCrossGraphListing vertices partition)⟩)
    ⟨fixedElectionIndependentFiberListing vertices permutation⟩
  refine transported.trans (partitioned.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact cardinality_product _ _ _

/-- All-order original fixed every-election graph count, now grouped by
independent physical SCC partition, covariant strong regions and fixed
cross edges. Their validity is evaluated only after reconstruction. -/
theorem actual_fixed_election_ENTIRE_original_graph_independent_fiber_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((strongSetAtomSectionListing vertices partition false).elements.map (fun regions =>
          ((fixedElectionPartitionCrossGraphListing vertices partition).elements.map (fun cross =>
            electionAssemblyIndicator .every (fixedElectionAssemblyFromIndependent partition regions cross).val)).sum)).sum)).sum :=
  (actual_fixed_election_ENTIRE_original_graph_indicator_sum vertices permutation).trans
    (fixed_election_assembly_ENTIRE_independent_partition_region_cross_sum vertices permutation
      (fun data => electionAssemblyIndicator .every data.val))

abbrev FixedElectionPartitionReturnGraphs (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :=
  (orbit : StrongSetBlockOrbit partition) → StrongSetInvariantAtom (strongSetOrbitReturn vertices partition orbit) false

noncomputable def fixedElectionPartitionReturnGraphListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) : FiniteListing (FixedElectionPartitionReturnGraphs vertices partition) :=
  generalPiListing (equivariantPartitionBlockOrbitListing vertices partition) (fun orbit =>
    strongSetInvariantAtomListing (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit) false)

/-- Existing actual full-word monodromy and BOTH inverse maps apply
fiberwise over EVERY real component orbit of the original partition. -/
noncomputable def fixedElectionPartitionReturnGraphLabels (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :
    LabelIso (StrongSetAtomSection partition false) (FixedElectionPartitionReturnGraphs vertices partition) :=
  (strongSetOrbitProductLabels vertices partition false).trans
    (dependentPiFiberwiseLabels (fun orbit => StrongSetOrbitFamily vertices partition false orbit)
      (fun orbit => StrongSetInvariantAtom (strongSetOrbitReturn vertices partition orbit) false)
      (strongSetOrbitInvariantAtomLabels vertices partition false))

abbrev FixedElectionIndependentReturnRows (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    FixedElectionPartitionReturnGraphs vertices partition × FixedElectionPartitionCrossGraph partition)

noncomputable def fixedElectionIndependentReturnLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso (FixedElectionIndependentFiberRows permutation) (FixedElectionIndependentReturnRows vertices permutation) where
  forward data := ⟨data.fst,(fixedElectionPartitionReturnGraphLabels vertices data.fst).forward data.snd.fst,data.snd.snd⟩
  backward data := ⟨data.fst,(fixedElectionPartitionReturnGraphLabels vertices data.fst).backward data.snd.fst,data.snd.snd⟩
  left_inverse := by
    rintro ⟨partition,regions,cross⟩
    exact congrArg (fun regions => (⟨partition,regions,cross⟩ : FixedElectionIndependentFiberRows permutation))
      ((fixedElectionPartitionReturnGraphLabels vertices partition).left_inverse regions)
  right_inverse := by
    rintro ⟨partition,graphs,cross⟩
    exact congrArg (fun graphs => (⟨partition,graphs,cross⟩ : FixedElectionIndependentReturnRows vertices permutation))
      ((fixedElectionPartitionReturnGraphLabels vertices partition).right_inverse graphs)

noncomputable def fixedElectionReturnFiberLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso (FixedElectionUnderlyingSCCAssembly permutation) (FixedElectionIndependentReturnRows vertices permutation) :=
  (fixedElectionIndependentFiberLabels permutation).trans (fixedElectionIndependentReturnLabels vertices permutation)

noncomputable def fixedElectionAssemblyFromIndependentReturns (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (graphs : FixedElectionPartitionReturnGraphs vertices partition)
    (cross : FixedElectionPartitionCrossGraph partition) : FixedElectionUnderlyingSCCAssembly permutation :=
  fixedElectionAssemblyFromIndependent partition ((fixedElectionPartitionReturnGraphLabels vertices partition).backward graphs) cross

noncomputable def fixedElectionIndependentReturnListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (FixedElectionIndependentReturnRows vertices permutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (fun partition =>
    productListing (fixedElectionPartitionReturnGraphListing vertices partition)
      (fixedElectionPartitionCrossGraphListing vertices partition))

/-- The independent return coordinate is the literal ORIGINAL region
graph on its actual base SCC. Its graph is not replaced by a grammar. -/
theorem fixed_election_return_fibers_ENTIRE_original_base_graph (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : FixedElectionUnderlyingSCCAssembly permutation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data.val
      ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property))) :
    (((fixedElectionReturnFiberLabels vertices permutation).forward data).snd.fst orbit).val.val=
      (data.val.regions (strongSetOrbitBase (fixedElectionSCCPartition permutation data.val
        ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property)) orbit)).val := rfl

theorem fixed_election_return_fibers_ENTIRE_original_physical_cross (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : FixedElectionUnderlyingSCCAssembly permutation) :
    ((fixedElectionReturnFiberLabels vertices permutation).forward data).snd.snd.val.val=data.val.cross := rfl

/-- Arbitrary signed original-graph weights regroup over independent
actual partition, all return-invariant strong graphs, and physical cross
edges. This identifies the ENTIRE original population in both directions. -/
theorem fixed_election_assembly_ENTIRE_independent_actual_return_cross_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (weight : FixedElectionUnderlyingSCCAssembly permutation → Int) :
    ((fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements.map weight).sum=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((fixedElectionPartitionReturnGraphListing vertices partition).elements.map (fun graphs =>
          ((fixedElectionPartitionCrossGraphListing vertices partition).elements.map
            (fun cross => weight (fixedElectionAssemblyFromIndependentReturns vertices partition graphs cross))).sum)).sum)).sum := by
  let targetWeight := fun data : FixedElectionIndependentReturnRows vertices permutation =>
    weight (fixedElectionAssemblyFromIndependentReturns vertices data.fst data.snd.fst data.snd.snd)
  have transported := weighted_sum_relabel_integer (fixedElectionUnderlyingSCCAssemblyListing vertices permutation)
    (fixedElectionIndependentReturnListing vertices permutation) (fixedElectionReturnFiberLabels vertices permutation)
    weight targetWeight (fun data => congrArg weight ((fixedElectionReturnFiberLabels vertices permutation).left_inverse data).symm)
  refine transported.trans ?_
  unfold fixedElectionIndependentReturnListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact weighted_product_sum_integer _ _ _

theorem actual_fixed_election_ENTIRE_original_graph_independent_return_cross_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((fixedElectionPartitionReturnGraphListing vertices partition).elements.map (fun graphs =>
          ((fixedElectionPartitionCrossGraphListing vertices partition).elements.map (fun cross =>
            electionAssemblyIndicator .every
              (fixedElectionAssemblyFromIndependentReturns vertices partition graphs cross).val)).sum)).sum)).sum :=
  (actual_fixed_election_ENTIRE_original_graph_indicator_sum vertices permutation).trans
    (fixed_election_assembly_ENTIRE_independent_actual_return_cross_sum vertices permutation
      (fun data => electionAssemblyIndicator .every data.val))

/-- Reconstructing independent return graphs and extracting the ACTUAL
original SCC-orbit return coordinate recovers EVERY supplied graph. -/
theorem fixed_election_independent_returns_ENTIRE_actual_orbit_coordinate (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (graphs : FixedElectionPartitionReturnGraphs vertices partition) (cross : FixedElectionPartitionCrossGraph partition)
    (orbit : StrongSetBlockOrbit partition) :
    let data := fixedElectionAssemblyFromIndependentReturns vertices partition graphs cross
    let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
    (strongSetOrbitInvariantAtomLabels vertices partition false orbit).forward
      (fixedElectionSCCRegionOrbitFamily vertices permutation data.val fixed orbit)=graphs orbit :=
  congrArg (fun f => f orbit) ((fixedElectionPartitionReturnGraphLabels vertices partition).right_inverse graphs)

/-- Marked source content on the independent rows uses EXACTLY their
supplied actual return graph, original all-root validity and return-fixed
valid-header mass. Source status depends ONLY on physical cross edges. -/
theorem fixed_election_independent_returns_ENTIRE_signed_source_graph_weight (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (graphs : FixedElectionPartitionReturnGraphs vertices partition) (cross : FixedElectionPartitionCrossGraph partition)
    (orbit : StrongSetBlockOrbit partition) :
    let data := fixedElectionAssemblyFromIndependentReturns vertices partition graphs cross
    let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
    fixedElectionSCCOrbitSourceCorrection vertices permutation data.val fixed orbit=
      if Source (PermutationOrbitRelation (BlockCross cross.val.val (Quotient.mk partition.val))
          (equivariantPartitionBlockPermutation partition)) orbit then
        (if strongAtomAllRootsValid (graphs orbit).val then (1 : Int) else 0) -
          (returnFixedValidHeaderNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
            (strongSetOrbitReturn vertices partition orbit) (graphs orbit).val.val : Int)
      else 0 := by
  let data := fixedElectionAssemblyFromIndependentReturns vertices partition graphs cross
  let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
  by_cases source : Source (PermutationOrbitRelation (BlockCross cross.val.val (Quotient.mk partition.val))
      (equivariantPartitionBlockPermutation partition)) orbit
  · rw [ite_eq_left source]
    refine (fixed_election_SCC_source_ENTIRE_marked_actual_return_graph_weight vertices permutation data.val fixed orbit source).trans ?_
    exact congrArg (fun atom : StrongSetInvariantAtom (strongSetOrbitReturn vertices partition orbit) false =>
      (if strongAtomAllRootsValid atom.val then (1 : Int) else 0) -
        (returnFixedValidHeaderNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
          (strongSetOrbitReturn vertices partition orbit) atom.val.val : Int))
      (fixed_election_independent_returns_ENTIRE_actual_orbit_coordinate vertices partition graphs cross orbit)
  · rw [ite_eq_right source]
    exact ite_eq_right source

/-- ENTIRE original fixed every-election count as the signed physical
header-family sum on INDEPENDENT partition, actual return graphs and
physical cross edges. The counted population is derived by both inverse
maps from original graphs, not supplied as a grammar hypothesis. -/
theorem actual_fixed_election_ENTIRE_original_graph_independent_returns_colored_physical_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((fixedElectionPartitionReturnGraphListing vertices partition).elements.map (fun graphs =>
          ((fixedElectionPartitionCrossGraphListing vertices partition).elements.map (fun cross =>
            let data := fixedElectionAssemblyFromIndependentReturns vertices partition graphs cross
            let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
            ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices partition).elements).map
              (fun marked : StrongSetBlockOrbit partition → Prop =>
                fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked)).sum)).sum)).sum)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_colored_physical_header_sum vertices permutation).trans ?_
  exact fixed_election_assembly_ENTIRE_independent_actual_return_cross_sum vertices permutation
    (fun data =>
      let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
      ((predicateCandidates (fixedElectionSCCOrbitListing vertices permutation data.val fixed).elements).map
        (fun marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data.val fixed) → Prop =>
          fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked)).sum)

end ReducibleFlow.Formal
/-! FR721: BOTH original equivariant header-cross exchange maps and ENTIRE physical marked-cross/covariant-header count factorization. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

def electionUnmarkedHeadersCovariant {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : ElectionPartitionRegions partition.val)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (headers : ElectionUnmarkedHeaderSystem partition.val regions marked.val) : Prop :=
  ∀ C,(headers ((invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) marked)).forward C)).val.val=
      permutation.forward (headers C).val.val

abbrev FixedElectionUnmarkedHeaderSystem {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :=
  {headers : ElectionUnmarkedHeaderSystem partition.val regions.val marked.val //
    electionUnmarkedHeadersCovariant partition regions.val marked headers}

noncomputable def fixedElectionUnmarkedHeaderSystemListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    FiniteListing (FixedElectionUnmarkedHeaderSystem partition regions marked) :=
  subtypeListing (electionUnmarkedHeaderSystemListing vertices partition.val regions.val marked.val) _

abbrev FixedElectionHeaderCrossGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (headers : FixedElectionUnmarkedHeaderSystem partition regions marked) :=
  {cross : ElectionHeaderCrossGraph partition.val regions.val marked.val headers.val //
    electionRelationFixed permutation cross.val}

noncomputable def fixedElectionHeaderCrossGraphListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (headers : FixedElectionUnmarkedHeaderSystem partition regions marked) :
    FiniteListing (FixedElectionHeaderCrossGraph partition regions marked headers) :=
  subtypeListing (electionHeaderCrossGraphListing vertices partition.val regions.val marked.val headers.val) _

/-- Encoding physical cross arcs commutes with the ORIGINAL vertex and
component actions. No pointwise-fixed-component premise is used. -/
theorem election_header_cross_ENTIRE_fixed_encoding {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) {cross : V → V → Prop}
    (fixed : electionRelationFixed permutation cross) :
    ∀ a C,encodedElectionHeaderCross partition.val cross a C ↔
      encodedElectionHeaderCross partition.val cross (permutation.forward a)
        ((equivariantPartitionBlockPermutation partition).forward C) := by
  intro a C
  constructor
  · rintro ⟨b,owner,edge⟩
    exact ⟨permutation.forward b,congrArg (equivariantPartitionBlockPermutation partition).forward owner,
      (fixed a b).mp edge⟩
  · rintro ⟨b,owner,edge⟩
    refine ⟨permutation.backward b,?_,(fixed a (permutation.backward b)).mpr ?_⟩
    · apply label_iso_injective (equivariantPartitionBlockPermutation partition)
      exact (congrArg (Quotient.mk partition.val) (permutation.right_inverse b)).trans owner
    · rw [permutation.right_inverse]
      exact edge

/-- Decoding uses the ACTUAL covariant header choices; it preserves and
reflects every physical cross edge under the original permutation. -/
theorem election_header_cross_ENTIRE_fixed_decoding {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (headers : FixedElectionUnmarkedHeaderSystem partition regions marked)
    (graph : EquivariantMarkedSourceHeaderGraph (Quotient.mk partition.val) marked.val permutation
      (equivariantPartitionBlockPermutation partition)) :
    electionRelationFixed permutation
      (decodedElectionHeaderCross partition.val regions.val marked.val headers.val graph.val.val.val) := by
  intro a b
  constructor
  · rintro ⟨absent,target,edge⟩
    have nextAbsent : ¬ marked.val (Quotient.mk partition.val (permutation.forward b)) :=
      fun selected => absent ((marked.property (Quotient.mk partition.val b)).mpr selected)
    exact ⟨nextAbsent,(congrArg permutation.forward target).trans
      (headers.property ⟨Quotient.mk partition.val b,absent⟩).symm,(graph.property a _).mp edge⟩
  · rintro ⟨nextAbsent,target,edge⟩
    have absent : ¬ marked.val (Quotient.mk partition.val b) :=
      fun selected => nextAbsent ((marked.property (Quotient.mk partition.val b)).mp selected)
    refine ⟨absent,label_iso_injective permutation ?_,(graph.property a _).mpr edge⟩
    exact target.trans (headers.property ⟨Quotient.mk partition.val b,absent⟩)

def fixedElectionHeaderCrossLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (headers : FixedElectionUnmarkedHeaderSystem partition regions marked) :
    LabelIso (FixedElectionHeaderCrossGraph partition regions marked headers)
      (EquivariantMarkedSourceHeaderGraph (Quotient.mk partition.val) marked.val permutation
        (equivariantPartitionBlockPermutation partition)) where
  forward cross := ⟨electionHeaderCrossEncode partition.val regions.val marked.val headers.val cross.val,
    election_header_cross_ENTIRE_fixed_encoding partition cross.property⟩
  backward graph := ⟨electionHeaderCrossDecode partition.val regions.val marked.val headers.val graph.val,
    election_header_cross_ENTIRE_fixed_decoding partition regions marked headers graph⟩
  left_inverse cross := Subtype.ext (election_header_cross_decode_encode partition.val regions.val marked.val headers.val cross.val)
  right_inverse graph := Subtype.ext (election_header_cross_encode_decode partition.val regions.val marked.val headers.val graph.val)

theorem fixed_election_header_cross_ENTIRE_original_physical_count (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (headers : FixedElectionUnmarkedHeaderSystem partition regions marked) :
    finiteCardinality ⟨fixedElectionHeaderCrossGraphListing vertices partition regions marked headers⟩=
      finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
        (Quotient.mk partition.val) marked.val permutation (equivariantPartitionBlockPermutation partition)⟩ :=
  cardinality_bijection _ _ (fixedElectionHeaderCrossLabels partition regions marked headers).forward
    (fixedElectionHeaderCrossLabels partition regions marked headers).backward
    (fixedElectionHeaderCrossLabels partition regions marked headers).left_inverse
    (fixedElectionHeaderCrossLabels partition regions marked headers).right_inverse

abbrev FixedElectionMarkedCrossGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :=
  {cross : ElectionMarkedCrossGraph partition.val marked.val // electionRelationFixed permutation cross.val.val}

noncomputable def fixedElectionMarkedCrossGraphListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    FiniteListing (FixedElectionMarkedCrossGraph partition marked) :=
  subtypeListing (electionMarkedCrossGraphListing vertices partition.val marked.val) _

abbrev FixedElectionUnmarkedAcceptedSystem {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (cross : FixedElectionMarkedCrossGraph partition marked) :=
  {headers : ElectionUnmarkedAcceptedSystem partition.val regions.val marked.val cross.val //
    electionUnmarkedHeadersCovariant partition regions.val marked (fun C => (headers C).val)}

noncomputable def fixedElectionUnmarkedAcceptedSystemListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (cross : FixedElectionMarkedCrossGraph partition marked) :
    FiniteListing (FixedElectionUnmarkedAcceptedSystem partition regions marked cross) :=
  subtypeListing (electionUnmarkedAcceptedSystemListing vertices partition.val regions.val marked.val cross.val) _

abbrev FixedElectionMarkedAcceptedRows {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :=
  Sigma (fun cross : FixedElectionMarkedCrossGraph partition marked => FixedElectionUnmarkedAcceptedSystem partition regions marked cross)

abbrev FixedElectionSelectedHeaderRows {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :=
  Sigma (fun headers : FixedElectionUnmarkedHeaderSystem partition regions marked =>
    FixedElectionHeaderCrossGraph partition regions marked headers)

/-- Both ORIGINAL header/cross exchange maps restrict to the literal
equivariant populations, preserving the same physical headers and arcs. -/
def fixedElectionHeaderChoiceReindexingLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    LabelIso (FixedElectionMarkedAcceptedRows partition regions marked) (FixedElectionSelectedHeaderRows partition regions marked) where
  forward data :=
    let rows := electionMarkedAcceptedToHeaders partition.val regions.val marked.val ⟨data.fst.val,data.snd.val⟩
    ⟨⟨rows.fst,data.snd.property⟩,⟨rows.snd,data.fst.property⟩⟩
  backward data :=
    let rows := electionSelectedHeadersToAccepted partition.val regions.val marked.val ⟨data.fst.val,data.snd.val⟩
    ⟨⟨rows.fst,data.snd.property⟩,⟨rows.snd,data.fst.property⟩⟩
  left_inverse := by
    rintro ⟨⟨⟨⟨cross,outside,acyclic⟩,sources⟩,fixed⟩,⟨headers,covariant⟩⟩
    rfl
  right_inverse := by
    rintro ⟨⟨headers,covariant⟩,⟨⟨cross,outside,acyclic,targets⟩,fixed⟩⟩
    rfl

noncomputable def fixedElectionMarkedAcceptedRowsListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    FiniteListing (FixedElectionMarkedAcceptedRows partition regions marked) :=
  sigmaListing (fixedElectionMarkedCrossGraphListing vertices partition marked)
    (fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked)

noncomputable def fixedElectionSelectedHeaderRowsListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    FiniteListing (FixedElectionSelectedHeaderRows partition regions marked) :=
  sigmaListing (fixedElectionUnmarkedHeaderSystemListing vertices partition regions marked)
    (fixedElectionHeaderCrossGraphListing vertices partition regions marked)

/-- Exact full physical cross/header count factorization. Every marked
component is a source; the independent ordinary headers are genuinely
covariant original valid headers, not assumed loop/grammar decorations. -/
theorem fixed_election_marked_cross_ENTIRE_actual_covariant_header_total (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    ((fixedElectionMarkedCrossGraphListing vertices partition marked).elements.map (fun cross =>
      finiteCardinality ⟨fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked cross⟩)).sum=
      finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions marked⟩ *
        finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
          (Quotient.mk partition.val) marked.val permutation (equivariantPartitionBlockPermutation partition)⟩ := by
  have first := cardinality_sigma (fixedElectionMarkedCrossGraphListing vertices partition marked)
    (fun cross => ⟨fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked cross⟩)
    ⟨fixedElectionMarkedAcceptedRowsListing vertices partition regions marked⟩
  have exchange := cardinality_bijection ⟨fixedElectionMarkedAcceptedRowsListing vertices partition regions marked⟩
    ⟨fixedElectionSelectedHeaderRowsListing vertices partition regions marked⟩
    (fixedElectionHeaderChoiceReindexingLabels partition regions marked).forward
    (fixedElectionHeaderChoiceReindexingLabels partition regions marked).backward
    (fixedElectionHeaderChoiceReindexingLabels partition regions marked).left_inverse
    (fixedElectionHeaderChoiceReindexingLabels partition regions marked).right_inverse
  have second := cardinality_sigma (fixedElectionUnmarkedHeaderSystemListing vertices partition regions marked)
    (fun headers => ⟨fixedElectionHeaderCrossGraphListing vertices partition regions marked headers⟩)
    ⟨fixedElectionSelectedHeaderRowsListing vertices partition regions marked⟩
  have rows := congrArg List.sum (List.map_congr_left
    (l:=(fixedElectionUnmarkedHeaderSystemListing vertices partition regions marked).elements)
    (fun headers _ => fixed_election_header_cross_ENTIRE_original_physical_count vertices partition regions marked headers))
  have grouped := second.trans (rows.trans (sum_map_constant _ _))
  have size := (cardinality_from_listing ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions marked⟩
    (fixedElectionUnmarkedHeaderSystemListing vertices partition regions marked)).symm
  exact first.symm.trans (exchange.trans (grouped.trans (congrArg (· * _) size)))

/-- The source requirement in the physical cross/header factorization
is EXACTLY selection of whole ACTUAL source SCC orbits. Marking creates
no new no-incoming premise and discards no original physical edge. -/
theorem fixed_election_marked_cross_ENTIRE_actual_source_orbits_iff
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false) (cross : FixedElectionPartitionCrossGraph partition)
    (marked : StrongSetBlockOrbit partition → Prop) :
    ElectionMarkedCrossSources partition.val
        (fun C => marked (permutationOrbitOf (equivariantPartitionBlockPermutation partition) C)) cross.val ↔
      ∀ orbit,marked orbit →
        Source (PermutationOrbitRelation (BlockCross cross.val.val (Quotient.mk partition.val))
          (equivariantPartitionBlockPermutation partition)) orbit := by
  let data := fixedElectionAssemblyFromIndependent partition regions cross
  let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
  have sourceIff C := fixed_election_SCC_ENTIRE_source_component_orbit_iff permutation data.val fixed C
  constructor
  · intro sources orbit selected
    let C := strongSetOrbitBase partition orbit
    have member : permutationOrbitOf (equivariantPartitionBlockPermutation partition) C=orbit :=
      permutation_orbit_representative_member (equivariantPartitionBlockPermutation partition) orbit
    have physicalSource := sources C (Eq.mpr (congrArg marked member) selected)
    have orbitSource := (sourceIff C).mpr physicalSource
    exact Eq.mp (congrArg (fun O => Source (PermutationOrbitRelation
      (BlockCross cross.val.val (Quotient.mk partition.val)) (equivariantPartitionBlockPermutation partition)) O) member) orbitSource
  · intro sources C selected
    exact (sourceIff C).mp (sources (permutationOrbitOf (equivariantPartitionBlockPermutation partition) C) selected)

theorem fixed_election_header_choice_ENTIRE_original_physical_coordinates {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (data : FixedElectionMarkedAcceptedRows partition regions marked) :
    ((fixedElectionHeaderChoiceReindexingLabels partition regions marked).forward data).snd.val.val=data.fst.val.val.val ∧
      ∀ C,(((fixedElectionHeaderChoiceReindexingLabels partition regions marked).forward data).fst.val C).val.val=
        (data.snd.val C).val.val.val := ⟨rfl,fun _ => rfl⟩

end ReducibleFlow.Formal
/-! FR722: BOTH unmarked orbit-header/covariant-system maps and ENTIRE original fixed-graph colored sum with physical cross edges factored. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

def electionWholeOrbitBlockMarks {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : StrongSetBlockOrbit partition → Prop) : InvariantPredicate (equivariantPartitionBlockPermutation partition) :=
  (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).backward marked

/-- Restrict the complete physical component-cycle atlas to whole
unmarked orbits. BOTH index maps retain every original unmarked SCC. -/
noncomputable def electionUnmarkedComponentCycleLabels (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (marked : StrongSetBlockOrbit partition → Prop) :
    LabelIso {point : CyclicAtlasVertex (StrongSetBlockCyclePeriod vertices partition) // ¬ marked point.fst}
      {C : Quotient partition.val // ¬ (electionWholeOrbitBlockMarks partition marked).val C} :=
  restrictedLabelIso (strongSetBlockCycleLabels vertices partition)
    (fun point => ¬ marked point.fst) (fun C => ¬ (electionWholeOrbitBlockMarks partition marked).val C)
    (fun point => Iff.of_eq (congrArg (fun orbit => ¬ marked orbit)
      (finite_orbit_position_member (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition) point.fst point.snd).symm))

abbrev FixedElectionUnmarkedOrbitHeaderFamilies (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : StrongSetBlockOrbit partition → Prop)
    (cross : FixedElectionMarkedCrossGraph partition (electionWholeOrbitBlockMarks partition marked)) :=
  let data := fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩
  let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
  (orbit : {orbit : StrongSetBlockOrbit partition // ¬ marked orbit}) →
    FixedElectionSCCWholeOrbitHeaders vertices permutation data.val fixed orbit.val

noncomputable def fixedElectionUnmarkedAcceptedToOrbitFamilies (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : StrongSetBlockOrbit partition → Prop)
    (cross : FixedElectionMarkedCrossGraph partition (electionWholeOrbitBlockMarks partition marked))
    (headers : FixedElectionUnmarkedAcceptedSystem partition regions (electionWholeOrbitBlockMarks partition marked) cross) :
    FixedElectionUnmarkedOrbitHeaderFamilies vertices partition regions marked cross := by
  let labels := electionUnmarkedComponentCycleLabels vertices partition marked
  let action := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) (electionWholeOrbitBlockMarks partition marked))
  intro orbit
  refine ⟨fun k => headers.val (labels.forward ⟨⟨orbit.val,k⟩,orbit.property⟩),?_⟩
  intro k
  let next := (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit.val)
    (finite_orbit_period_positive (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition) orbit.val)).forward k
  have commutes : labels.forward ⟨⟨orbit.val,next⟩,orbit.property⟩=
      action.forward (labels.forward ⟨⟨orbit.val,k⟩,orbit.property⟩) :=
    Subtype.ext (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition) ⟨orbit.val,k⟩)
  exact (congrArg (fun C => (headers.val C).val.val.val) commutes).trans
    (headers.property (labels.forward ⟨⟨orbit.val,k⟩,orbit.property⟩))

noncomputable def fixedElectionUnmarkedOrbitFamiliesToAccepted (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : StrongSetBlockOrbit partition → Prop)
    (cross : FixedElectionMarkedCrossGraph partition (electionWholeOrbitBlockMarks partition marked))
    (headers : FixedElectionUnmarkedOrbitHeaderFamilies vertices partition regions marked cross) :
    FixedElectionUnmarkedAcceptedSystem partition regions (electionWholeOrbitBlockMarks partition marked) cross := by
  let data := fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩
  let labels := electionUnmarkedComponentCycleLabels vertices partition marked
  let fiber := fun C : {C : Quotient partition.val // ¬ (electionWholeOrbitBlockMarks partition marked).val C} =>
    ElectionAcceptedHeader data.val C.val
  let raw := fun point : {point : CyclicAtlasVertex (StrongSetBlockCyclePeriod vertices partition) // ¬ marked point.fst} =>
    (headers ⟨point.val.fst,point.property⟩).val point.val.snd
  let assembled := dependentPiPushforward labels fiber raw
  have atForward point : assembled (labels.forward point)=raw point := dependent_pi_pushforward_at_forward labels fiber raw point
  refine ⟨assembled,?_⟩
  intro C
  obtain ⟨point,rfl⟩ : ∃ point,labels.forward point=C := ⟨labels.backward C,labels.right_inverse C⟩
  let next := (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition point.val.fst)
    (finite_orbit_period_positive (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition) point.val.fst)).forward point.val.snd
  let nextPoint : {point : CyclicAtlasVertex (StrongSetBlockCyclePeriod vertices partition) // ¬ marked point.fst} :=
    ⟨⟨point.val.fst,next⟩,point.property⟩
  let action := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) (electionWholeOrbitBlockMarks partition marked))
  have commutes : labels.forward nextPoint=action.forward (labels.forward point) :=
    Subtype.ext (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition) point.val)
  exact (congrArg (fun D => (assembled D).val.val.val) commutes).symm.trans
    ((congrArg (fun h => h.val.val.val) (atForward nextPoint)).trans
      ((headers ⟨point.val.fst,point.property⟩).property point.val.snd |>.trans
        (congrArg (fun h => permutation.forward h.val.val.val) (atForward point)).symm))

/-- BOTH maps join the two independently defined full accepted-header
populations: actual unmarked SCC-orbit families and actual covariant
unmarked component systems. All original collapse/entry data survive. -/
noncomputable def fixedElectionUnmarkedOrbitAcceptedLabels (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : StrongSetBlockOrbit partition → Prop)
    (cross : FixedElectionMarkedCrossGraph partition (electionWholeOrbitBlockMarks partition marked)) :
    LabelIso (FixedElectionUnmarkedAcceptedSystem partition regions (electionWholeOrbitBlockMarks partition marked) cross)
      (FixedElectionUnmarkedOrbitHeaderFamilies vertices partition regions marked cross) where
  forward := fixedElectionUnmarkedAcceptedToOrbitFamilies vertices partition regions marked cross
  backward := fixedElectionUnmarkedOrbitFamiliesToAccepted vertices partition regions marked cross
  left_inverse headers := Subtype.ext (dependent_pi_push_pull (electionUnmarkedComponentCycleLabels vertices partition marked)
    (fun C => ElectionAcceptedHeader
      (fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩).val C.val) headers.val)
  right_inverse headers := by
    funext orbit
    apply Subtype.ext
    funext k
    exact dependent_pi_pushforward_at_forward (electionUnmarkedComponentCycleLabels vertices partition marked)
      (fun C => ElectionAcceptedHeader
        (fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩).val C.val)
      (fun point => (headers ⟨point.val.fst,point.property⟩).val point.val.snd) ⟨⟨orbit.val,k⟩,orbit.property⟩

theorem fixed_election_unmarked_orbit_families_ENTIRE_actual_covariant_system_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false) (marked : StrongSetBlockOrbit partition → Prop)
    (cross : FixedElectionMarkedCrossGraph partition (electionWholeOrbitBlockMarks partition marked)) :
    let data := fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩
    let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
    finiteCardinality ⟨fixedElectionSCCUnmarkedWholeHeaderListing vertices permutation data.val fixed marked⟩=
      finiteCardinality ⟨fixedElectionUnmarkedAcceptedSystemListing vertices partition regions
        (electionWholeOrbitBlockMarks partition marked) cross⟩ :=
  (cardinality_bijection _ _ (fixedElectionUnmarkedOrbitAcceptedLabels vertices partition regions marked cross).forward
    (fixedElectionUnmarkedOrbitAcceptedLabels vertices partition regions marked cross).backward
    (fixedElectionUnmarkedOrbitAcceptedLabels vertices partition regions marked cross).left_inverse
    (fixedElectionUnmarkedOrbitAcceptedLabels vertices partition regions marked cross).right_inverse).symm

noncomputable def electionIndependentMarkedReturnProduct (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : StrongSetBlockOrbit partition → Prop) : Int :=
  ((subtypeListing (equivariantPartitionBlockOrbitListing vertices partition) marked).elements.map (fun orbit =>
    (if StrongElectionModeValid .every (regions.val (strongSetOrbitBase partition orbit.val)).val then (1 : Int) else 0) -
      (returnFixedValidHeaderNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
        (strongSetOrbitReturn vertices partition orbit.val) (regions.val (strongSetOrbitBase partition orbit.val)).val : Int))).prod

/-- After source selection, the marked graph factor is independent of
cross edges. The unmarked factor is EXACTLY the counted original
covariant accepted-header population, via BOTH family/system maps. -/
theorem fixed_election_marked_source_cross_ENTIRE_independent_physical_weight (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false) (marked : StrongSetBlockOrbit partition → Prop)
    (cross : FixedElectionMarkedCrossGraph partition (electionWholeOrbitBlockMarks partition marked)) :
    let data := fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩
    let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
    fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked=
      electionIndependentMarkedReturnProduct vertices partition regions marked *
        (finiteCardinality ⟨fixedElectionUnmarkedAcceptedSystemListing vertices partition regions
          (electionWholeOrbitBlockMarks partition marked) cross⟩ : Int) := by
  let data := fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩
  let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
  have sources := (fixed_election_marked_cross_ENTIRE_actual_source_orbits_iff partition regions
    (⟨cross.val.val,cross.property⟩ : FixedElectionPartitionCrossGraph partition) marked).mp cross.val.property
  have rows := List.map_congr_left
    (l:=(subtypeListing (equivariantPartitionBlockOrbitListing vertices partition) marked).elements)
    (fun orbit _ => fixed_election_SCC_source_ENTIRE_marked_actual_return_graph_weight vertices permutation data.val fixed
      orbit.val (sources orbit.val orbit.property))
  have product := congrArg List.prod rows
  have headers := fixed_election_unmarked_orbit_families_ENTIRE_actual_covariant_system_count vertices partition regions marked cross
  exact (congrArg (fun n : Int => n *
    (finiteCardinality ⟨fixedElectionSCCUnmarkedWholeHeaderListing vertices permutation data.val fixed marked⟩ : Int)) product).trans
      (congrArg (fun n : Nat => electionIndependentMarkedReturnProduct vertices partition regions marked * (n : Int)) headers)

theorem fixed_election_marked_cross_failure_ENTIRE_physical_weight_zero (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false) (marked : StrongSetBlockOrbit partition → Prop)
    (cross : FixedElectionPartitionCrossGraph partition)
    (failure : ¬ ElectionMarkedCrossSources partition.val (electionWholeOrbitBlockMarks partition marked).val cross.val) :
    let data := fixedElectionAssemblyFromIndependent partition regions cross
    let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
    fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked=0 := by
  let data := fixedElectionAssemblyFromIndependent partition regions cross
  let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
  have failing : ∃ C,(electionWholeOrbitBlockMarks partition marked).val C ∧
      ¬ Source (BlockCross cross.val.val (Quotient.mk partition.val)) C :=
    Classical.byContradiction (fun absent => failure (fun C chosen =>
      Classical.byContradiction (fun nonSource => absent ⟨C,chosen,nonSource⟩)))
  obtain ⟨C,selected,nonSource⟩ := failing
  have noOrbitSource : ¬ fixedElectionSCCOrbitSource permutation data.val fixed
      (permutationOrbitOf (equivariantPartitionBlockPermutation partition) C) :=
    fun source => nonSource ((fixed_election_SCC_ENTIRE_source_component_orbit_iff permutation data.val fixed C).mp source)
  exact (fixed_election_SCC_ENTIRE_two_color_actual_physical_header_fibers vertices permutation data.val fixed marked).symm.trans
    (fixed_election_SCC_ENTIRE_non_source_marked_orbit_zero vertices permutation data.val fixed marked
      (permutationOrbitOf (equivariantPartitionBlockPermutation partition) C) selected noOrbitSource)

def fixedElectionMarkedCrossRestrictionLabels {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    LabelIso {cross : FixedElectionPartitionCrossGraph partition // ElectionMarkedCrossSources partition.val marked.val cross.val}
      (FixedElectionMarkedCrossGraph partition marked) where
  forward cross := ⟨⟨cross.val.val,cross.property⟩,cross.val.property⟩
  backward cross := ⟨⟨cross.val.val,cross.property⟩,cross.val.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- ENTIRE original physical cross-edge sum is factored only AFTER all
non-source markings have been proved zero. Its surviving populations
are independent covariant valid headers and invariant acyclic header
graphs, with the literal original marked return correction. -/
theorem fixed_election_ENTIRE_original_cross_sum_independent_header_factorization (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false) (marked : StrongSetBlockOrbit partition → Prop) :
    ((fixedElectionPartitionCrossGraphListing vertices partition).elements.map (fun cross =>
      let data := fixedElectionAssemblyFromIndependent partition regions cross
      let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
      fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked)).sum=
      electionIndependentMarkedReturnProduct vertices partition regions marked *
        (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions (electionWholeOrbitBlockMarks partition marked)⟩ *
          finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
            (Quotient.mk partition.val) (electionWholeOrbitBlockMarks partition marked).val permutation
              (equivariantPartitionBlockPermutation partition)⟩ : Nat) := by
  let blockMarks := electionWholeOrbitBlockMarks partition marked
  let allowed := fun cross : FixedElectionPartitionCrossGraph partition => ElectionMarkedCrossSources partition.val blockMarks.val cross.val
  let weight := fun cross : FixedElectionPartitionCrossGraph partition =>
    let data := fixedElectionAssemblyFromIndependent partition regions cross
    let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
    fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked
  have restricted := weighted_subtype_sum_integer (fixedElectionPartitionCrossGraphListing vertices partition) allowed weight
  have zeros := congrArg List.sum (List.map_congr_left
    (l:=(fixedElectionPartitionCrossGraphListing vertices partition).elements)
    (fun cross _ => (show (if allowed cross then weight cross else 0)=weight cross from by
      by_cases sources : allowed cross
      · exact ite_eq_left sources
      · rw [ite_eq_right sources]
        exact (fixed_election_marked_cross_failure_ENTIRE_physical_weight_zero vertices partition regions marked cross sources).symm)))
  have transported := weighted_sum_relabel_integer
    (subtypeListing (fixedElectionPartitionCrossGraphListing vertices partition) allowed)
    (fixedElectionMarkedCrossGraphListing vertices partition blockMarks)
    (fixedElectionMarkedCrossRestrictionLabels partition blockMarks) (fun cross => weight cross.val)
    (fun cross => weight ⟨cross.val.val,cross.property⟩) (fun _ => rfl)
  have factors := congrArg List.sum (List.map_congr_left
    (l:=(fixedElectionMarkedCrossGraphListing vertices partition blockMarks).elements)
    (fun cross _ => fixed_election_marked_source_cross_ENTIRE_independent_physical_weight vertices partition regions marked cross))
  refine (restricted.trans zeros).symm.trans (transported.trans (factors.trans ?_))
  rw [sum_map_mul_left_integer,sum_map_nat_cast]
  exact congrArg (fun n : Nat => electionIndependentMarkedReturnProduct vertices partition regions marked * (n : Int))
    (fixed_election_marked_cross_ENTIRE_actual_covariant_header_total vertices partition regions blockMarks)

/-- ENTIRE original fixed every-election graph count, with the physical
cross-edge population eliminated by its proved source/header bijections.
The remaining factors are original marked return-graph corrections,
independent covariant valid headers and invariant acyclic source-header
graphs on the ORIGINAL independent SCC partition and strong regions. -/
theorem actual_fixed_election_ENTIRE_original_graph_cross_factored_colored_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((strongSetAtomSectionListing vertices partition false).elements.map (fun regions =>
          ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices partition).elements).map
            (fun marked : StrongSetBlockOrbit partition → Prop =>
              electionIndependentMarkedReturnProduct vertices partition regions marked *
                (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions
                  (electionWholeOrbitBlockMarks partition marked)⟩ *
                  finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
                    (Quotient.mk partition.val) (electionWholeOrbitBlockMarks partition marked).val permutation
                      (equivariantPartitionBlockPermutation partition)⟩ : Nat))).sum)).sum)).sum := by
  have grouped := (actual_fixed_election_ENTIRE_original_graph_colored_physical_header_sum vertices permutation).trans
    (fixed_election_assembly_ENTIRE_independent_partition_region_cross_sum vertices permutation
      (fun data : FixedElectionUnderlyingSCCAssembly permutation =>
        let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
        ((predicateCandidates (fixedElectionSCCOrbitListing vertices permutation data.val fixed).elements).map
          (fun marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data.val fixed) → Prop =>
            fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked)).sum))
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro regions _
  have exchanged := sum_map_exchange_integer (fixedElectionPartitionCrossGraphListing vertices partition).elements
    (predicateCandidates (equivariantPartitionBlockOrbitListing vertices partition).elements)
    (fun cross marked =>
      let data := fixedElectionAssemblyFromIndependent partition regions cross
      let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
      fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked)
  refine exchanged.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  exact fixed_election_ENTIRE_original_cross_sum_independent_header_factorization vertices partition regions marked

end ReducibleFlow.Formal
/-! FR723: ENTIRE original fixed every-election count with both physical cross and strong regions summed to genuine actual return-orbit contents. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

def emptyFixedElectionMarkedCrossGraph {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    FixedElectionMarkedCrossGraph partition marked := by
  refine ⟨⟨⟨fun _ _ => False,(fun _ _ edge => False.elim edge),?_⟩,?_⟩,fun _ _ => Iff.rfl⟩
  · intro C D edge
    rcases edge with ⟨_,a,b,_,_,bad⟩
    exact False.elim bad
  · intro C _ D edge
    rcases edge with ⟨_,a,b,_,_,bad⟩
    exact bad

/-- With ACTUAL empty cross edges every entry condition is vacuous.
BOTH maps identify original covariant valid headers and accepted headers,
preserving all strong graphs, physical vertices and selected orbits. -/
def fixedElectionEmptyCrossHeaderLabels {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    LabelIso (FixedElectionUnmarkedHeaderSystem partition regions marked)
      (FixedElectionUnmarkedAcceptedSystem partition regions marked (emptyFixedElectionMarkedCrossGraph partition marked)) where
  forward headers := ⟨fun C => ⟨headers.val C,fun _ _ edge _ => False.elim edge⟩,headers.property⟩
  backward headers := ⟨fun C => (headers.val C).val,headers.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

/-- Original covariant valid-header choices factor over ACTUAL return
permutations, with no fixed-header existence premise. Both whole-family
reconstruction maps are inherited from the proved original accepted
families through the genuine empty-cross specialization. -/
theorem fixed_election_covariant_valid_headers_ENTIRE_actual_return_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false) (marked : StrongSetBlockOrbit partition → Prop) :
    finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions (electionWholeOrbitBlockMarks partition marked)⟩=
      ((subtypeListing (equivariantPartitionBlockOrbitListing vertices partition) (fun orbit => ¬ marked orbit)).elements.map
        (fun orbit => returnFixedValidHeaderNumber
          (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
          (strongSetOrbitReturn vertices partition orbit.val) (regions.val (strongSetOrbitBase partition orbit.val)).val)).prod := by
  let marks := electionWholeOrbitBlockMarks partition marked
  let cross := emptyFixedElectionMarkedCrossGraph partition marks
  let data := fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩
  let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
  have free := cardinality_bijection ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions marks⟩
    ⟨fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marks cross⟩
    (fixedElectionEmptyCrossHeaderLabels partition regions marks).forward
    (fixedElectionEmptyCrossHeaderLabels partition regions marks).backward
    (fixedElectionEmptyCrossHeaderLabels partition regions marks).left_inverse
    (fixedElectionEmptyCrossHeaderLabels partition regions marks).right_inverse
  have families := (fixed_election_unmarked_orbit_families_ENTIRE_actual_covariant_system_count vertices partition regions marked cross).symm
  have product := fixed_election_SCC_unmarked_physical_headers_ENTIRE_actual_orbit_product vertices permutation data.val fixed marked
  refine free.trans (families.trans (product.trans ?_))
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  have baseSource : Source (BlockCross data.val.cross (Quotient.mk partition.val)) (strongSetOrbitBase partition orbit.val) := by
    intro D edge
    rcases edge with ⟨_,a,b,_,_,bad⟩
    exact bad
  exact fixed_election_SCC_source_ENTIRE_actual_ordinary_return_fiber_count vertices permutation data.val fixed orbit.val
    ((fixed_election_SCC_orbit_ENTIRE_base_source_iff permutation data.val fixed orbit.val).mp baseSource)

noncomputable def electionReturnGraphOrbitWeight (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (marked : StrongSetBlockOrbit partition → Prop)
    (orbit : StrongSetBlockOrbit partition) (atom : StrongSetInvariantAtom (strongSetOrbitReturn vertices partition orbit) false) : Int :=
  if marked orbit then
    (if strongAtomAllRootsValid atom.val then (1 : Int) else 0) -
      (returnFixedValidHeaderNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (strongSetOrbitReturn vertices partition orbit) atom.val.val : Int)
  else (returnFixedValidHeaderNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
    (strongSetOrbitReturn vertices partition orbit) atom.val.val : Int)

noncomputable def electionActualReturnOrbitContentProduct (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (marked : StrongSetBlockOrbit partition → Prop) : Int :=
  ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
    if marked orbit then
      (actualAllValidStrongFixedNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (strongSetOrbitReturn vertices partition orbit) : Int) -
        (finiteCardinality ⟨pointedEquivariantRegionListing
          (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
          (strongSetOrbitReturn vertices partition orbit)⟩ : Int)
    else (finiteCardinality ⟨pointedEquivariantRegionListing
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit)⟩ : Int))).prod

/-- Actual physical marked correction and covariant ordinary header
weights join into ONE product on the actual return-invariant graphs. -/
theorem fixed_election_partition_ENTIRE_physical_region_weight_return_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false) (marked : StrongSetBlockOrbit partition → Prop) :
    electionIndependentMarkedReturnProduct vertices partition regions marked *
        (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions (electionWholeOrbitBlockMarks partition marked)⟩ : Int)=
      ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
        electionReturnGraphOrbitWeight vertices partition marked orbit
          ((fixedElectionPartitionReturnGraphLabels vertices partition).forward regions orbit))).prod := by
  let ordinary := fun orbit : StrongSetBlockOrbit partition =>
    (returnFixedValidHeaderNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit) (regions.val (strongSetOrbitBase partition orbit)).val : Int)
  let correction := fun orbit : StrongSetBlockOrbit partition =>
    (if StrongElectionModeValid .every (regions.val (strongSetOrbitBase partition orbit)).val then (1 : Int) else 0) - ordinary orbit
  have counted := fixed_election_covariant_valid_headers_ENTIRE_actual_return_product vertices partition regions marked
  have cast := (congrArg (fun n : Nat => (n : Int)) counted).trans (product_map_nat_cast _ _).symm
  have split := @signed_marked_product_subtype_split (StrongSetBlockOrbit partition)
    (equivariantPartitionBlockOrbitListing vertices partition) ordinary correction marked (fun orbit => Classical.propDecidable (marked orbit))
  exact (congrArg (fun n : Int => electionIndependentMarkedReturnProduct vertices partition regions marked * n) cast).trans split.symm

/-- Summing the independent ORIGINAL strong-region population gives the
genuine ordinary/marked ACTUAL return-orbit contents: pointed mass, or
V_all minus pointed mass. No fixed point, anchor or grammar premise. -/
theorem fixed_election_partition_ENTIRE_original_strong_region_orbit_content (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : StrongSetBlockOrbit partition → Prop) :
    ((strongSetAtomSectionListing vertices partition false).elements.map (fun regions =>
      electionIndependentMarkedReturnProduct vertices partition regions marked *
        (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions (electionWholeOrbitBlockMarks partition marked)⟩ : Int))).sum=
      electionActualReturnOrbitContentProduct vertices partition marked := by
  let sourceWeight := fun regions : StrongSetAtomSection partition false =>
    electionIndependentMarkedReturnProduct vertices partition regions marked *
      (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions (electionWholeOrbitBlockMarks partition marked)⟩ : Int)
  let targetWeight := fun graphs : FixedElectionPartitionReturnGraphs vertices partition =>
    ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
      electionReturnGraphOrbitWeight vertices partition marked orbit (graphs orbit))).prod
  have transported := weighted_sum_relabel_integer (strongSetAtomSectionListing vertices partition false)
    (fixedElectionPartitionReturnGraphListing vertices partition) (fixedElectionPartitionReturnGraphLabels vertices partition)
    sourceWeight targetWeight (fun regions => fixed_election_partition_ENTIRE_physical_region_weight_return_product vertices partition regions marked)
  have counted := weighted_pi_sum_general_integer (equivariantPartitionBlockOrbitListing vertices partition)
    (fun orbit => strongSetInvariantAtomListing
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit) false)
    (electionReturnGraphOrbitWeight vertices partition marked)
  refine transported.trans (counted.trans ?_)
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  unfold electionReturnGraphOrbitWeight
  by_cases selected : marked orbit
  · simp only [ite_eq_left selected]
    exact equivariant_election_marked_return_ENTIRE_actual_Vall_minus_ordinary
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit)) (strongSetOrbitReturn vertices partition orbit)
  · simp only [ite_eq_right selected]
    exact (sum_map_nat_cast _ _).trans (congrArg (fun n : Nat => (n : Int))
      (invariant_strong_graph_ENTIRE_actual_fixed_valid_header_mass
        (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit)) (strongSetOrbitReturn vertices partition orbit)))

/-- ENTIRE original fixed every-election count with BOTH physical cross
and strong-region populations summed out. Every component orbit has its
genuine actual return content, and the remaining cross factor counts
literal invariant acyclic marked-source header graphs. -/
theorem actual_fixed_election_ENTIRE_original_graph_actual_return_content_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices partition).elements).map
          (fun marked : StrongSetBlockOrbit partition → Prop =>
            electionActualReturnOrbitContentProduct vertices partition marked *
              (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
                (Quotient.mk partition.val) (electionWholeOrbitBlockMarks partition marked).val permutation
                  (equivariantPartitionBlockPermutation partition)⟩ : Int))).sum)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_cross_factored_colored_sum vertices permutation).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have exchanged := sum_map_exchange_integer (strongSetAtomSectionListing vertices partition false).elements
    (predicateCandidates (equivariantPartitionBlockOrbitListing vertices partition).elements)
    (fun regions marked => electionIndependentMarkedReturnProduct vertices partition regions marked *
      (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions
        (electionWholeOrbitBlockMarks partition marked)⟩ *
        finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
          (Quotient.mk partition.val) (electionWholeOrbitBlockMarks partition marked).val permutation
            (equivariantPartitionBlockPermutation partition)⟩ : Nat))
  refine exchanged.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  simp only [Int.natCast_mul,←Int.mul_assoc]
  refine (sum_map_mul_right_integer (strongSetAtomSectionListing vertices partition false).elements _ _).trans ?_
  exact congrArg (fun n : Int => n *
    (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) (electionWholeOrbitBlockMarks partition marked).val permutation
        (equivariantPartitionBlockPermutation partition)⟩ : Int))
    (fixed_election_partition_ENTIRE_original_strong_region_orbit_content vertices partition marked)

end ReducibleFlow.Formal
/-! FR724: ENTIRE original fixed every-election return-content formula with actual remaining acyclic core*2^kappa and exact inventory exponent. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

/-- Actual original vertices lying in selected whole component orbits. -/
def electionSourceTailSelection {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : InvariantPredicate permutation :=
  ownerPullbackInvariantPredicate (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
    (fun _ => rfl) selected

/-- The manuscript's kappa(P,K): the sum of gcd(p,q) over ALL actual
selected SOURCE-VERTEX cycles and remaining unmarked HEADER cycles.
The periods and cycle populations come from original physical actions. -/
noncomputable def electionActualSourceCrossExponent (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : Nat :=
  let tailSelection := electionSourceTailSelection partition selected
  let selectedTails := subtypeListing vertices tailSelection.val
  let remainingHeads := subtypeListing (quotientListing vertices partition.val) (fun C => ¬ selected.val C)
  let selectedPermutation := invariantSubsetPermutation permutation tailSelection
  let remainingPermutation := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected)
  PermutationOrbitCrossKernel selectedTails remainingHeads selectedPermutation remainingPermutation

noncomputable def electionActualRemainingHeaderCoreCount (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : Nat :=
  let tailSelection := electionSourceTailSelection partition selected
  finiteCardinality ⟨equivariantAcyclicHeaderGraphListing
    (subtypeListing vertices (fun v => ¬ selected.val (Quotient.mk partition.val v)))
    (subtypeListing (quotientListing vertices partition.val) (fun C => ¬ selected.val C))
    (complementHeaderOwner (Quotient.mk partition.val) selected.val)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation tailSelection))
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected))⟩

/-- Literal remaining acyclic header core TIMES 2^kappa on actual source
vertices/unmarked headers. Source closure and free cross positions are
derived by the existing BOTH physical source-layer inverse maps. -/
theorem fixed_election_ENTIRE_actual_marked_source_header_gcd_factor (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) selected.val permutation (equivariantPartitionBlockPermutation partition)⟩=
      electionActualRemainingHeaderCoreCount vertices partition selected *
        2 ^ electionActualSourceCrossExponent vertices partition selected := by
  let tailSelection := electionSourceTailSelection partition selected
  let selectedTails := subtypeListing vertices tailSelection.val
  let remainingHeads := subtypeListing (quotientListing vertices partition.val) (fun C => ¬ selected.val C)
  let selectedPermutation := invariantSubsetPermutation permutation tailSelection
  let remainingPermutation := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected)
  have sources := equivariant_selected_source_factor_count vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl) selected
  have cross := finite_invariant_cross_edge_kernel selectedTails remainingHeads selectedPermutation remainingPermutation
  exact sources.trans (congrArg (fun n => electionActualRemainingHeaderCoreCount vertices partition selected * n) cross)

/-- Exact native-style cycle-inventory representation of the SAME actual
kappa. Bounds are proved physical population sizes and cover EVERY cycle,
not a finite-prefix control or an assumed inventory specification. -/
theorem fixed_election_ENTIRE_actual_source_kappa_inventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    let tailSelection := electionSourceTailSelection partition selected
    let selectedTails := subtypeListing vertices tailSelection.val
    let remainingHeads := subtypeListing (quotientListing vertices partition.val) (fun C => ¬ selected.val C)
    let selectedPermutation := invariantSubsetPermutation permutation tailSelection
    let remainingPermutation := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected)
    electionActualSourceCrossExponent vertices partition selected=
      OrbitInventoryEdgeKernel selectedTails.elements.length remainingHeads.elements.length
        (PermutationOrbitInventory selectedTails selectedPermutation) (PermutationOrbitInventory remainingHeads remainingPermutation) := by
  exact permutation_cross_kernel_inventory _ _ _ _ _ _
    (finite_permutation_orbit_length_bounded _ _) (finite_permutation_orbit_length_bounded _ _)

/-- ENTIRE original fixed every-election count with actual ordinary/marked
return-orbit contents and literal remaining acyclic core*2^kappa. All
original physical graph populations have been joined; no grammar,
fixed-point, fixed-component or free-cross premise remains. -/
theorem actual_fixed_election_ENTIRE_original_graph_return_content_source_gcd_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices partition).elements).map
          (fun marked : StrongSetBlockOrbit partition → Prop =>
            electionActualReturnOrbitContentProduct vertices partition marked *
              (electionActualRemainingHeaderCoreCount vertices partition (electionWholeOrbitBlockMarks partition marked) *
                2 ^ electionActualSourceCrossExponent vertices partition (electionWholeOrbitBlockMarks partition marked) : Nat))).sum)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_actual_return_content_formula vertices permutation).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  exact congrArg (fun n : Nat => electionActualReturnOrbitContentProduct vertices partition marked * (n : Int))
    (fixed_election_ENTIRE_actual_marked_source_header_gcd_factor vertices partition (electionWholeOrbitBlockMarks partition marked))

end ReducibleFlow.Formal
/-! FR725: BOTH original ordinary graph-header/W-region inverse maps, full B/D inventory joins, and actual original partition phase*f1*W content. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

abbrev FixedElectionOrdinaryRegionRows (_vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :=
  Sigma (fun regions : StrongSetAtomSection partition false =>
    FixedElectionUnmarkedHeaderSystem partition regions (electionWholeOrbitBlockMarks partition (fun _ => False)))

noncomputable def fixedElectionOrdinaryRegionRowsListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) : FiniteListing (FixedElectionOrdinaryRegionRows vertices partition) :=
  sigmaListing (strongSetAtomSectionListing vertices partition false) (fun regions =>
    fixedElectionUnmarkedHeaderSystemListing vertices partition regions (electionWholeOrbitBlockMarks partition (fun _ => False)))

/-- BOTH population maps join literal independent strong graphs and
covariant original valid headers to the existing ordinary W-region
families on EVERY original physical SCC. No rooted grammar is assumed. -/
noncomputable def fixedElectionOrdinaryPointedRegionLabels (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :
    LabelIso (FixedElectionOrdinaryRegionRows vertices partition) (EquivariantPartitionRegionFamily vertices partition) where
  forward data := by
    refine ⟨fun C => ⟨(data.snd.val ⟨C,fun bad => bad⟩).val,
      ⟨(data.fst.val C).val,(data.fst.val C).property.1,(data.fst.val C).property.2,
        (data.snd.val ⟨C,fun bad => bad⟩).property⟩⟩,?_⟩
    intro C
    apply pointed_region_ext
    · apply Subtype.ext
      exact (data.snd.property ⟨C,fun bad => bad⟩).symm
    · exact congrArg Subtype.val (data.fst.property C)
  backward family := by
    let regions : StrongSetAtomSection partition false :=
      ⟨fun C => ⟨(family.val C).snd.val,(family.val C).snd.property.1,(family.val C).snd.property.2.1⟩,by
        intro C
        apply Subtype.ext
        exact congrArg (fun region => region.snd.val) (family.property C)⟩
    refine ⟨regions,⟨fun C => ⟨(family.val C.val).fst,(family.val C.val).snd.property.2.2⟩,?_⟩⟩
    intro C
    exact (congrArg (fun region => region.fst.val) (family.property C.val)).symm
  left_inverse data := by
    rcases data with ⟨⟨regions,coherence⟩,⟨headers,covariant⟩⟩
    rfl
  right_inverse family := by
    apply Subtype.ext
    funext C
    exact pointed_region_ext rfl rfl

/-- ENTIRE original strong/header mass equals the existing ordinary
physical region count, including empty partitions and derangement
component actions. Both inverse maps, not only scalar factors, join it. -/
theorem fixed_election_ordinary_regions_ENTIRE_existing_partition_region_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    ((strongSetAtomSectionListing vertices partition false).elements.map (fun regions =>
      finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions
        (electionWholeOrbitBlockMarks partition (fun _ => False))⟩)).sum=
      EquivariantPartitionRegionNumber vertices partition := by
  have counted := cardinality_sigma (strongSetAtomSectionListing vertices partition false)
    (fun regions => ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions
      (electionWholeOrbitBlockMarks partition (fun _ => False))⟩)
    ⟨fixedElectionOrdinaryRegionRowsListing vertices partition⟩
  have joined := cardinality_bijection ⟨fixedElectionOrdinaryRegionRowsListing vertices partition⟩
    ⟨equivariantPartitionRegionFamilyListing vertices partition⟩
    (fixedElectionOrdinaryPointedRegionLabels vertices partition).forward
    (fixedElectionOrdinaryPointedRegionLabels vertices partition).backward
    (fixedElectionOrdinaryPointedRegionLabels vertices partition).left_inverse
    (fixedElectionOrdinaryPointedRegionLabels vertices partition).right_inverse
  exact counted.symm.trans joined

theorem fixed_election_ordinary_regions_ENTIRE_actual_return_content_existing_B (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    electionActualReturnOrbitContentProduct vertices partition (fun _ => False)=
      (EquivariantPartitionRegionNumber vertices partition : Int) := by
  have markedEmpty regions : electionIndependentMarkedReturnProduct vertices partition regions (fun _ => False)=1 := by
    let listing := subtypeListing (equivariantPartitionBlockOrbitListing vertices partition) (fun _ => False)
    have empty : listing.elements=[] := by
      cases same : listing.elements with
      | nil => rfl
      | cons orbit tail => exact False.elim orbit.property
    unfold electionIndependentMarkedReturnProduct
    change (listing.elements.map _).prod=1
    rw [empty]
    rfl
  have rows := congrArg List.sum (List.map_congr_left
    (l:=(strongSetAtomSectionListing vertices partition false).elements)
    (fun regions _ => congrArg (· *
      (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions
        (electionWholeOrbitBlockMarks partition (fun _ => False))⟩ : Int)) (markedEmpty regions)))
  have mass := fixed_election_partition_ENTIRE_original_strong_region_orbit_content vertices partition (fun _ => False)
  refine mass.symm.trans (rows.trans ?_)
  simp only [Int.one_mul]
  exact (sum_map_nat_cast _ _).trans (congrArg (fun n : Nat => (n : Int))
    (fixed_election_ordinary_regions_ENTIRE_existing_partition_region_count vertices partition))

/-- Complete original block-orbit inventories are retained when the
ordinary actual-return population is grouped into the existing B stock. -/
theorem fixed_election_ordinary_regions_ENTIRE_existing_B_inventory (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) :
    (EquivariantDecoratedInventoryNumber vertices permutation inventory : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition=inventory then
          electionActualReturnOrbitContentProduct vertices partition (fun _ => False) else 0)).sum := by
  refine (congrArg (fun n : Nat => (n : Int)) (equivariant_decorated_inventory_count_sum vertices permutation inventory)).trans ?_
  refine (nat_inventory_sum_int_cast _ _).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition=inventory
  · rw [ite_eq_left same,ite_eq_left same]
    exact (fixed_election_ordinary_regions_ENTIRE_actual_return_content_existing_B vertices partition).symm
  · rw [ite_eq_right same,ite_eq_right same]
    rfl

/-- The SAME original ordinary graph/header population, with actual
invariant acyclic cross edges, is exactly the existing complete D stock. -/
theorem fixed_election_ordinary_regions_ENTIRE_existing_D_inventory (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) :
    (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition=inventory then
          electionActualReturnOrbitContentProduct vertices partition (fun _ => False) *
            (EquivariantPartitionAcyclicCoreNumber vertices partition : Int) else 0)).sum := by
  refine (congrArg (fun n : Nat => (n : Int)) (equivariant_acyclic_inventory_count_sum vertices permutation inventory)).trans ?_
  refine (nat_inventory_sum_int_cast _ _).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition=inventory
  · rw [ite_eq_left same,ite_eq_left same,Int.natCast_mul]
    exact congrArg (fun n : Int => n * (EquivariantPartitionAcyclicCoreNumber vertices partition : Int))
      (fixed_election_ordinary_regions_ENTIRE_actual_return_content_existing_B vertices partition).symm
  · rw [ite_eq_right same,ite_eq_right same]
    rfl

theorem fixed_election_ordinary_regions_ENTIRE_actual_numeric_B_inventory {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (inventory : Nat → Nat) :
    (numericEquivariantBlockTable (actualPermutationNumericProfile vertices permutation) inventory : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition=inventory then
          electionActualReturnOrbitContentProduct vertices partition (fun _ => False) else 0)).sum :=
  (congrArg (fun n : Nat => (n : Int)) (numeric_equivariant_block_table_model vertices permutation
    (actualPermutationNumericProfile vertices permutation) rfl inventory)).symm.trans
      (fixed_election_ordinary_regions_ENTIRE_existing_B_inventory vertices permutation inventory)

theorem fixed_election_ordinary_regions_ENTIRE_actual_numeric_D_inventory {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (inventory : Nat → Nat) :
    (numericEquivariantAcyclicTable (actualPermutationNumericProfile vertices permutation) inventory : Int)=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition=inventory then
          electionActualReturnOrbitContentProduct vertices partition (fun _ => False) *
            (EquivariantPartitionAcyclicCoreNumber vertices partition : Int) else 0)).sum :=
  (congrArg (fun n : Nat => (n : Int)) (numeric_equivariant_acyclic_table_model vertices permutation
    (actualPermutationNumericProfile vertices permutation) rfl inventory)).symm.trans
      (fixed_election_ordinary_regions_ENTIRE_existing_D_inventory vertices permutation inventory)

/-- The ordinary content used in the ENTIRE original fixed-graph formula
has the manuscript's literal phase*f1*W value on the actual original
single-component-orbit partition population, not only on a separate
abstract allocation or a guessed phase grammar. -/
theorem fixed_election_ordinary_regions_ENTIRE_original_partition_phase_f1_W_content {slots : Nat}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) (h : ReturnCycleVertex sizes) (fixed : (returnCyclePermutation sizes).forward h=h) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      electionActualReturnOrbitContentProduct vertices partition.val (fun _ => False))).sum=
      ((length+1)^slots * (returnFixedCycleListing sizes).elements.length *
        numericFixedHeaderTable (actualPermutationNumericProfile
          (subtypeListing (returnCycleVertexListing sizes) (fun v => v≠h))
          (fixedRootComplementPermutation (returnCyclePermutation sizes) h fixed)) : Nat) := by
  have rows := congrArg List.sum (List.map_congr_left
    (l:=(exactSingleBlockOrbitListing vertices permutation length anchor).elements)
    (fun partition _ => fixed_election_ordinary_regions_ENTIRE_actual_return_content_existing_B vertices partition.val))
  have sum := exact_single_orbit_decorated_number_sum vertices permutation length anchor
  refine rows.trans ((sum_map_nat_cast _ _).trans ?_)
  exact congrArg (fun n : Nat => (n : Int)) (sum.symm.trans
    (equivariant_election_ordinary_orbit_ENTIRE_phase_fixed_point_W_content vertices permutation length sizes atlas anchor h fixed))

theorem fixed_election_ordinary_regions_ENTIRE_original_partition_derangement_content_zero {slots : Nat}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) (noFixed : ∀ h : ReturnCycleVertex sizes,(returnCyclePermutation sizes).forward h≠h) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      electionActualReturnOrbitContentProduct vertices partition.val (fun _ => False))).sum=0 := by
  have rows := congrArg List.sum (List.map_congr_left
    (l:=(exactSingleBlockOrbitListing vertices permutation length anchor).elements)
    (fun partition _ => fixed_election_ordinary_regions_ENTIRE_actual_return_content_existing_B vertices partition.val))
  have sum := exact_single_orbit_decorated_number_sum vertices permutation length anchor
  refine rows.trans ((sum_map_nat_cast _ _).trans ?_)
  exact congrArg (fun n : Nat => (n : Int)) (sum.symm.trans
    (equivariant_election_ordinary_orbit_ENTIRE_no_fixed_point_content_zero vertices permutation length sizes atlas anchor noFixed))

end ReducibleFlow.Formal
/-! FR726: BOTH unpointed all-valid physical partition/assignment maps and ENTIRE original marked phase*V_all-minus-ordinary content, including derangements. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w z
variable {V : Type u} {W : Type w}
open Classical

abbrev OrbitAssignedStrongFamily {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :=
  {atoms : (k : Fin (length+1)) → StrongSetAtom (OrbitAssignedRegion assignment k) false //
    ∀ k,strongSetTransportAtom (orbitAssignedStep assignment k) (atoms k)=atoms (k+1)}

noncomputable def relabelOrbitAssignedStrongFamily (labels : LabelIso V W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v,targetAssignment.val (labels.forward v)=sourceAssignment.val v)
    (family : OrbitAssignedStrongFamily sourceAssignment) : OrbitAssignedStrongFamily targetAssignment := by
  refine ⟨fun k => strongSetTransportAtom (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k)
    (family.val k),?_⟩
  intro k
  rw [strong_set_transport_comp,orbit_assignment_fiber_step_commutes labels commutes,
    ←strong_set_transport_comp,family.property k]

noncomputable def orbitAssignedStrongFamilyRelabelLabels (labels : LabelIso V W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v,targetAssignment.val (labels.forward v)=sourceAssignment.val v) :
    LabelIso (OrbitAssignedStrongFamily sourceAssignment) (OrbitAssignedStrongFamily targetAssignment) where
  forward := relabelOrbitAssignedStrongFamily labels commutes sourceAssignment targetAssignment positions
  backward := relabelOrbitAssignedStrongFamily labels.symm (conjugate_backward_commutes labels first second commutes)
    targetAssignment sourceAssignment (fun w => (positions (labels.backward w)).symm.trans
      (congrArg targetAssignment.val (labels.right_inverse w)))
  left_inverse family := Subtype.ext (funext (fun k => strong_set_transport_roundtrip
    (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k) (family.val k)))
  right_inverse family := Subtype.ext (funext (fun k => strong_set_transport_roundtrip
    (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k).symm (family.val k)))

theorem strong_atom_reindex_steps_ENTIRE_physical_transport {I : Type u} {J : Type w}
    (indices : LabelIso I J) (first : LabelIso I I) (second : LabelIso J J)
    (commutes : ∀ i,indices.forward (first.forward i)=second.forward (indices.forward i))
    (source : I → Type z) (destination : J → Type z)
    (sourceStep : ∀ i,LabelIso (source i) (source (first.forward i)))
    (destinationStep : ∀ j,LabelIso (destination j) (destination (second.forward j)))
    (labels : ∀ i,LabelIso (source i) (destination (indices.forward i)))
    (naturality : ∀ i,((labels i).trans (destinationStep (indices.forward i))).trans
      (fiberEqualityLabels destination (commutes i).symm)=(sourceStep i).trans (labels (first.forward i)))
    (i : I) (atom : StrongSetAtom (source i) false) :
    reindexedSectionStep indices first second commutes (fun j => StrongSetAtom (destination j) false)
      (fun j => strongSetTransportAtom (destinationStep j)) i (strongSetTransportAtom (labels i) atom)=
      strongSetTransportAtom (labels (first.forward i)) (strongSetTransportAtom (sourceStep i) atom) := by
  change (commutes i).symm ▸ strongSetTransportAtom (destinationStep (indices.forward i))
    (strongSetTransportAtom (labels i) atom)=_
  rw [←strong_set_transport_fiber_equality destination (commutes i).symm,
    strong_set_transport_comp,strong_set_transport_comp]
  change strongSetTransportAtom (((labels i).trans (destinationStep (indices.forward i))).trans
    (fiberEqualityLabels destination (commutes i).symm)) atom=_
  rw [naturality,←strong_set_transport_comp]

noncomputable def singleOrbitPartitionStrongFamilyLabels {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    LabelIso (StrongSetAtomSection (singleOrbitEquivariantPartition partition) false)
      (OrbitAssignedStrongFamily (singleOrbitPartitionAssignment partition)) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition))
    (fun C => StrongSetAtom (PartitionBlock partition.val C) false)
    (fun C => StrongSetAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition)
      ((singleOrbitBlockPositionLabels partition).forward C)) false)
    (strongSetAtomStep (singleOrbitEquivariantPartition partition) false)
    (reindexedSectionStep (singleOrbitBlockPositionLabels partition) _ _ (single_orbit_block_positions_commute partition)
      (fun k => StrongSetAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition) k) false)
      (fun k => strongSetTransportAtom (orbitAssignedStep (singleOrbitPartitionAssignment partition) k)))
    (fun C => strongSetAtomTransportLabels (singleOrbitBlockFiberLabels partition C) false)
    (strong_atom_reindex_steps_ENTIRE_physical_transport (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition) (PartitionBlock partition.val)
      (OrbitAssignedRegion (singleOrbitPartitionAssignment partition))
      (equivariantPartitionFiberStep (singleOrbitEquivariantPartition partition))
      (orbitAssignedStep (singleOrbitPartitionAssignment partition)) (singleOrbitBlockFiberLabels partition)
      (single_orbit_block_fiber_step_naturality partition))).trans
    (equivariantSectionReindexLabels (singleOrbitBlockPositionLabels partition) _ _ (single_orbit_block_positions_commute partition)
      (fun k => StrongSetAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition) k) false)
      (fun k => strongSetTransportAtom (orbitAssignedStep (singleOrbitPartitionAssignment partition) k))).symm

abbrev AllValidStrongSetAtomSection {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  {atomsData : StrongSetAtomSection partition false // ∀ C,strongAtomAllRootsValid (atomsData.val C)}

noncomputable def allValidStrongSetAtomSectionListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) : FiniteListing (AllValidStrongSetAtomSection partition) :=
  subtypeListing (strongSetAtomSectionListing vertices partition false) _

abbrev AllValidOrbitAssignedStrongFamily {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) :=
  {family : OrbitAssignedStrongFamily assignment // ∀ k,strongAtomAllRootsValid (family.val k)}

noncomputable def allValidOrbitAssignedStrongFamilyListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment permutation length anchor) :
    FiniteListing (AllValidOrbitAssignedStrongFamily assignment) :=
  subtypeListing (subtypeListing (generalPiListing (finListing (length+1))
    (fun k => strongSetAtomListing (orbitAssignedRegionListing vertices assignment k) false))
    (fun atoms => ∀ k,strongSetTransportAtom (orbitAssignedStep assignment k) (atoms k)=atoms (k+1))) _

theorem single_orbit_strong_family_ENTIRE_every_root_iff (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V} (partition : SingleOrbitPartition permutation length anchor)
    (atomsData : StrongSetAtomSection (singleOrbitEquivariantPartition partition) false) :
    (∀ C,strongAtomAllRootsValid (atomsData.val C)) ↔
      ∀ k,strongAtomAllRootsValid (((singleOrbitPartitionStrongFamilyLabels partition).forward atomsData).val k) := by
  let indices := singleOrbitBlockPositionLabels partition
  let assignment := singleOrbitPartitionAssignment partition
  let family := (singleOrbitPartitionStrongFamilyLabels partition).forward atomsData
  have atForward C : family.val (indices.forward C)=strongSetTransportAtom (singleOrbitBlockFiberLabels partition C) (atomsData.val C) :=
    dependent_pi_pushforward_at_forward indices (fun k => StrongSetAtom (OrbitAssignedRegion assignment k) false)
      (fun C => strongSetTransportAtom (singleOrbitBlockFiberLabels partition C) (atomsData.val C)) C
  have transfer C := strong_atom_all_roots_valid_ENTIRE_transport_iff (partitionBlockListing vertices partition.val C)
    (orbitAssignedRegionListing vertices assignment (indices.forward C)) (singleOrbitBlockFiberLabels partition C) (atomsData.val C)
  constructor
  · intro all k
    have valid := (transfer (indices.backward k)).mp (all (indices.backward k))
    rw [←atForward (indices.backward k),indices.right_inverse] at valid
    exact valid
  · intro all C
    have valid := all (indices.forward C)
    rw [atForward C] at valid
    exact (transfer C).mpr valid

noncomputable def singleOrbitPartitionAllValidStrongLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V} (partition : SingleOrbitPartition permutation length anchor) :
    LabelIso (AllValidStrongSetAtomSection (singleOrbitEquivariantPartition partition))
      (AllValidOrbitAssignedStrongFamily (singleOrbitPartitionAssignment partition)) :=
  restrictedLabelIso (singleOrbitPartitionStrongFamilyLabels partition) _ _
    (single_orbit_strong_family_ENTIRE_every_root_iff vertices partition)

theorem orbit_assigned_strong_relabel_ENTIRE_every_root_iff (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v,targetAssignment.val (labels.forward v)=sourceAssignment.val v)
    (family : OrbitAssignedStrongFamily sourceAssignment) :
    (∀ k,strongAtomAllRootsValid (family.val k)) ↔
      ∀ k,strongAtomAllRootsValid (((orbitAssignedStrongFamilyRelabelLabels labels commutes
        sourceAssignment targetAssignment positions).forward family).val k) := by
  constructor
  · intro all k
    exact (strong_atom_all_roots_valid_ENTIRE_transport_iff (orbitAssignedRegionListing source sourceAssignment k)
      (orbitAssignedRegionListing target targetAssignment k)
      (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k) (family.val k)).mp (all k)
  · intro all k
    exact (strong_atom_all_roots_valid_ENTIRE_transport_iff (orbitAssignedRegionListing source sourceAssignment k)
      (orbitAssignedRegionListing target targetAssignment k)
      (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k) (family.val k)).mpr (all k)

noncomputable def allValidOrbitAssignedStrongRelabelLabels (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v,targetAssignment.val (labels.forward v)=sourceAssignment.val v) :
    LabelIso (AllValidOrbitAssignedStrongFamily sourceAssignment) (AllValidOrbitAssignedStrongFamily targetAssignment) :=
  restrictedLabelIso (orbitAssignedStrongFamilyRelabelLabels labels commutes sourceAssignment targetAssignment positions) _ _
    (orbit_assigned_strong_relabel_ENTIRE_every_root_iff labels source target commutes sourceAssignment targetAssignment positions)

noncomputable def cycleAtlasAllValidStrongFamilyLabels {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (assignment : OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :
    LabelIso (AllValidOrbitAssignedStrongFamily assignment)
      (AllValidCyclicAssignedStrongFamily ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)) :=
  allValidOrbitAssignedStrongRelabelLabels atlas.labels vertices (orbitCycleVertexListing length sizes) atlas.commutes assignment
    ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)
    (fun v => congrArg assignment.val (atlas.labels.left_inverse v))

/-- EVERY root in EVERY original physical SCC is matched with the actual
canonical cyclic strong family. BOTH maps preserve all vertices/edges;
no fixed header or return fixed-point is chosen. -/
theorem original_single_orbit_all_valid_ENTIRE_canonical_return_fiber_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (partition : ExactSingleBlockOrbitPartition permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :
    finiteCardinality ⟨allValidStrongSetAtomSectionListing vertices partition.val⟩=
      actualAllValidStrongFixedNumber (returnCycleVertexListing sizes) (returnCyclePermutation sizes) := by
  let normalized := (exactSingleBlockOrbitLabels permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))).forward partition
  let assignment := singleOrbitPartitionAssignment normalized
  let canonical := (cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment
  let labels := (singleOrbitPartitionAllValidStrongLabels vertices normalized).trans
    (cycleAtlasAllValidStrongFamilyLabels vertices permutation length sizes atlas assignment)
  have counted := cardinality_bijection ⟨allValidStrongSetAtomSectionListing vertices partition.val⟩
    ⟨allValidCyclicAssignedStrongFamilyListing canonical⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans ((all_valid_cyclic_assigned_strong_ENTIRE_canonical_return_count canonical).trans
    (all_valid_strong_invariant_ENTIRE_original_graph_count (returnCycleVertexListing sizes) (returnCyclePermutation sizes)))

/-- Literal all-valid marked content on the ACTUAL original exact-period
partition population. Physical allocations supply the phase factor via
the existing independently proved partition normalization. -/
theorem original_single_orbit_all_valid_ENTIRE_physical_partition_phase_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) (anchor : V) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      finiteCardinality ⟨allValidStrongSetAtomSectionListing vertices partition.val⟩)).sum=
      (length+1)^slots * actualAllValidStrongFixedNumber (returnCycleVertexListing sizes) (returnCyclePermutation sizes) := by
  let canonicalAnchor := atlas.labels.backward (orbitCycleOrigin length sizes 0)
  have anchors := weighted_sum_relabel (exactSingleBlockOrbitListing vertices permutation length anchor)
    (exactSingleBlockOrbitListing vertices permutation length canonicalAnchor)
    (exactSingleBlockOrbitAnchorLabels permutation length anchor canonicalAnchor)
    (fun partition => finiteCardinality ⟨allValidStrongSetAtomSectionListing vertices partition.val⟩)
    (fun partition => finiteCardinality ⟨allValidStrongSetAtomSectionListing vertices partition.val⟩) (fun _ => rfl)
  have rows := congrArg List.sum (List.map_congr_left
    (l:=(exactSingleBlockOrbitListing vertices permutation length canonicalAnchor).elements)
    (fun partition _ => original_single_orbit_all_valid_ENTIRE_canonical_return_fiber_count vertices permutation length sizes atlas partition))
  have number := (cardinality_from_listing ⟨exactSingleBlockOrbitListing vertices permutation length canonicalAnchor⟩
    (exactSingleBlockOrbitListing vertices permutation length canonicalAnchor)).symm.trans
    (exact_single_block_orbit_partition_count vertices permutation length sizes atlas)
  exact anchors.trans (rows.trans ((sum_map_constant _ _).trans (congrArg (· * _) number)))

noncomputable def allValidStrongSetOrbitLabels (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :
    LabelIso (AllValidStrongSetAtomSection partition)
      ((orbit : StrongSetBlockOrbit partition) → AllValidStrongOrbitFamily vertices partition orbit) where
  forward atomsData orbit := ⟨(strongSetOrbitProductLabels vertices partition false).forward atomsData.val orbit,
    fun k => atomsData.property ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit,k⟩)⟩
  backward families := by
    let labels := strongSetBlockCycleLabels vertices partition
    let raw := fun orbit => (families orbit).val
    let atomsData := (strongSetOrbitProductLabels vertices partition false).backward raw
    refine ⟨atomsData,?_⟩
    intro C
    let point := labels.backward C
    have coordinates := congrArg (fun f => (f point.fst).val point.snd)
      ((strongSetOrbitProductLabels vertices partition false).right_inverse raw)
    have valid := (families point.fst).property point.snd
    have physical := Eq.mpr (congrArg (fun atom : StrongSetAtom (PartitionBlock partition.val (labels.forward point)) false =>
      strongAtomAllRootsValid atom) coordinates) valid
    exact Eq.mp (congrArg (fun D => strongAtomAllRootsValid (atomsData.val D)) (labels.right_inverse C)) physical
  left_inverse atomsData := Subtype.ext ((strongSetOrbitProductLabels vertices partition false).left_inverse atomsData.val)
  right_inverse families := by
    funext orbit
    apply Subtype.ext
    exact congrArg (fun f => f orbit) ((strongSetOrbitProductLabels vertices partition false).right_inverse
      (fun O => (families O).val))

theorem original_all_valid_strong_sections_ENTIRE_actual_return_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    finiteCardinality ⟨allValidStrongSetAtomSectionListing vertices partition⟩=
      ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
        actualAllValidStrongFixedNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
          (strongSetOrbitReturn vertices partition orbit))).prod := by
  let indices := equivariantPartitionBlockOrbitListing vertices partition
  let fibers := allValidStrongOrbitFamilyListing vertices partition
  let labels := allValidStrongSetOrbitLabels vertices partition
  have counted := (cardinality_bijection ⟨allValidStrongSetAtomSectionListing vertices partition⟩
    ⟨generalPiListing indices fibers⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cardinality_pi_general indices (fun orbit => ⟨fibers orbit⟩) ⟨generalPiListing indices fibers⟩)
  refine counted.trans (congrArg List.prod (List.map_congr_left (fun orbit _ => ?_)))
  exact (actual_all_valid_SCC_orbit_ENTIRE_return_graph_fiber_count vertices partition orbit).trans
    (all_valid_strong_invariant_ENTIRE_original_graph_count
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit)) (strongSetOrbitReturn vertices partition orbit))

/-- On an ORIGINAL single component-orbit partition, the signed marked
content is its entire all-valid physical graph fiber minus ordinary
content. The uniqueness of the component orbit is proved from original
transitivity, rather than inserted as a product grammar premise. -/
theorem original_single_component_orbit_ENTIRE_marked_all_valid_minus_ordinary (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (anchor : V)
    (single : PartitionSingleBlockOrbit partition anchor) :
    electionActualReturnOrbitContentProduct vertices partition (fun _ => True)=
      (finiteCardinality ⟨allValidStrongSetAtomSectionListing vertices partition⟩ : Int) -
        electionActualReturnOrbitContentProduct vertices partition (fun _ => False) := by
  let orbit := permutationOrbitOf (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor)
  have unique (O : StrongSetBlockOrbit partition) : O=orbit := by
    induction O using Quotient.inductionOn with
    | h C => exact (permutation_orbit_eq_iff.mpr (single C)).symm
  have one := finite_listing_unique (equivariantPartitionBlockOrbitListing vertices partition) orbit unique
  rw [original_all_valid_strong_sections_ENTIRE_actual_return_product vertices partition]
  unfold electionActualReturnOrbitContentProduct
  simp only [one,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,ite_true,ite_false,Int.mul_one,Nat.mul_one]

/-- Marked phase content over the ACTUAL ORIGINAL physical exact-period
partition population is phase*(ORIGINAL V_all - ordinary pointed mass),
including derangements, with BOTH all-valid population inverse maps. -/
theorem fixed_election_marked_regions_ENTIRE_original_partition_phase_Vall_minus_ordinary {slots : Nat}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) (anchor : V) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      electionActualReturnOrbitContentProduct vertices partition.val (fun _ => True))).sum=
      ((length+1)^slots : Nat) *
        ((actualAllValidStrongFixedNumber (returnCycleVertexListing sizes) (returnCyclePermutation sizes) : Int) -
          (finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ : Int)) := by
  let listing := exactSingleBlockOrbitListing vertices permutation length anchor
  have rows := congrArg List.sum (List.map_congr_left (l:=listing.elements)
    (fun partition _ => original_single_component_orbit_ENTIRE_marked_all_valid_minus_ordinary vertices partition.val anchor partition.property.1))
  have allValid := (sum_map_nat_cast listing.elements
    (fun partition => finiteCardinality ⟨allValidStrongSetAtomSectionListing vertices partition.val⟩)).trans
      (congrArg (fun n : Nat => (n : Int))
        (original_single_orbit_all_valid_ENTIRE_physical_partition_phase_count vertices permutation length sizes atlas anchor))
  have ordinary : (listing.elements.map (fun partition =>
      electionActualReturnOrbitContentProduct vertices partition.val (fun _ => False))).sum=
      ((length+1)^slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ : Nat) := by
    have terms := congrArg List.sum (List.map_congr_left (l:=listing.elements)
      (fun partition _ => fixed_election_ordinary_regions_ENTIRE_actual_return_content_existing_B vertices partition.val))
    exact terms.trans ((sum_map_nat_cast _ _).trans (congrArg (fun n : Nat => (n : Int))
      ((exact_single_orbit_decorated_number_sum vertices permutation length anchor).symm.trans
        (exact_single_orbit_number_normalized_formula vertices permutation length sizes atlas anchor))))
  refine rows.trans ?_
  simp only [Int.sub_eq_add_neg]
  rw [sum_map_add_integer,sum_map_neg_integer,allValid,ordinary,Int.natCast_mul,Int.natCast_mul,Int.mul_add,Int.mul_neg]

theorem fixed_election_marked_regions_ENTIRE_original_partition_phase_Vall_minus_f1_W {slots : Nat}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) (h : ReturnCycleVertex sizes) (fixed : (returnCyclePermutation sizes).forward h=h) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      electionActualReturnOrbitContentProduct vertices partition.val (fun _ => True))).sum=
      ((length+1)^slots * actualAllValidStrongFixedNumber (returnCycleVertexListing sizes) (returnCyclePermutation sizes) : Nat) -
        ((length+1)^slots * (returnFixedCycleListing sizes).elements.length *
          numericFixedHeaderTable (actualPermutationNumericProfile
            (subtypeListing (returnCycleVertexListing sizes) (fun v => v≠h))
            (fixedRootComplementPermutation (returnCyclePermutation sizes) h fixed)) : Nat) := by
  have root := (actual_strong_rooted_region_fixed_count (returnCycleVertexListing sizes) h (returnCyclePermutation sizes)).symm.trans
    (actual_strong_rooted_numeric_fixed_count (returnCycleVertexListing sizes) h (returnCyclePermutation sizes) fixed)
  have content := fixed_election_marked_regions_ENTIRE_original_partition_phase_Vall_minus_ordinary
    vertices permutation length sizes atlas anchor
  rw [pointed_equivariant_region_count _ _ fixed,return_cycle_fixed_point_count,root] at content
  simpa only [Int.natCast_mul,Int.mul_sub,Int.mul_assoc] using content

theorem fixed_election_marked_regions_ENTIRE_original_partition_derangement_phase_Vall {slots : Nat}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) (noFixed : ∀ h : ReturnCycleVertex sizes,(returnCyclePermutation sizes).forward h≠h) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      electionActualReturnOrbitContentProduct vertices partition.val (fun _ => True))).sum=
      ((length+1)^slots * actualAllValidStrongFixedNumber (returnCycleVertexListing sizes) (returnCyclePermutation sizes) : Nat) := by
  have content := fixed_election_marked_regions_ENTIRE_original_partition_phase_Vall_minus_ordinary
    vertices permutation length sizes atlas anchor
  rw [pointed_equivariant_region_no_fixed_points (returnCycleVertexListing sizes) (returnCyclePermutation sizes) noFixed,
    Int.natCast_zero,Int.sub_zero,←Int.natCast_mul] at content
  exact content

end ReducibleFlow.Formal
/-! FR727: ENTIRE original fixed-graph count on independent invariant-support partitions, actual remaining acyclic core and complete cross inventory kernel. Signed return content normalization remains open. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

/-- The signed return content retains the actual original partition and
its whole marked component orbits; the second factor counts actual
marked-source acyclic header graphs. -/
noncomputable def electionBlockMarkedPhysicalWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantBlockMarkedPartition permutation) : Int :=
  electionActualReturnOrbitContentProduct vertices data.fst
    ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation data.fst)).forward data.snd) *
      (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices data.fst.val)
        (Quotient.mk data.fst.val) data.snd.val permutation (equivariantPartitionBlockPermutation data.fst)⟩ : Int)

/-- Reindexing whole component-orbit marks as genuinely invariant
physical component predicates preserves the ENTIRE original graph sum. -/
theorem actual_fixed_election_ENTIRE_original_graph_block_marked_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map
        (electionBlockMarkedPhysicalWeight vertices permutation)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_actual_return_content_formula vertices permutation).trans ?_
  have sigmaSum := weighted_sigma_sum_integer (equivariantSetPartitionListing vertices permutation)
    (fun partition => invariantPredicateListing (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition)) (electionBlockMarkedPhysicalWeight vertices permutation)
  refine Eq.trans ?_ sigmaSum.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  let orbits := equivariantPartitionBlockOrbitListing vertices partition
  have listed : (predicateListing orbits.elements orbits.complete).elements = predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  rw [← listed]
  let weight := fun marked : StrongSetBlockOrbit partition → Prop =>
    electionActualReturnOrbitContentProduct vertices partition marked *
      (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
        (Quotient.mk partition.val) (electionWholeOrbitBlockMarks partition marked).val permutation
          (equivariantPartitionBlockPermutation partition)⟩ : Int)
  exact weighted_sum_relabel_integer (predicateListing orbits.elements orbits.complete)
    (invariantPredicateListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition))
    (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).symm
    weight (fun marked => electionBlockMarkedPhysicalWeight vertices permutation ⟨partition,marked⟩)
    (fun marked => by
      unfold weight electionBlockMarkedPhysicalWeight electionWholeOrbitBlockMarks
      change electionActualReturnOrbitContentProduct vertices partition marked * _ =
        electionActualReturnOrbitContentProduct vertices partition
          ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
            ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).backward marked)) * _
      rw [(invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).right_inverse]
      rfl)

/-- Both independent restricted partitions reconstruct the original
physical partition before its signed return content is evaluated.
Normalizing this content to separate restricted factors is still a
separate mathematical obligation. -/
noncomputable def electionSplitPhysicalReturnContent (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantMarkedPartitionSplit permutation) : Int :=
  let partition := joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd
  let saturated := joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd
  electionActualReturnOrbitContentProduct vertices partition
    ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
      (equivariantPartitionBlockSelection partition data.fst saturated))

/-- The complete marked-source physical header factor becomes the
actual remaining partition's acyclic core and independent allowed cross
positions. Both restrictions are recovered from the original join. -/
theorem fixed_election_split_ENTIRE_original_source_core_cross_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantMarkedPartitionSplit permutation) :
    let partition := joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd
    let saturated := joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) (equivariantPartitionBlockSelection partition data.fst saturated).val
        permutation (equivariantPartitionBlockPermutation partition)⟩ =
      EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd *
        EquivariantPartitionAllowedCrossNumber vertices permutation data.fst data.snd.snd := by
  let partition := joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd
  let saturated := joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd
  have sourceFactor := equivariant_selected_source_factor_count vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl)
      (equivariantPartitionBlockSelection partition data.fst saturated)
  refine sourceFactor.trans ?_
  have factors := equivariant_partition_source_factor_numbers vertices partition data.fst saturated
  have right := restrict_join_equivariant_partition_right permutation data.fst data.snd.fst data.snd.snd
  change equivariantPartitionRestriction partition (complementInvariantPredicate permutation data.fst) = data.snd.snd at right
  rw [right] at factors
  exact factors

/-- All source cross positions, on the independently supplied remaining
partition, have the exact complete physical inventory exponent. -/
noncomputable def electionSplitPhysicalCrossExponent (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (remaining : EquivariantSetPartition (invariantSubsetPermutation permutation
      (complementInvariantPredicate permutation selected))) : Nat :=
  OrbitInventoryEdgeKernel (subtypeListing vertices selected.val).elements.length
    (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
    (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) remaining)

noncomputable def electionSplitPhysicalWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantMarkedPartitionSplit permutation) : Int :=
  electionSplitPhysicalReturnContent vertices permutation data *
    (EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Int) *
      (2 ^ electionSplitPhysicalCrossExponent vertices permutation data.fst data.snd.snd : Nat)

/-- Exact full physical weight under BOTH original block-mark/support-
partition inverse maps. The core and cross factors depend only on the
actual independent remaining partition and selected vertex action. -/
theorem fixed_election_split_ENTIRE_original_colored_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantMarkedPartitionSplit permutation) :
    electionBlockMarkedPhysicalWeight vertices permutation
      ((equivariantBlockMarkedPartitionSplitLabels permutation).backward data) =
        electionSplitPhysicalWeight vertices permutation data := by
  change electionSplitPhysicalReturnContent vertices permutation data *
    (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices
      (quotientListing vertices (joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd).val)
      (Quotient.mk (joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd).val)
      (equivariantPartitionBlockSelection _ data.fst
        (joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd)).val permutation
      (equivariantPartitionBlockPermutation _)⟩ : Int) = _
  rw [fixed_election_split_ENTIRE_original_source_core_cross_factor vertices permutation data]
  rw [equivariant_partition_cross_inventory_kernel]
  simp only [electionSplitPhysicalWeight,electionSplitPhysicalCrossExponent,Int.natCast_mul,Int.mul_assoc]

/-- ENTIRE original fixed every-election graph count on an invariant
vertex support and TWO independently supplied physical partitions. All
physical cross populations have been eliminated into the actual
remaining acyclic core and the full inventory gcd kernel. -/
theorem actual_fixed_election_ENTIRE_original_graph_independent_partition_split_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((equivariantMarkedPartitionSplitListing vertices permutation).elements.map
        (electionSplitPhysicalWeight vertices permutation)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_block_marked_sum vertices permutation).trans
    ((equivariant_block_marked_split_integer_sum vertices permutation
      (electionBlockMarkedPhysicalWeight vertices permutation)).trans ?_)
  exact congrArg List.sum (List.map_congr_left (fun data _ =>
    fixed_election_split_ENTIRE_original_colored_weight vertices permutation data))

/-- The same exact original graph count is now a support sum over the
literal independent selected/remaining partition populations. No
inventory/profile or fixed-component premises are imposed. -/
theorem actual_fixed_election_ENTIRE_original_graph_independent_support_inventory_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        ((equivariantSetPartitionListing (subtypeListing vertices selected.val)
          (invariantSubsetPermutation permutation selected)).elements.map (fun markedPartition =>
          ((equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map
              (fun remainingPartition =>
                electionSplitPhysicalReturnContent vertices permutation ⟨selected,markedPartition,remainingPartition⟩ *
                  (EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ selected.val v)) remainingPartition : Int) *
                    (2 ^ electionSplitPhysicalCrossExponent vertices permutation selected remainingPartition : Nat))).sum)).sum)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_independent_partition_split_formula vertices permutation).trans ?_
  have sigmaSum := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))
    (electionSplitPhysicalWeight vertices permutation)
  refine sigmaSum.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact weighted_product_sum_integer
    (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (fun parts => electionSplitPhysicalWeight vertices permutation ⟨selected,parts⟩)

end ReducibleFlow.Formal

/-! FR728: BOTH actual restricted/original orbit maps, full physical return conjugacy and exact signed-content restriction join to the entire original marked*B-core*inventory count. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}
open Classical

/-- BOTH orbit maps retain precisely the whole original component
orbits in the saturated invariant physical restriction. -/
noncomputable def electionRestrictedPartitionOrbitLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (StrongSetBlockOrbit (equivariantPartitionRestriction partition selected))
      {orbit : StrongSetBlockOrbit partition //
        (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
          (equivariantPartitionBlockSelection partition selected saturated) orbit} :=
  (equivariantOrbitLabels (restrictedPartitionBlockLabels partition selected saturated)
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated))
    (restricted_partition_block_labels_commutes partition selected saturated)).trans
      (invariantSubsetOrbitLabels (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated))

theorem election_restricted_partition_orbit_ENTIRE_original_map {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected)) :
    ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val =
      equivariantOrbitMap (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
        (equivariantPartitionBlockPermutation partition) (restrictedPartitionBlockEmbedding partition.val selected.val)
        (restricted_partition_block_embedding_commutes partition selected) orbit := by
  induction orbit using Quotient.inductionOn with
  | h C => rfl

theorem election_restricted_partition_orbit_ENTIRE_actual_period (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected)) :
    StrongSetBlockCyclePeriod (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected) orbit =
        StrongSetBlockCyclePeriod vertices partition
          ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val := by
  have periods := equivariant_orbit_length_preserved
    (quotientListing (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected).val)
    (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (equivariantPartitionBlockPermutation partition) (restrictedPartitionBlockEmbedding partition.val selected.val)
    (fun {_ _} same => restricted_partition_block_embedding_injective partition.val selected.val same)
    (restricted_partition_block_embedding_commutes partition selected) orbit
  rw [finite_orbit_length_eq_period,finite_orbit_length_eq_period] at periods
  exact periods.trans (congrArg (StrongSetBlockCyclePeriod vertices partition)
    (election_restricted_partition_orbit_ENTIRE_original_map partition selected saturated orbit).symm)

/-- The restricted canonical base is at an actual position of the
original physical component cycle; no agreement of arbitrary bases is
assumed. -/
theorem election_restricted_partition_orbit_ENTIRE_base_position (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected)) :
    ∃ k : Fin (StrongSetBlockCyclePeriod vertices partition
      ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val),
      (strongSetBlockCycleLabels vertices partition).forward
        ⟨((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val,k⟩ =
          restrictedPartitionBlockEmbedding partition.val selected.val
            (strongSetOrbitBase (equivariantPartitionRestriction partition selected) orbit) := by
  let restricted := equivariantPartitionRestriction partition selected
  let orbitMap := equivariantOrbitMap (equivariantPartitionBlockPermutation restricted)
    (equivariantPartitionBlockPermutation partition) (restrictedPartitionBlockEmbedding partition.val selected.val)
    (restricted_partition_block_embedding_commutes partition selected)
  have member := congrArg orbitMap (permutation_orbit_representative_member
    (equivariantPartitionBlockPermutation restricted) orbit)
  change permutationOrbitOf (equivariantPartitionBlockPermutation partition)
    (restrictedPartitionBlockEmbedding partition.val selected.val (strongSetOrbitBase restricted orbit)) = orbitMap orbit at member
  have mapped := election_restricted_partition_orbit_ENTIRE_original_map partition selected saturated orbit
  exact finite_orbit_position_representation (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) _ _ (member.trans mapped.symm)

noncomputable def electionRestrictedPartitionReturnLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected)) :
    LabelIso (PartitionBlock partition.val
      (strongSetOrbitBase partition ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val))
      (PartitionBlock (restrictSetPartition partition.val selected.val)
        (strongSetOrbitBase (equivariantPartitionRestriction partition selected) orbit)) :=
  let position := election_restricted_partition_orbit_ENTIRE_base_position vertices partition selected saturated orbit
  (strongSetOrbitChart vertices partition _ (Classical.choose position)).trans
    ((fiberEqualityLabels (PartitionBlock partition.val) (Classical.choose_spec position)).trans
      (restrictedPartitionFiberLabels partition selected saturated _).symm)

theorem election_restricted_partition_return_labels_ENTIRE_physical_value (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected))
    (v : PartitionBlock partition.val
      (strongSetOrbitBase partition ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val)) :
    (((electionRestrictedPartitionReturnLabels vertices partition selected saturated orbit).forward v).val).val =
      (permutation.power (Classical.choose
        (election_restricted_partition_orbit_ENTIRE_base_position vertices partition selected saturated orbit)).val).forward v.val := by
  unfold electionRestrictedPartitionReturnLabels
  change ((fiberEqualityLabels (PartitionBlock partition.val) _).forward
    ((strongSetOrbitChart vertices partition _ _).forward v)).val = _
  exact (predicate_fiber_equality_value (fun v C => Quotient.mk partition.val v = C) _ _).trans
    (strong_set_orbit_chart_value vertices partition _ _ v)

theorem election_invariant_subset_power_ENTIRE_physical_value (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (n : Nat) (v : {v // selected.val v}) :
    (((invariantSubsetPermutation permutation selected).power n).forward v).val = (permutation.power n).forward v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change permutation.forward ((((invariantSubsetPermutation permutation selected).power n).forward v).val) =
      permutation.forward ((permutation.power n).forward v.val)
    exact congrArg permutation.forward ih

/-- The full return maps are conjugate on actual physical vertices,
including the shift between their independently chosen canonical bases. -/
theorem election_restricted_partition_return_ENTIRE_commutes (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected))
    (v : PartitionBlock partition.val
      (strongSetOrbitBase partition ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val)) :
    (electionRestrictedPartitionReturnLabels vertices partition selected saturated orbit).forward
      ((strongSetOrbitReturn vertices partition
        ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val).forward v) =
      (strongSetOrbitReturn (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected) orbit).forward
        ((electionRestrictedPartitionReturnLabels vertices partition selected saturated orbit).forward v) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [election_restricted_partition_return_labels_ENTIRE_physical_value,strong_set_orbit_return_value]
  have returned := congrArg Subtype.val
    (strong_set_orbit_return_value (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected) orbit
      ((electionRestrictedPartitionReturnLabels vertices partition selected saturated orbit).forward v))
  rw [election_invariant_subset_power_ENTIRE_physical_value,
    election_restricted_partition_return_labels_ENTIRE_physical_value,
    election_restricted_partition_orbit_ENTIRE_actual_period vertices partition selected saturated orbit] at returned
  rw [returned]
  exact (label_power_add_apply permutation _ _ v.val).symm.trans
    ((congrArg (fun n => (permutation.power n).forward v.val) (Nat.add_comm _ _)).trans
      (label_power_add_apply permutation _ _ v.val))

/-- Relabeling all original everywhere-valid strong graphs preserves the
actual full fixed-graph population, with BOTH graph transport inverses. -/
theorem actual_all_valid_strong_fixed_number_ENTIRE_relabel (source : FiniteListing V)
    (target : FiniteListing W) (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    actualAllValidStrongFixedNumber source first = actualAllValidStrongFixedNumber target second := by
  have counted := cardinality_bijection ⟨allValidStrongInvariantAtomListing source first⟩
    ⟨allValidStrongInvariantAtomListing target second⟩
    (allValidStrongInvariantTransportLabels source target labels first second commutes).forward
    (allValidStrongInvariantTransportLabels source target labels first second commutes).backward
    (allValidStrongInvariantTransportLabels source target labels first second commutes).left_inverse
    (allValidStrongInvariantTransportLabels source target labels first second commutes).right_inverse
  exact (all_valid_strong_invariant_ENTIRE_original_graph_count source first).symm.trans
    (counted.trans (all_valid_strong_invariant_ENTIRE_original_graph_count target second))

/-- BOTH actual return masses are unchanged by the full physical
restriction conjugacy: original all-root-valid strong graphs and
ordinary pointed valid-region graphs, including empty fixed fibers. -/
theorem election_restricted_partition_return_ENTIRE_original_masses (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected)) :
    let originalOrbit := ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val
    let originalVertices := partitionBlockListing vertices partition.val (strongSetOrbitBase partition originalOrbit)
    let restricted := equivariantPartitionRestriction partition selected
    let restrictedVertices := partitionBlockListing (subtypeListing vertices selected.val) restricted.val (strongSetOrbitBase restricted orbit)
    actualAllValidStrongFixedNumber originalVertices (strongSetOrbitReturn vertices partition originalOrbit) =
      actualAllValidStrongFixedNumber restrictedVertices (strongSetOrbitReturn (subtypeListing vertices selected.val) restricted orbit) ∧
    finiteCardinality ⟨pointedEquivariantRegionListing originalVertices (strongSetOrbitReturn vertices partition originalOrbit)⟩ =
      finiteCardinality ⟨pointedEquivariantRegionListing restrictedVertices (strongSetOrbitReturn (subtypeListing vertices selected.val) restricted orbit)⟩ := by
  let labels := electionRestrictedPartitionReturnLabels vertices partition selected saturated orbit
  let commutes := election_restricted_partition_return_ENTIRE_commutes vertices partition selected saturated orbit
  exact ⟨actual_all_valid_strong_fixed_number_ENTIRE_relabel _ _ labels _ _ commutes,
    pointed_equivariant_region_count_relabel labels
      (partitionBlockListing vertices partition.val
        (strongSetOrbitBase partition ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val))
      (partitionBlockListing (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected).val
        (strongSetOrbitBase (equivariantPartitionRestriction partition selected) orbit)) _ _ commutes⟩

/-- Every selected ORIGINAL whole-orbit content product is exactly the
same content on the actual restricted physical partition. This applies
to BOTH the marked V_all-minus-ordinary and ordinary colors. -/
theorem election_restricted_partition_ENTIRE_original_color_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (color : Prop) :
    ((subtypeListing (equivariantPartitionBlockOrbitListing vertices partition)
      ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
        (equivariantPartitionBlockSelection partition selected saturated))).elements.map (fun orbit =>
          if color then
            (actualAllValidStrongFixedNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
              (strongSetOrbitReturn vertices partition orbit.val) : Int) -
              (finiteCardinality ⟨pointedEquivariantRegionListing
                (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
                (strongSetOrbitReturn vertices partition orbit.val)⟩ : Int)
          else (finiteCardinality ⟨pointedEquivariantRegionListing
            (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
            (strongSetOrbitReturn vertices partition orbit.val)⟩ : Int))).prod =
      electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected) (fun _ => color) := by
  let restricted := equivariantPartitionRestriction partition selected
  let restrictedVertices := subtypeListing vertices selected.val
  let labels := electionRestrictedPartitionOrbitLabels partition selected saturated
  let selectedOrbits := subtypeListing (equivariantPartitionBlockOrbitListing vertices partition)
    ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
      (equivariantPartitionBlockSelection partition selected saturated))
  let sourceWeight := fun orbit : StrongSetBlockOrbit restricted =>
    if color then
      (actualAllValidStrongFixedNumber (partitionBlockListing restrictedVertices restricted.val (strongSetOrbitBase restricted orbit))
        (strongSetOrbitReturn restrictedVertices restricted orbit) : Int) -
        (finiteCardinality ⟨pointedEquivariantRegionListing
          (partitionBlockListing restrictedVertices restricted.val (strongSetOrbitBase restricted orbit))
          (strongSetOrbitReturn restrictedVertices restricted orbit)⟩ : Int)
    else (finiteCardinality ⟨pointedEquivariantRegionListing
      (partitionBlockListing restrictedVertices restricted.val (strongSetOrbitBase restricted orbit))
      (strongSetOrbitReturn restrictedVertices restricted orbit)⟩ : Int)
  let targetWeight := fun orbit : {orbit : StrongSetBlockOrbit partition //
      (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
        (equivariantPartitionBlockSelection partition selected saturated) orbit} =>
    if color then
      (actualAllValidStrongFixedNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
        (strongSetOrbitReturn vertices partition orbit.val) : Int) -
        (finiteCardinality ⟨pointedEquivariantRegionListing
          (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
          (strongSetOrbitReturn vertices partition orbit.val)⟩ : Int)
    else (finiteCardinality ⟨pointedEquivariantRegionListing
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
      (strongSetOrbitReturn vertices partition orbit.val)⟩ : Int)
  exact (weighted_product_relabel_integer (equivariantPartitionBlockOrbitListing restrictedVertices restricted)
    selectedOrbits labels sourceWeight targetWeight (fun orbit => by
      have masses := election_restricted_partition_return_ENTIRE_original_masses vertices partition selected saturated orbit
      dsimp only [sourceWeight,targetWeight]
      by_cases marked : color
      · simp only [ite_eq_left marked]
        rw [masses.1,masses.2]
      · simp only [ite_eq_right marked]
        rw [masses.2])).symm

/-- The invariant complement predicate on whole original orbits is
literally the complement of the original orbit predicate. -/
theorem election_orbit_predicate_ENTIRE_complement {I : Type u} (permutation : LabelIso I I)
    (selected : InvariantPredicate permutation) :
    (invariantPredicateOrbitLabels permutation).forward (complementInvariantPredicate permutation selected) =
      fun orbit => ¬ (invariantPredicateOrbitLabels permutation).forward selected orbit := by
  funext orbit
  induction orbit using Quotient.inductionOn with
  | h C => rfl

/-- Exact signed colored-content restriction identity over EVERY actual
physical component orbit. Canonical-base transport and BOTH actual
return graph fibers justify the factors; no product grammar is assumed. -/
theorem election_partition_ENTIRE_original_colored_content_restriction (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    electionActualReturnOrbitContentProduct vertices partition
      ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
        (equivariantPartitionBlockSelection partition selected saturated)) =
      electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected) (fun _ => True) *
      electionActualReturnOrbitContentProduct (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) (fun _ => False) := by
  let listing := equivariantPartitionBlockOrbitListing vertices partition
  let marked := (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
    (equivariantPartitionBlockSelection partition selected saturated)
  let ordinary := fun orbit : StrongSetBlockOrbit partition =>
    (finiteCardinality ⟨pointedEquivariantRegionListing
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit)⟩ : Int)
  let correction := fun orbit : StrongSetBlockOrbit partition =>
    (actualAllValidStrongFixedNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit) : Int) - ordinary orbit
  have left := election_restricted_partition_ENTIRE_original_color_product vertices partition selected saturated True
  simp only [ite_true] at left
  have right := election_restricted_partition_ENTIRE_original_color_product vertices partition
    (complementInvariantPredicate permutation selected)
    (complementPartitionSaturated partition.val selected.val saturated) False
  rw [equivariant_partition_block_selection_complement partition selected saturated,election_orbit_predicate_ENTIRE_complement] at right
  simp only [ite_false] at right
  have split := signed_marked_product_subtype_split listing ordinary correction marked
  exact split.trans (congr (congrArg Int.mul left) right)

/-- The exact missing global join: joined original signed content equals
the selected independent marked content times the remaining ordinary B
region stock, including empty supports and return derangements. -/
theorem election_split_ENTIRE_original_marked_content_times_remaining_B (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantMarkedPartitionSplit permutation) :
    electionSplitPhysicalReturnContent vertices permutation data =
      electionActualReturnOrbitContentProduct (subtypeListing vertices data.fst.val) data.snd.fst (fun _ => True) *
        (EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Int) := by
  let joined := joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd
  let saturated := joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd
  have content := election_partition_ENTIRE_original_colored_content_restriction vertices joined data.fst saturated
  have left := restrict_join_equivariant_partition_left permutation data.fst data.snd.fst data.snd.snd
  have right := restrict_join_equivariant_partition_right permutation data.fst data.snd.fst data.snd.snd
  change equivariantPartitionRestriction joined data.fst = data.snd.fst at left
  change equivariantPartitionRestriction joined (complementInvariantPredicate permutation data.fst) = data.snd.snd at right
  rw [left,right] at content
  exact content.trans (congrArg (fun n : Int =>
    electionActualReturnOrbitContentProduct (subtypeListing vertices data.fst.val) data.snd.fst (fun _ => True) * n)
    (fixed_election_ordinary_regions_ENTIRE_actual_return_content_existing_B
      (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd))

/-- Full independent physical split weight is now marked selected
content TIMES the genuine remaining B-region/acyclic-core D fiber TIMES
the complete physical cross inventory kernel. -/
theorem fixed_election_split_ENTIRE_original_marked_B_core_inventory_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantMarkedPartitionSplit permutation) :
    electionSplitPhysicalWeight vertices permutation data =
      electionActualReturnOrbitContentProduct (subtypeListing vertices data.fst.val) data.snd.fst (fun _ => True) *
        (EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd *
          EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Nat) *
            (2 ^ electionSplitPhysicalCrossExponent vertices permutation data.fst data.snd.snd : Nat) := by
  unfold electionSplitPhysicalWeight
  rw [election_split_ENTIRE_original_marked_content_times_remaining_B]
  simp only [Int.natCast_mul,Int.mul_assoc]

/-- ENTIRE original fixed every-election count on independent invariant
supports, with genuinely separate marked and ordinary/acyclic stocks.
Every original graph/return/cross population is retained. -/
theorem actual_fixed_election_ENTIRE_original_graph_marked_B_core_inventory_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((equivariantMarkedPartitionSplitListing vertices permutation).elements.map (fun data =>
        electionActualReturnOrbitContentProduct (subtypeListing vertices data.fst.val) data.snd.fst (fun _ => True) *
          (EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd *
            EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Nat) *
              (2 ^ electionSplitPhysicalCrossExponent vertices permutation data.fst data.snd.snd : Nat))).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_independent_partition_split_formula vertices permutation).trans ?_
  exact congrArg List.sum (List.map_congr_left (fun data _ =>
    fixed_election_split_ENTIRE_original_marked_B_core_inventory_weight vertices permutation data))

end ReducibleFlow.Formal

/-! FR729: ENTIRE original fixed every-election graph count in complete physical signed marked/D inventory convolution, with exact elimination of the marked inventory. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w v z
variable {V : Type u}
open Classical

/-- Independent tagged fiber sums may be supplied as already proved
values, keeping the physical specialization within default elaboration limits. -/
theorem election_weighted_product_ENTIRE_tag_fiber_values
    {X : Type u} {Y : Type w} {A : Type v} {B : Type z}
    (left : FiniteListing X) (right : FiniteListing Y)
    (leftTags : FiniteListing A) (rightTags : FiniteListing B)
    (leftTag : X → A) (rightTag : Y → B) (leftWeight : X → Int) (rightWeight : Y → Int)
    (leftFiber : A → Int) (rightFiber : B → Int)
    (leftLaw : ∀ a,(left.elements.map (fun x => if leftTag x=a then leftWeight x else 0)).sum=leftFiber a)
    (rightLaw : ∀ b,(right.elements.map (fun y => if rightTag y=b then rightWeight y else 0)).sum=rightFiber b)
    (coefficient : A → B → Int) :
    ((productListing left right).elements.map (fun pair =>
      leftWeight pair.fst * rightWeight pair.snd * coefficient (leftTag pair.fst) (rightTag pair.snd))).sum =
      (leftTags.elements.map (fun a => (rightTags.elements.map (fun b =>
        leftFiber a * rightFiber b * coefficient a b)).sum)).sum := by
  refine (weighted_product_tag_grouping_integer left right leftTags rightTags leftTag rightTag
    leftWeight rightWeight coefficient).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  exact congrArg (fun n : Int => n*coefficient a b)
    (congr (congrArg Int.mul (leftLaw a)) (rightLaw b))

/-- Actual signed all-marked content of the entire original physical
partition population, retaining its complete component-cycle inventory. -/
noncomputable def electionMarkedPartitionInventoryContent (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) : Int :=
  ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
    if PartitionBlockOrbitInventory vertices partition = inventory then
      electionActualReturnOrbitContentProduct vertices partition (fun _ => True) else 0)).sum

/-- The same actual signed marked stock with the component inventory
summed out. Cross edges never enter these marked component orbits. -/
noncomputable def electionMarkedPartitionContentNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Int :=
  ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
    electionActualReturnOrbitContentProduct vertices partition (fun _ => True))).sum

theorem election_marked_partition_ENTIRE_inventory_tag_fiber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : EquivariantPartitionInventorySupport vertices permutation) :
    ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
      if finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition = inventory then
        electionActualReturnOrbitContentProduct vertices partition (fun _ => True) else 0)).sum =
      electionMarkedPartitionInventoryContent vertices permutation inventory.val := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory.val
  · have tagged : finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition = inventory := Subtype.ext same
    rw [ite_eq_left same,ite_eq_left tagged]
  · have tagged : finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition ≠ inventory :=
      fun equal => same (congrArg Subtype.val equal)
    rw [ite_eq_right same,ite_eq_right tagged]

/-- The complete represented inventory support, not a prefix of it,
sums to the original physical signed marked stock. -/
theorem election_marked_partition_ENTIRE_complete_inventory_total (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ((equivariantPartitionInventorySupportListing vertices permutation).elements.map (fun inventory =>
      electionMarkedPartitionInventoryContent vertices permutation inventory.val)).sum =
        electionMarkedPartitionContentNumber vertices permutation := by
  have grouped := weighted_tag_grouping_integer (equivariantSetPartitionListing vertices permutation).elements
    (equivariantPartitionInventorySupportListing vertices permutation)
    (finiteTagImageTag (PartitionBlockOrbitInventory vertices))
    (fun partition => electionActualReturnOrbitContentProduct vertices partition (fun _ => True)) (fun _ => 1)
  simp only [Int.mul_one] at grouped
  refine Eq.trans ?_ grouped.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro inventory _
  refine (election_marked_partition_ENTIRE_inventory_tag_fiber vertices permutation inventory).symm.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition=inventory <;>
    simp only [same,ite_true,ite_false]

/-- Exact source-vertex/remaining-header cycle kernel on the full
physical inventory. The bounds cover every possible physical cycle. -/
noncomputable def electionSourceCrossInventoryFactor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (rightInventory : Nat → Nat) : Int :=
  (2 ^ OrbitInventoryEdgeKernel (subtypeListing vertices selected.val).elements.length
    (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
    (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    rightInventory : Nat)

/-- BOTH actual partition inventories remain explicit in this exact
physical signed marked/D convolution. -/
noncomputable def electionMarkedDInventoryConvolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) : Int :=
  ((equivariantPartitionInventorySupportListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected)).elements.map (fun leftInventory =>
    ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map (fun rightInventory =>
      electionMarkedPartitionInventoryContent (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) leftInventory.val *
      (EquivariantAcyclicInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val : Int) *
      electionSourceCrossInventoryFactor vertices permutation selected rightInventory.val)).sum)).sum

/-- Complete signed marked/D inventory grouping on independent physical
vertex actions, before specialization to nested selected-support subtypes. -/
theorem election_ENTIRE_independent_marked_D_inventory_grouping {X : Type u} {Y : Type w}
    (leftVertices : FiniteListing X) (rightVertices : FiniteListing Y)
    (leftPermutation : LabelIso X X) (rightPermutation : LabelIso Y Y)
    (coefficient : EquivariantPartitionInventorySupport rightVertices rightPermutation → Int) :
    ((productListing (equivariantSetPartitionListing leftVertices leftPermutation)
      (equivariantSetPartitionListing rightVertices rightPermutation)).elements.map (fun parts =>
        electionActualReturnOrbitContentProduct leftVertices parts.fst (fun _ => True) *
          ((EquivariantPartitionRegionNumber rightVertices parts.snd *
            EquivariantPartitionAcyclicCoreNumber rightVertices parts.snd : Nat) : Int) *
          coefficient (finiteTagImageTag (PartitionBlockOrbitInventory rightVertices) parts.snd))).sum =
    ((equivariantPartitionInventorySupportListing leftVertices leftPermutation).elements.map (fun leftInventory =>
      ((equivariantPartitionInventorySupportListing rightVertices rightPermutation).elements.map (fun rightInventory =>
        electionMarkedPartitionInventoryContent leftVertices leftPermutation leftInventory.val *
          (EquivariantAcyclicInventoryNumber rightVertices rightPermutation rightInventory.val : Int) *
          coefficient rightInventory)).sum)).sum := by
  let leftParts := equivariantSetPartitionListing leftVertices leftPermutation
  let rightParts := equivariantSetPartitionListing rightVertices rightPermutation
  have grouped := election_weighted_product_ENTIRE_tag_fiber_values leftParts rightParts
    (equivariantPartitionInventorySupportListing leftVertices leftPermutation)
    (equivariantPartitionInventorySupportListing rightVertices rightPermutation)
    (finiteTagImageTag (PartitionBlockOrbitInventory leftVertices))
    (finiteTagImageTag (PartitionBlockOrbitInventory rightVertices))
    (fun partition => electionActualReturnOrbitContentProduct leftVertices partition (fun _ => True))
    (fun partition => (EquivariantPartitionRegionNumber rightVertices partition *
      EquivariantPartitionAcyclicCoreNumber rightVertices partition : Nat))
    (fun inventory => electionMarkedPartitionInventoryContent leftVertices leftPermutation inventory.val)
    (fun inventory => (EquivariantAcyclicInventoryNumber rightVertices rightPermutation inventory.val : Int))
    (by
      intro inventory
      refine (congrArg List.sum (List.map_congr_left ?_)).trans
        (election_marked_partition_ENTIRE_inventory_tag_fiber leftVertices leftPermutation inventory)
      intro partition _
      by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory leftVertices) partition=inventory <;>
        simp only [same,ite_true,ite_false])
    (by
      intro inventory
      refine (congrArg List.sum (List.map_congr_left ?_)).trans
        (equivariant_acyclic_inventory_tag_fiber rightVertices rightPermutation inventory)
      intro partition _
      by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory rightVertices) partition=inventory <;>
        simp only [same,ite_true,ite_false])
    (fun _ rightInventory => coefficient rightInventory)
  exact grouped

/-- Grouping the complete independent ORIGINAL physical partitions
joins the genuine remaining B-region/acyclic-core fibers to the existing
D stock, preserving the signed marked stock and ALL cross factors. -/
theorem fixed_election_ENTIRE_original_partition_marked_D_inventory_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    ((productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (fun parts => electionSplitPhysicalWeight vertices permutation ⟨selected,parts⟩)).sum =
        electionMarkedDInventoryConvolution vertices permutation selected := by
  have terms := congrArg List.sum (List.map_congr_left
    (l := (productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements)
    (fun parts _ => fixed_election_split_ENTIRE_original_marked_B_core_inventory_weight vertices permutation ⟨selected,parts⟩))
  exact terms.trans (election_ENTIRE_independent_marked_D_inventory_grouping
    (subtypeListing vertices selected.val) (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation selected)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (fun rightInventory => electionSourceCrossInventoryFactor vertices permutation selected rightInventory.val))

/-- ENTIRE original every-election fixed-graph count as the exact signed
marked/D inventory convolution on all invariant physical vertex supports. -/
theorem actual_fixed_election_ENTIRE_original_graph_marked_D_inventory_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((invariantPredicateListing vertices permutation).elements.map
        (electionMarkedDInventoryConvolution vertices permutation)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_independent_partition_split_formula vertices permutation).trans ?_
  have supportSum := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))
    (electionSplitPhysicalWeight vertices permutation)
  exact supportSum.trans (congrArg List.sum (List.map_congr_left (fun selected _ =>
    fixed_election_ENTIRE_original_partition_marked_D_inventory_convolution vertices permutation selected)))

/-- Only the remaining unmarked header-cycle inventory is stored. The
marked component-cycle inventory is already summed in the actual signed
stock because it has no later incoming cross edges. -/
noncomputable def electionUnmarkedDInventoryConvolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) : Int :=
  electionMarkedPartitionContentNumber (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) *
  ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map (fun rightInventory =>
      (EquivariantAcyclicInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val : Int) *
      electionSourceCrossInventoryFactor vertices permutation selected rightInventory.val)).sum

/-- Exact all-order marked-inventory state projection. Complete physical
marked inventories are eliminated by their proved fiber sum, while the
original D stock and full cross kernel retain the unmarked inventory. -/
theorem election_ENTIRE_original_marked_inventory_projection (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    electionMarkedDInventoryConvolution vertices permutation selected =
      electionUnmarkedDInventoryConvolution vertices permutation selected := by
  let leftVertices := subtypeListing vertices selected.val
  let leftPermutation := invariantSubsetPermutation permutation selected
  let leftInventories := equivariantPartitionInventorySupportListing leftVertices leftPermutation
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let rightInventories := equivariantPartitionInventorySupportListing rightVertices rightPermutation
  let rightWeight := fun inventory : EquivariantPartitionInventorySupport rightVertices rightPermutation =>
    (EquivariantAcyclicInventoryNumber rightVertices rightPermutation inventory.val : Int) *
      electionSourceCrossInventoryFactor vertices permutation selected inventory.val
  have rows : ∀ leftInventory : EquivariantPartitionInventorySupport leftVertices leftPermutation,
      (rightInventories.elements.map (fun rightInventory =>
        electionMarkedPartitionInventoryContent leftVertices leftPermutation leftInventory.val *
          (EquivariantAcyclicInventoryNumber rightVertices rightPermutation rightInventory.val : Int) *
          electionSourceCrossInventoryFactor vertices permutation selected rightInventory.val)).sum =
      electionMarkedPartitionInventoryContent leftVertices leftPermutation leftInventory.val *
        (rightInventories.elements.map rightWeight).sum := by
    intro leftInventory
    have associated := congrArg List.sum (List.map_congr_left (l := rightInventories.elements)
      (fun rightInventory _ => Int.mul_assoc
        (electionMarkedPartitionInventoryContent leftVertices leftPermutation leftInventory.val)
        (EquivariantAcyclicInventoryNumber rightVertices rightPermutation rightInventory.val : Int)
        (electionSourceCrossInventoryFactor vertices permutation selected rightInventory.val)))
    exact associated.trans (sum_map_mul_left_integer rightInventories.elements
      (electionMarkedPartitionInventoryContent leftVertices leftPermutation leftInventory.val) rightWeight)
  refine (congrArg List.sum (List.map_congr_left (fun inventory _ => rows inventory))).trans ?_
  refine (sum_map_mul_right_integer leftInventories.elements (rightInventories.elements.map rightWeight).sum
    (fun inventory => electionMarkedPartitionInventoryContent leftVertices leftPermutation inventory.val)).trans ?_
  exact congrArg (fun n : Int => n * (rightInventories.elements.map rightWeight).sum)
    (election_marked_partition_ENTIRE_complete_inventory_total leftVertices leftPermutation)

/-- ENTIRE original fixed every-election graph count after the exact
marked-inventory projection. The only stored header inventory is the
remaining unmarked one, with original D counts and complete gcd powers. -/
theorem actual_fixed_election_ENTIRE_original_graph_unmarked_D_inventory_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((invariantPredicateListing vertices permutation).elements.map
        (electionUnmarkedDInventoryConvolution vertices permutation)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_marked_D_inventory_formula vertices permutation).trans ?_
  exact congrArg List.sum (List.map_congr_left (fun selected _ =>
    election_ENTIRE_original_marked_inventory_projection vertices permutation selected))

end ReducibleFlow.Formal

/-! FR730: ENTIRE original signed marked stock anchor/period/complete-cycle phase recurrence, original empty base and strict recursive decrease; existing ordinary phase evaluator joined. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}
open Classical

/-- The SAME color's actual return contents factor across a saturated
physical restriction; both sides use the proved full-return conjugacies. -/
theorem election_partition_ENTIRE_constant_color_content_restriction (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (color : Prop) :
    electionActualReturnOrbitContentProduct vertices partition (fun _ => color) =
      electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected) (fun _ => color) *
      electionActualReturnOrbitContentProduct (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) (fun _ => color) := by
  let listing := equivariantPartitionBlockOrbitListing vertices partition
  let marked := (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
    (equivariantPartitionBlockSelection partition selected saturated)
  let weight := fun orbit : StrongSetBlockOrbit partition =>
    if color then
      (actualAllValidStrongFixedNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (strongSetOrbitReturn vertices partition orbit) : Int) -
        (finiteCardinality ⟨pointedEquivariantRegionListing
          (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
          (strongSetOrbitReturn vertices partition orbit)⟩ : Int)
    else (finiteCardinality ⟨pointedEquivariantRegionListing
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit)⟩ : Int)
  have left := election_restricted_partition_ENTIRE_original_color_product vertices partition selected saturated color
  have right := election_restricted_partition_ENTIRE_original_color_product vertices partition
    (complementInvariantPredicate permutation selected)
    (complementPartitionSaturated partition.val selected.val saturated) color
  rw [equivariant_partition_block_selection_complement partition selected saturated,election_orbit_predicate_ENTIRE_complement] at right
  have split := signed_marked_product_subtype_split listing weight weight marked
  unfold signedMarkedProduct at split
  simp only [ite_self] at split
  exact split.trans (congr (congrArg Int.mul left) right)

/-- The independent joined physical partitions have exactly the product
of their signed marked contents, with both original restrictions recovered. -/
theorem election_joined_partition_ENTIRE_constant_color_content (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition (invariantSubsetPermutation permutation
      (complementInvariantPredicate permutation selected))) (color : Prop) :
    electionActualReturnOrbitContentProduct vertices (joinEquivariantPartitions permutation selected left right) (fun _ => color) =
      electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left (fun _ => color) *
      electionActualReturnOrbitContentProduct (subtypeListing vertices (fun v => ¬ selected.val v)) right (fun _ => color) := by
  have content := election_partition_ENTIRE_constant_color_content_restriction vertices
    (joinEquivariantPartitions permutation selected left right) selected
    (joined_equivariant_partition_saturated permutation selected left right) color
  rw [restrict_join_equivariant_partition_left,restrict_join_equivariant_partition_right] at content
  exact content

/-- The finite independent signed pair population has the product of
its two genuine fiber sums, including empty and negative-weight cases. -/
theorem election_weighted_independent_pair_ENTIRE_integer_factorization (left : FiniteListing V)
    (right : FiniteListing W) (leftWeight : V → Int) (rightWeight : W → Int) :
    ((productListing left right).elements.map (fun pair => leftWeight pair.fst * rightWeight pair.snd)).sum =
      (left.elements.map leftWeight).sum * (right.elements.map rightWeight).sum := by
  refine (weighted_product_sum_integer left right (fun pair => leftWeight pair.fst * rightWeight pair.snd)).trans ?_
  have rows := congrArg List.sum (List.map_congr_left (l := left.elements)
    (fun a _ => sum_map_mul_left_integer right.elements (leftWeight a) rightWeight))
  exact rows.trans (sum_map_mul_right_integer left.elements (right.elements.map rightWeight).sum leftWeight)

/-- The actual original signed marked stock is decomposed by the
unique whole component orbit containing an arbitrary physical anchor.
BOTH partition/support maps precede the independent content factors. -/
theorem election_marked_stock_ENTIRE_original_anchor_orbit_recurrence (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    electionMarkedPartitionContentNumber vertices permutation =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          ((selectedSingleBlockOrbitListing vertices permutation anchor selected).elements.map (fun partition =>
            electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val.val) partition.val (fun _ => True))).sum *
          electionMarkedPartitionContentNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).sum := by
  have split := equivariant_partition_anchor_orbit_weighted_sum vertices permutation anchor
    (fun partition => electionActualReturnOrbitContentProduct vertices partition (fun _ => True))
  refine split.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  let left := selectedSingleBlockOrbitListing vertices permutation anchor selected
  let right := equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
  have terms := congrArg List.sum (List.map_congr_left (l := (productListing left right).elements)
    (fun parts _ => election_joined_partition_ENTIRE_constant_color_content vertices permutation selected.val parts.fst.val parts.snd True))
  exact terms.trans (election_weighted_independent_pair_ENTIRE_integer_factorization left right
    (fun partition => electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val.val) partition.val (fun _ => True))
    (fun partition => electionActualReturnOrbitContentProduct (subtypeListing vertices (fun v => ¬ selected.val.val v)) partition (fun _ => True)))

/-- Exact-period grouping of the WHOLE original signed single-orbit
partition population; the bound is its actual physical vertex count. -/
theorem election_single_block_orbit_ENTIRE_signed_period_weighted_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (weight : EquivariantSetPartition permutation → Int) :
    ((subtypeListing (equivariantSetPartitionListing vertices permutation)
      (fun partition => PartitionSingleBlockOrbit partition anchor)).elements.map (fun partition => weight partition.val)).sum =
      ((finListing vertices.elements.length).elements.map (fun length =>
        ((exactSingleBlockOrbitListing vertices permutation length.val anchor).elements.map
          (fun partition => weight partition.val)).sum)).sum := by
  let labels := singleBlockOrbitPeriodLabels vertices permutation anchor
  exact (weighted_sum_relabel_integer (subtypeListing (equivariantSetPartitionListing vertices permutation) _)
    (periodIndexedBlockPartitionListing vertices permutation anchor) labels (fun partition => weight partition.val)
    (fun data => weight data.snd.val) (fun _ => rfl)).trans
      (weighted_sigma_sum_integer (finListing vertices.elements.length)
        (fun length => exactSingleBlockOrbitListing vertices permutation length.val anchor) (fun data => weight data.snd.val))

/-- Actual signed content of ALL original physical component orbits of
this exact period; no return type or grammar is imposed in the stock. -/
noncomputable def electionExactMarkedOrbitContent (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) : Int :=
  ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
    electionActualReturnOrbitContentProduct vertices partition.val (fun _ => True))).sum

/-- ENTIRE original marked stock has the exact physical anchor-support/
period recurrence. The return content is the actual signed graph fiber,
and EVERY admissible period is included under its proved physical bound. -/
theorem election_marked_stock_ENTIRE_original_anchor_period_recurrence (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    electionMarkedPartitionContentNumber vertices permutation =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          ((finListing (subtypeListing vertices selected.val.val).elements.length).elements.map (fun length =>
            electionExactMarkedOrbitContent (subtypeListing vertices selected.val.val)
              (invariantSubsetPermutation permutation selected.val) length.val ⟨anchor,selected.property⟩ *
            electionMarkedPartitionContentNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
              (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).sum)).sum := by
  refine (election_marked_stock_ENTIRE_original_anchor_orbit_recurrence vertices permutation anchor).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have periods := election_single_block_orbit_ENTIRE_signed_period_weighted_sum
    (subtypeListing vertices selected.val.val) (invariantSubsetPermutation permutation selected.val) ⟨anchor,selected.property⟩
    (fun partition => electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val.val) partition (fun _ => True))
  let remainder := electionMarkedPartitionContentNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
  exact (congrArg (fun n : Int => n*remainder) periods).trans
    (sum_map_mul_right_integer (finListing (subtypeListing vertices selected.val.val).elements.length).elements remainder
      (fun length => electionExactMarkedOrbitContent (subtypeListing vertices selected.val.val)
        (invariantSubsetPermutation permutation selected.val) length.val ⟨anchor,selected.property⟩)).symm

/-- This recurrence's actual exact-period orbit stock is the literal
manuscript phase*(V_all-ordinary) for EVERY anchor and complete return
cycle type, including the fixed-point-free return cases. -/
theorem election_exact_marked_orbit_ENTIRE_original_phase_content {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) :
    electionExactMarkedOrbitContent vertices permutation length anchor =
      ((length+1)^slots : Nat) *
        ((actualAllValidStrongFixedNumber (returnCycleVertexListing sizes) (returnCyclePermutation sizes) : Int) -
          (finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ : Int)) :=
  fixed_election_marked_regions_ENTIRE_original_partition_phase_Vall_minus_ordinary vertices permutation length sizes atlas anchor

/-- Every recursive complement is strictly smaller than the original
physical population, because the selected whole orbit contains the anchor. -/
theorem election_marked_stock_ENTIRE_original_recursive_complement_decreases (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) :
    (subtypeListing vertices (fun v => ¬ selected.val.val v)).elements.length < vertices.elements.length := by
  have sizes := subset_and_complement_size vertices selected.val.val
  have positive := finite_listing_positive (subtypeListing vertices selected.val.val) ⟨anchor,selected.property⟩
  omega

/-- The original signed marked stock on the empty physical population
is one: the actual empty partition with its empty orbit product. -/
theorem election_marked_stock_ENTIRE_original_empty_population (vertices : FiniteListing V)
    (permutation : LabelIso V V) (empty : ∀ _v : V,False) :
    electionMarkedPartitionContentNumber vertices permutation = 1 := by
  let partition : EquivariantSetPartition permutation :=
    ⟨⟨(fun _ _ => True),⟨fun _ => True.intro,fun _ => True.intro,fun _ _ => True.intro⟩⟩,fun _ _ => Iff.rfl⟩
  have unique (other : EquivariantSetPartition permutation) : other=partition :=
    Subtype.ext (setoid_relation_ext (fun a _ => False.elim (empty a)))
  have partitions := finite_listing_unique (equivariantSetPartitionListing vertices permutation) partition unique
  have noOrbit (orbit : StrongSetBlockOrbit partition) : False :=
    empty (setPartitionBlockRepresentative partition.val (strongSetOrbitBase partition orbit))
  have noOrbits : (equivariantPartitionBlockOrbitListing vertices partition).elements=[] := by
    cases same : (equivariantPartitionBlockOrbitListing vertices partition).elements with
    | nil => rfl
    | cons orbit tail => exact False.elim (noOrbit orbit)
  unfold electionMarkedPartitionContentNumber
  rw [partitions]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  unfold electionActualReturnOrbitContentProduct
  rw [noOrbits]
  rfl

/-- A missing period divisibility condition empties the ORIGINAL
physical partition fiber itself, independently of any pointed roots. -/
theorem election_exact_marked_orbit_ENTIRE_nondvd_empty (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor v : V) (returnLength : Nat)
    (returns : (permutation.power returnLength).forward v=v) (missing : ¬ length+1 ∣ returnLength) :
    electionExactMarkedOrbitContent vertices permutation length anchor=0 := by
  have impossible (partition : ExactSingleBlockOrbitPartition permutation length anchor) : False :=
    missing (partition_block_period_divides_occupied_return partition.val anchor v (length+1) returnLength
      partition.property.2 (partition.property.1 (Quotient.mk partition.val.val v)) returns)
  have empty : (exactSingleBlockOrbitListing vertices permutation length anchor).elements=[] := by
    cases same : (exactSingleBlockOrbitListing vertices permutation length anchor).elements with
    | nil => rfl
    | cons partition tail => exact False.elim (impossible partition)
  unfold electionExactMarkedOrbitContent
  rw [empty]
  rfl

/-- The exact marked stock on every selected physical support is
normalized using ALL occupied original vertex cycles. -/
theorem election_selected_marked_orbit_ENTIRE_divisible_phase_content {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val) :
    electionExactMarkedOrbitContent (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor,selected.property⟩ =
      ((length+1)^((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length-1) : Nat) *
        ((actualAllValidStrongFixedNumber
          (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
          (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)) : Int) -
        (finiteCardinality ⟨pointedEquivariantRegionListing
          (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
          (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))⟩ : Int)) :=
  election_exact_marked_orbit_ENTIRE_original_phase_content (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) length
    (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)
    (normalizedCycleAtlas (selectedCycleListing cycles permutation sizes positive atlas selected.val)
      (selectedAnchorCycle permutation sizes positive atlas anchor selected) (invariantSubsetPermutation permutation selected.val)
      (fun i : SelectedCycleIndex permutation sizes positive atlas selected.val => sizes i.val) (fun i => positive i.val)
      (selectedCycleAtlas permutation sizes positive atlas selected.val) length divides) ⟨anchor,selected.property⟩

/-- Full original marked orbit content on arbitrary input cycle types.
Incompatible period fibers are zero because they have no physical
partition; compatible ones use actual original V_all and pointed graphs. -/
noncomputable def electionSelectedMarkedCycleContent {I : Type w} (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat) : Int :=
  if ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val then
    ((length+1)^((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length-1) : Nat) *
      ((actualAllValidStrongFixedNumber
        (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
        (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)) : Int) -
      (finiteCardinality ⟨pointedEquivariantRegionListing
        (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
        (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))⟩ : Int))
  else 0

/-- UNCONDITIONAL exact original marked single-orbit/complete cycle-type
join: period compatibility is derived or its physical fiber is empty.
No fixed header is chosen, including on derangement return types. -/
theorem election_selected_marked_orbit_ENTIRE_original_cycle_content_total {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (length : Nat) :
    electionExactMarkedOrbitContent (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor,selected.property⟩ =
        electionSelectedMarkedCycleContent cycles permutation sizes positive atlas anchor selected length := by
  unfold electionSelectedMarkedCycleContent
  by_cases divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val
  · rw [ite_eq_left divides]
    exact election_selected_marked_orbit_ENTIRE_divisible_phase_content vertices cycles permutation sizes positive atlas anchor selected length divides
  · rw [ite_eq_right divides]
    have witness : ∃ i : SelectedCycleIndex permutation sizes positive atlas selected.val,¬ length+1 ∣ sizes i.val := by
      apply Classical.byContradiction
      intro absent
      exact divides (fun i => Classical.byContradiction (fun missing => absent ⟨i,missing⟩))
    obtain ⟨i,missing⟩ := witness
    let vertex := atlas.labels.backward (cyclicAtlasOrigin sizes positive i.val)
    have member : selected.val.val vertex := i.property
    have returns := (cycle_atlas_exact_period atlas vertex).2.1
    change (permutation.power (sizes (atlas.labels.forward (atlas.labels.backward (cyclicAtlasOrigin sizes positive i.val))).fst)).forward vertex=vertex at returns
    rw [atlas.labels.right_inverse] at returns
    have restrictedReturns : ((invariantSubsetPermutation permutation selected.val).power (sizes i.val)).forward
        ⟨vertex,member⟩=⟨vertex,member⟩ :=
      Subtype.ext ((election_invariant_subset_power_ENTIRE_physical_value permutation selected.val (sizes i.val) ⟨vertex,member⟩).trans returns)
    exact election_exact_marked_orbit_ENTIRE_nondvd_empty (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor,selected.property⟩ ⟨vertex,member⟩ (sizes i.val) restrictedReturns missing

/-- ENTIRE original signed marked stock now obeys the complete physical
cycle-type phase recurrence. Every selected support and admissible period
is included, and incompatible fibers are proved empty. -/
theorem election_marked_stock_ENTIRE_original_complete_cycle_phase_recurrence {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) :
    electionMarkedPartitionContentNumber vertices permutation =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          ((finListing (subtypeListing vertices selected.val.val).elements.length).elements.map (fun length =>
            electionSelectedMarkedCycleContent cycles permutation sizes positive atlas anchor selected length.val *
              electionMarkedPartitionContentNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
                (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).sum)).sum := by
  refine (election_marked_stock_ENTIRE_original_anchor_period_recurrence vertices permutation anchor).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact congrArg (fun n : Int => n * electionMarkedPartitionContentNumber
    (subtypeListing vertices (fun v => ¬ selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))
    (election_selected_marked_orbit_ENTIRE_original_cycle_content_total vertices cycles permutation sizes positive atlas anchor selected length.val)

/-- The SAME complete-cycle marked coefficient reuses the existing
ordinary phase evaluator exactly; only the actual unpointed V_all phase
is added. Incompatible physical fibers and derangement returns are retained. -/
theorem election_selected_marked_cycle_ENTIRE_all_valid_minus_existing_ordinary {I : Type w}
    (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat) :
    electionSelectedMarkedCycleContent cycles permutation sizes positive atlas anchor selected length =
      (if ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val then
        ((length+1)^((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length-1) : Nat) *
          (actualAllValidStrongFixedNumber
            (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
            (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)) : Int)
      else 0) - (selectedSingleOrbitContent cycles permutation sizes positive atlas anchor selected length : Int) := by
  unfold electionSelectedMarkedCycleContent selectedSingleOrbitContent
  by_cases divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val
  · rw [ite_eq_left divides,ite_eq_left divides,ite_eq_left divides,Int.mul_sub,Int.natCast_mul]
  · rw [ite_eq_right divides,ite_eq_right divides,ite_eq_right divides,Int.natCast_zero,Int.sub_zero]

end ReducibleFlow.Formal

/-! FR731: Actual full-return conjugacy, complete signed stock/D/cross transport and ENTIRE original fixed-graph cycle-length histogram formula with exact binomial multiplicities. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w z
variable {V W : Type u}
open Classical

/-- BOTH orbit maps retain the complete physical component actions under
an original vertex conjugacy. -/
def electionRelabeledPartitionOrbitLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) :
    LabelIso (StrongSetBlockOrbit partition)
      (StrongSetBlockOrbit (relabelEquivariantSetPartition labels first second commutes partition)) :=
  equivariantOrbitLabels (unrootedQuotientLabels labels partition.val)
    (equivariantPartitionBlockPermutation partition)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))
    (relabeled_partition_blocks_commute labels first second commutes partition)

theorem election_relabeled_partition_orbit_ENTIRE_period (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (orbit : StrongSetBlockOrbit partition) :
    StrongSetBlockCyclePeriod source partition orbit =
      StrongSetBlockCyclePeriod target (relabelEquivariantSetPartition labels first second commutes partition)
        ((electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit) := by
  have periods := equivariant_orbit_length_preserved (quotientListing source partition.val)
    (quotientListing target (relabelEquivariantSetPartition labels first second commutes partition).val)
    (equivariantPartitionBlockPermutation partition)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))
    (unrootedQuotientLabels labels partition.val).forward
    (fun {_ _} same => label_iso_injective (unrootedQuotientLabels labels partition.val) same)
    (relabeled_partition_blocks_commute labels first second commutes partition) orbit
  rw [finite_orbit_length_eq_period,finite_orbit_length_eq_period] at periods
  exact periods

/-- Locate the image of the independently chosen source canonical base
in its actual target component cycle, retaining its entire shift. -/
theorem election_relabeled_partition_orbit_ENTIRE_base_position (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (orbit : StrongSetBlockOrbit partition) :
    let transported := relabelEquivariantSetPartition labels first second commutes partition
    let image := (electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit
    ∃ k : Fin (StrongSetBlockCyclePeriod target transported image),
      (strongSetBlockCycleLabels target transported).forward ⟨image,k⟩ =
        (unrootedQuotientLabels labels partition.val).forward (strongSetOrbitBase partition orbit) := by
  let orbitLabels := electionRelabeledPartitionOrbitLabels labels first second commutes partition
  have member := congrArg orbitLabels.forward
    (permutation_orbit_representative_member (equivariantPartitionBlockPermutation partition) orbit)
  change permutationOrbitOf (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))
    ((unrootedQuotientLabels labels partition.val).forward (strongSetOrbitBase partition orbit))=orbitLabels.forward orbit at member
  exact finite_orbit_position_representation (quotientListing target (relabelEquivariantSetPartition labels first second commutes partition).val)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition)) _ _ member

noncomputable def electionRelabeledPartitionReturnLabels (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (orbit : StrongSetBlockOrbit partition) :
    LabelIso (PartitionBlock (relabelEquivariantSetPartition labels first second commutes partition).val
      (strongSetOrbitBase (relabelEquivariantSetPartition labels first second commutes partition)
        ((electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit)))
      (PartitionBlock partition.val (strongSetOrbitBase partition orbit)) :=
  let position := election_relabeled_partition_orbit_ENTIRE_base_position target labels first second commutes partition orbit
  (strongSetOrbitChart target (relabelEquivariantSetPartition labels first second commutes partition) _
    (Classical.choose position)).trans
    ((fiberEqualityLabels (PartitionBlock (relabelEquivariantSetPartition labels first second commutes partition).val)
      (Classical.choose_spec position)).trans (unrootedBlockLabels labels partition.val (strongSetOrbitBase partition orbit)).symm)

theorem election_relabeled_partition_return_ENTIRE_physical_value (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (orbit : StrongSetBlockOrbit partition)
    (v : PartitionBlock (relabelEquivariantSetPartition labels first second commutes partition).val
      (strongSetOrbitBase (relabelEquivariantSetPartition labels first second commutes partition)
        ((electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit))) :
    labels.forward ((electionRelabeledPartitionReturnLabels target labels first second commutes partition orbit).forward v).val =
      (second.power (Classical.choose
        (election_relabeled_partition_orbit_ENTIRE_base_position target labels first second commutes partition orbit)).val).forward v.val := by
  unfold electionRelabeledPartitionReturnLabels
  change labels.forward (labels.backward (((fiberEqualityLabels _ _).forward
    ((strongSetOrbitChart target _ _ _).forward v)).val)) = _
  rw [labels.right_inverse]
  exact (predicate_fiber_equality_value (fun v C => Quotient.mk (relabelSetoid labels partition.val) v=C) _ _).trans
    (strong_set_orbit_chart_value target _ _ _ v)

theorem election_conjugacy_ENTIRE_original_vertex_power (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) (n : Nat) (v : V) :
    labels.forward ((first.power n).forward v)=(second.power n).forward (labels.forward v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply,label_power_succ_apply,commutes,ih]

/-- Actual original full-return permutations are conjugate even when
canonical component bases differ. No base alignment is assumed. -/
theorem election_relabeled_partition_return_ENTIRE_commutes (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (orbit : StrongSetBlockOrbit partition)
    (v : PartitionBlock (relabelEquivariantSetPartition labels first second commutes partition).val
      (strongSetOrbitBase (relabelEquivariantSetPartition labels first second commutes partition)
        ((electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit))) :
    (electionRelabeledPartitionReturnLabels target labels first second commutes partition orbit).forward
      ((strongSetOrbitReturn target (relabelEquivariantSetPartition labels first second commutes partition)
        ((electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit)).forward v) =
      (strongSetOrbitReturn source partition orbit).forward
        ((electionRelabeledPartitionReturnLabels target labels first second commutes partition orbit).forward v) := by
  apply Subtype.ext
  apply label_iso_injective labels
  rw [election_relabeled_partition_return_ENTIRE_physical_value,strong_set_orbit_return_value]
  have returned := congrArg labels.forward (strong_set_orbit_return_value source partition orbit
    ((electionRelabeledPartitionReturnLabels target labels first second commutes partition orbit).forward v))
  rw [election_conjugacy_ENTIRE_original_vertex_power labels first second commutes,
    election_relabeled_partition_return_ENTIRE_physical_value,
    election_relabeled_partition_orbit_ENTIRE_period source target labels first second commutes partition orbit] at returned
  rw [returned]
  exact (label_power_add_apply second _ _ v.val).symm.trans
    ((congrArg (fun n => (second.power n).forward v.val) (Nat.add_comm _ _)).trans
      (label_power_add_apply second _ _ v.val))

/-- BOTH actual original return masses survive physical relabeling:
all-root-valid unpointed strong graphs and ordinary pointed valid graphs. -/
theorem election_relabeled_partition_return_ENTIRE_original_masses (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (orbit : StrongSetBlockOrbit partition) :
    let transported := relabelEquivariantSetPartition labels first second commutes partition
    let image := (electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit
    let sourceVertices := partitionBlockListing source partition.val (strongSetOrbitBase partition orbit)
    let targetVertices := partitionBlockListing target transported.val (strongSetOrbitBase transported image)
    actualAllValidStrongFixedNumber sourceVertices (strongSetOrbitReturn source partition orbit) =
      actualAllValidStrongFixedNumber targetVertices (strongSetOrbitReturn target transported image) ∧
    finiteCardinality ⟨pointedEquivariantRegionListing sourceVertices (strongSetOrbitReturn source partition orbit)⟩ =
      finiteCardinality ⟨pointedEquivariantRegionListing targetVertices (strongSetOrbitReturn target transported image)⟩ := by
  let fiberLabels := electionRelabeledPartitionReturnLabels target labels first second commutes partition orbit
  let fiberCommutes := election_relabeled_partition_return_ENTIRE_commutes source target labels first second commutes partition orbit
  exact ⟨(actual_all_valid_strong_fixed_number_ENTIRE_relabel _ _ fiberLabels _ _ fiberCommutes).symm,
    (pointed_equivariant_region_count_relabel fiberLabels
      (partitionBlockListing target (relabelEquivariantSetPartition labels first second commutes partition).val
        (strongSetOrbitBase (relabelEquivariantSetPartition labels first second commutes partition)
          ((electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit)))
      (partitionBlockListing source partition.val (strongSetOrbitBase partition orbit)) _ _ fiberCommutes).symm⟩

/-- Constant-color signed ORIGINAL partition content is invariant under
the full physical vertex conjugacy, with all component orbits retained. -/
theorem election_partition_ENTIRE_constant_color_content_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (color : Prop) :
    electionActualReturnOrbitContentProduct source partition (fun _ => color) =
      electionActualReturnOrbitContentProduct target (relabelEquivariantSetPartition labels first second commutes partition) (fun _ => color) := by
  unfold electionActualReturnOrbitContentProduct
  apply weighted_product_relabel_integer (equivariantPartitionBlockOrbitListing source partition)
    (equivariantPartitionBlockOrbitListing target (relabelEquivariantSetPartition labels first second commutes partition))
    (electionRelabeledPartitionOrbitLabels labels first second commutes partition)
  intro orbit
  have masses := election_relabeled_partition_return_ENTIRE_original_masses source target labels first second commutes partition orbit
  by_cases marked : color
  · simp only [ite_eq_left marked]
    rw [masses.1,masses.2]
  · simp only [ite_eq_right marked]
    rw [masses.2]

/-- Full original signed marked stock, not only its local factors, is
constant on conjugate complete physical vertex actions. -/
theorem election_marked_stock_ENTIRE_original_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    electionMarkedPartitionContentNumber source first = electionMarkedPartitionContentNumber target second :=
  weighted_sum_relabel_integer (equivariantSetPartitionListing source first) (equivariantSetPartitionListing target second)
    (equivariantPartitionRelabelLabels labels first second commutes)
    (fun partition => electionActualReturnOrbitContentProduct source partition (fun _ => True))
    (fun partition => electionActualReturnOrbitContentProduct target partition (fun _ => True))
    (fun partition => election_partition_ENTIRE_constant_color_content_relabel source target labels first second commutes partition True)

/-- The complete actual cross factor is preserved by a vertex conjugacy
carrying the selected whole source cycles to the selected target cycles. -/
theorem election_source_cross_ENTIRE_inventory_factor_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (sourceSelection : InvariantPredicate first) (targetSelection : InvariantPredicate second)
    (compatible : ∀ v,sourceSelection.val v ↔ targetSelection.val (labels.forward v)) (inventory : Nat → Nat) :
    electionSourceCrossInventoryFactor source first sourceSelection inventory =
      electionSourceCrossInventoryFactor target second targetSelection inventory := by
  let selectedLabels := restrictedLabelIso labels sourceSelection.val targetSelection.val compatible
  have selectedSize := bijection_listing_length (subtypeListing source sourceSelection.val)
    (subtypeListing target targetSelection.val) selectedLabels.forward selectedLabels.backward
    selectedLabels.left_inverse selectedLabels.right_inverse
  have complementCompatible : ∀ v,¬ sourceSelection.val v ↔ ¬ targetSelection.val (labels.forward v) :=
    fun v => ⟨fun missing member => missing ((compatible v).mpr member),
      fun missing member => missing ((compatible v).mp member)⟩
  let complementLabels := restrictedLabelIso labels (fun v => ¬ sourceSelection.val v)
    (fun v => ¬ targetSelection.val v) complementCompatible
  have complementSize := bijection_listing_length (subtypeListing source (fun v => ¬ sourceSelection.val v))
    (subtypeListing target (fun v => ¬ targetSelection.val v)) complementLabels.forward complementLabels.backward
    complementLabels.left_inverse complementLabels.right_inverse
  have inputInventory := permutation_orbit_inventory_relabel (subtypeListing source sourceSelection.val)
    (subtypeListing target targetSelection.val) selectedLabels
    (invariantSubsetPermutation first sourceSelection) (invariantSubsetPermutation second targetSelection)
    (restricted_equivariant_selection_labels_commute labels first second commutes sourceSelection targetSelection compatible)
  unfold electionSourceCrossInventoryFactor
  rw [selectedSize,complementSize,inputInventory]

/-- The FULL actual marked/D stock and cross factor are constant under
physical relabeling of the original selected support. The independent
remaining inventory support itself is transported by BOTH maps. -/
theorem election_unmarked_D_ENTIRE_original_support_convolution_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (sourceSelection : InvariantPredicate first) (targetSelection : InvariantPredicate second)
    (compatible : ∀ v,sourceSelection.val v ↔ targetSelection.val (labels.forward v)) :
    electionUnmarkedDInventoryConvolution source first sourceSelection =
      electionUnmarkedDInventoryConvolution target second targetSelection := by
  let selectedLabels := restrictedLabelIso labels sourceSelection.val targetSelection.val compatible
  have selectedCommutes := restricted_equivariant_selection_labels_commute labels first second commutes
    sourceSelection targetSelection compatible
  have markedStock := election_marked_stock_ENTIRE_original_relabel (subtypeListing source sourceSelection.val)
    (subtypeListing target targetSelection.val) selectedLabels
    (invariantSubsetPermutation first sourceSelection) (invariantSubsetPermutation second targetSelection) selectedCommutes
  have complementCompatible : ∀ v,¬ sourceSelection.val v ↔ ¬ targetSelection.val (labels.forward v) :=
    fun v => ⟨fun missing member => missing ((compatible v).mpr member),
      fun missing member => missing ((compatible v).mp member)⟩
  let complementLabels := restrictedLabelIso labels (fun v => ¬ sourceSelection.val v)
    (fun v => ¬ targetSelection.val v) complementCompatible
  have complementCommutes := restricted_equivariant_selection_labels_commute labels first second commutes
    (complementInvariantPredicate first sourceSelection) (complementInvariantPredicate second targetSelection) complementCompatible
  let sourceRight := subtypeListing source (fun v => ¬ sourceSelection.val v)
  let targetRight := subtypeListing target (fun v => ¬ targetSelection.val v)
  let sourcePermutation := invariantSubsetPermutation first (complementInvariantPredicate first sourceSelection)
  let targetPermutation := invariantSubsetPermutation second (complementInvariantPredicate second targetSelection)
  let inventoryLabels := equivariantInventorySupportRelabelLabels sourceRight targetRight complementLabels
    sourcePermutation targetPermutation complementCommutes
  unfold electionUnmarkedDInventoryConvolution
  rw [markedStock]
  apply congrArg (fun n : Int => electionMarkedPartitionContentNumber (subtypeListing target targetSelection.val)
    (invariantSubsetPermutation second targetSelection)*n)
  apply weighted_sum_relabel_integer (equivariantPartitionInventorySupportListing sourceRight sourcePermutation)
    (equivariantPartitionInventorySupportListing targetRight targetPermutation) inventoryLabels
  intro inventory
  have value := equivariant_inventory_support_relabel_value sourceRight targetRight complementLabels
    sourcePermutation targetPermutation complementCommutes inventory
  rw [value,equivariant_acyclic_inventory_number_relabel sourceRight targetRight complementLabels
    sourcePermutation targetPermutation complementCommutes inventory.val,
    election_source_cross_ENTIRE_inventory_factor_relabel source target labels first second commutes
      sourceSelection targetSelection compatible inventory.val]

/-- Equal complete source-cycle histograms are realized by an ACTUAL
permutation conjugacy, so the entire original graph convolution has
constant weight on each histogram fiber. -/
theorem election_unmarked_D_ENTIRE_original_support_histogram {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j)
    (first second : InvariantPredicate permutation)
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) :
    electionUnmarkedDInventoryConvolution vertices permutation first =
      electionUnmarkedDInventoryConvolution vertices permutation second :=
  election_unmarked_D_ENTIRE_original_support_convolution_relabel vertices vertices
    (cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same)
    permutation permutation
    (cycle_histogram_selection_conjugacy_commutes cycles permutation sizes positive atlas tag respects first second same)
    first second (fun v =>
      (cycle_histogram_selection_conjugacy_selected cycles permutation sizes positive atlas tag respects first second same v).symm)

noncomputable def electionEveryCycleHistogramValue {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) : FiberSelectionVector cycles tag → Int :=
  fiberConstantIntegerValue (fiberSelectionVector cycles tag) (fun selected =>
    electionUnmarkedDInventoryConvolution vertices permutation
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected))

theorem election_every_cycle_histogram_ENTIRE_actual_weight_constant {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j)
    (first second : I → Prop) (same : fiberSelectionVector cycles tag first=fiberSelectionVector cycles tag second) :
    electionUnmarkedDInventoryConvolution vertices permutation
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward first) =
      electionUnmarkedDInventoryConvolution vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward second) := by
  apply election_unmarked_D_ENTIRE_original_support_histogram vertices cycles permutation sizes positive atlas tag respects
  unfold cycleSelectionHistogram
  rw [(cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse first,
    (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse second]
  exact same

theorem election_every_cycle_histogram_ENTIRE_actual_value_at {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (selected : I → Prop) :
    electionEveryCycleHistogramValue vertices cycles permutation sizes positive atlas tag
        (fiberSelectionVector cycles tag selected) =
      electionUnmarkedDInventoryConvolution vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) :=
  fiber_constant_integer_value_at _ _
    (election_every_cycle_histogram_ENTIRE_actual_weight_constant vertices cycles permutation sizes positive atlas tag respects) selected

/-- ENTIRE ORIGINAL fixed every-election graph count grouped by all
complete input-cycle selection histograms. Repeated cycle classes have
the exact binomial multiplicity, justified by actual conjugacy transport
of the full signed stock/D/cross factor, including empty supports. -/
theorem actual_fixed_election_ENTIRE_original_graph_cycle_histogram_formula {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (classes : FiniteListing C)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j,tag i=tag j → sizes i=sizes j) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((fiberSelectionVectorListing cycles classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c => (Binomial (tagFiberListing cycles tag c).elements.length (counts c).val : Int))).prod *
          electionEveryCycleHistogramValue vertices cycles permutation sizes positive atlas tag counts)).sum := by
  let labels := cycleAtlasInvariantSelectionLabels permutation sizes positive atlas
  have transported := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (predicateListing cycles.elements cycles.complete) labels
    (fun selected => electionUnmarkedDInventoryConvolution vertices permutation selected)
    (fun selected => electionUnmarkedDInventoryConvolution vertices permutation (labels.backward selected))
    (fun selected => congrArg (fun s => electionUnmarkedDInventoryConvolution vertices permutation s) (labels.left_inverse selected).symm)
  have values : ((predicateListing cycles.elements cycles.complete).elements.map (fun selected =>
      electionUnmarkedDInventoryConvolution vertices permutation (labels.backward selected))).sum =
    ((predicateListing cycles.elements cycles.complete).elements.map (fun selected =>
      electionEveryCycleHistogramValue vertices cycles permutation sizes positive atlas tag (fiberSelectionVector cycles tag selected))).sum :=
    congrArg List.sum (List.map_congr_left (fun selected _ =>
      (election_every_cycle_histogram_ENTIRE_actual_value_at vertices cycles permutation sizes positive atlas tag respects selected).symm))
  exact (actual_fixed_election_ENTIRE_original_graph_unmarked_D_inventory_formula vertices permutation).trans
    (transported.trans (values.trans (subset_fiber_binomial_grouping cycles classes tag
      (electionEveryCycleHistogramValue vertices cycles permutation sizes positive atlas tag))))

/-- Equal original cycle LENGTHS may be grouped, with all actual graph
fibers, marked signs, remaining D stocks and complete gcd powers retained. -/
theorem actual_fixed_election_ENTIRE_original_graph_cycle_length_histogram_formula {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((fiberSelectionVectorListing cycles (cycleLengthClassListing cycles sizes) (cycleLengthTag sizes)).elements.map (fun counts =>
        ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
          (Binomial (tagFiberListing cycles (cycleLengthTag sizes) c).elements.length (counts c).val : Int))).prod *
          electionEveryCycleHistogramValue vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) counts)).sum :=
  actual_fixed_election_ENTIRE_original_graph_cycle_histogram_formula vertices cycles (cycleLengthClassListing cycles sizes)
    permutation sizes positive atlas (cycleLengthTag sizes) (cycle_length_tag_respects sizes)

end ReducibleFlow.Formal

/-! FR732: ENTIRE original signed marked-stock anchored cycle-length histogram recurrence, exact original phase rows and physical anchor conjugacy, with all repeated-cycle binomial multiplicities. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w z
variable {V W : Type u}
open Classical

/-- BOTH original exact-period partition maps preserve the actual
signed marked content, including the transported physical anchor. -/
theorem election_exact_marked_orbit_ENTIRE_original_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) (length : Nat) (anchor : V) :
    electionExactMarkedOrbitContent source first length anchor =
      electionExactMarkedOrbitContent target second length (labels.forward anchor) :=
  weighted_sum_relabel_integer (exactSingleBlockOrbitListing source first length anchor)
    (exactSingleBlockOrbitListing target second length (labels.forward anchor))
    (exactSingleBlockOrbitRelabelLabels labels first second commutes length anchor)
    (fun partition => electionActualReturnOrbitContentProduct source partition.val (fun _ => True))
    (fun partition => electionActualReturnOrbitContentProduct target partition.val (fun _ => True))
    (fun partition => election_partition_ENTIRE_constant_color_content_relabel source target labels first second commutes partition.val True)

noncomputable def electionMarkedAnchorPeriodCoefficient (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (length : Nat) : Int :=
  electionExactMarkedOrbitContent (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) length ⟨anchor,selected.property⟩ *
  electionMarkedPartitionContentNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))

noncomputable def electionMarkedAnchorCoefficient (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) : Int :=
  IntPrefixSum (subtypeListing vertices selected.val.val).elements.length
    (electionMarkedAnchorPeriodCoefficient vertices permutation anchor selected)

/-- Actual complete phase coefficients, rather than an assumed numeric
species, supply the whole original marked anchor row. -/
theorem election_marked_anchor_coefficient_ENTIRE_original_complete_phase_value {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) :
    electionMarkedAnchorCoefficient vertices permutation anchor selected =
      IntPrefixSum (subtypeListing vertices selected.val.val).elements.length (fun length =>
        electionSelectedMarkedCycleContent cycles permutation sizes positive atlas anchor selected length *
          electionMarkedPartitionContentNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))) := by
  unfold electionMarkedAnchorCoefficient IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact congrArg (fun n : Int => n * electionMarkedPartitionContentNumber
    (subtypeListing vertices (fun v => ¬ selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))
    (election_selected_marked_orbit_ENTIRE_original_cycle_content_total vertices cycles permutation sizes positive atlas anchor selected length.val)

/-- Full original signed marked stock equals its complete anchor row
sum. All physical periods/supports are retained. -/
theorem election_marked_stock_ENTIRE_original_anchor_coefficient_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    electionMarkedPartitionContentNumber vertices permutation =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (electionMarkedAnchorCoefficient vertices permutation anchor)).sum :=
  election_marked_stock_ENTIRE_original_anchor_period_recurrence vertices permutation anchor

/-- Full selected exact-period marked stock transport retains the
original physical anchor through BOTH restricted vertex maps. -/
theorem election_selected_exact_marked_orbit_ENTIRE_anchor_relabel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (labels : LabelIso V V)
    (commutes : ∀ v,labels.forward (permutation.forward v)=permutation.forward (labels.forward v))
    (anchor : V) (fixed : labels.forward anchor=anchor) (first second : AnchoredInvariantSelection permutation anchor)
    (compatible : ∀ v,second.val.val (labels.forward v) ↔ first.val.val v) (length : Nat) :
    electionExactMarkedOrbitContent (subtypeListing vertices first.val.val)
      (invariantSubsetPermutation permutation first.val) length ⟨anchor,first.property⟩ =
    electionExactMarkedOrbitContent (subtypeListing vertices second.val.val)
      (invariantSubsetPermutation permutation second.val) length ⟨anchor,second.property⟩ := by
  let selectedLabels := restrictedLabelIso labels first.val.val second.val.val (fun v => (compatible v).symm)
  have anchorSame : selectedLabels.forward ⟨anchor,first.property⟩=⟨anchor,second.property⟩ := Subtype.ext fixed
  have selectedCommutes := restricted_invariant_labels_commute labels permutation commutes first.val second.val
    (fun v => (compatible v).symm)
  exact (election_exact_marked_orbit_ENTIRE_original_relabel (subtypeListing vertices first.val.val)
    (subtypeListing vertices second.val.val) selectedLabels (invariantSubsetPermutation permutation first.val)
    (invariantSubsetPermutation permutation second.val) selectedCommutes length ⟨anchor,first.property⟩).trans
      (congrArg (electionExactMarkedOrbitContent (subtypeListing vertices second.val.val)
        (invariantSubsetPermutation permutation second.val) length) anchorSame)

/-- Actual vertex conjugacy fixing the anchor preserves the entire
original selected exact-period signed fiber and recursive complement stock. -/
theorem election_marked_anchor_period_coefficient_ENTIRE_original_relabel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (labels : LabelIso V V)
    (commutes : ∀ v,labels.forward (permutation.forward v)=permutation.forward (labels.forward v))
    (anchor : V) (fixed : labels.forward anchor=anchor) (first second : AnchoredInvariantSelection permutation anchor)
    (compatible : ∀ v,second.val.val (labels.forward v) ↔ first.val.val v) (length : Nat) :
    electionMarkedAnchorPeriodCoefficient vertices permutation anchor first length =
      electionMarkedAnchorPeriodCoefficient vertices permutation anchor second length := by
  have left := election_selected_exact_marked_orbit_ENTIRE_anchor_relabel vertices permutation labels commutes
    anchor fixed first second compatible length
  have complementCompatible : ∀ v,¬ first.val.val v ↔ ¬ second.val.val (labels.forward v) :=
    fun v => ⟨fun missing member => missing ((compatible v).mp member),
      fun missing member => missing ((compatible v).mpr member)⟩
  let complementLabels := restrictedLabelIso labels (fun v => ¬ first.val.val v)
    (fun v => ¬ second.val.val v) complementCompatible
  have right := election_marked_stock_ENTIRE_original_relabel (subtypeListing vertices (fun v => ¬ first.val.val v))
    (subtypeListing vertices (fun v => ¬ second.val.val v)) complementLabels
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation first.val))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation second.val))
    (restricted_invariant_labels_commute labels permutation commutes
      (complementInvariantPredicate permutation first.val) (complementInvariantPredicate permutation second.val) complementCompatible)
  unfold electionMarkedAnchorPeriodCoefficient
  exact (congrArg (fun n : Int => n * electionMarkedPartitionContentNumber
    (subtypeListing vertices (fun v => ¬ first.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation first.val))) left).trans
    (congrArg (fun n : Int => electionExactMarkedOrbitContent (subtypeListing vertices second.val.val)
      (invariantSubsetPermutation permutation second.val) length ⟨anchor,second.property⟩ * n) right)

/-- BOTH physical support populations have equal sizes under conjugacy,
so the complete bounded period row and its signed content are preserved. -/
theorem election_marked_anchor_coefficient_ENTIRE_original_relabel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (labels : LabelIso V V)
    (commutes : ∀ v,labels.forward (permutation.forward v)=permutation.forward (labels.forward v))
    (anchor : V) (fixed : labels.forward anchor=anchor) (first second : AnchoredInvariantSelection permutation anchor)
    (compatible : ∀ v,second.val.val (labels.forward v) ↔ first.val.val v) :
    electionMarkedAnchorCoefficient vertices permutation anchor first =
      electionMarkedAnchorCoefficient vertices permutation anchor second := by
  let selectedLabels := restrictedLabelIso labels first.val.val second.val.val (fun v => (compatible v).symm)
  have size := bijection_listing_length (subtypeListing vertices first.val.val) (subtypeListing vertices second.val.val)
    selectedLabels.forward selectedLabels.backward selectedLabels.left_inverse selectedLabels.right_inverse
  have weights : electionMarkedAnchorPeriodCoefficient vertices permutation anchor first =
      electionMarkedAnchorPeriodCoefficient vertices permutation anchor second := by
    funext length
    exact election_marked_anchor_period_coefficient_ENTIRE_original_relabel vertices permutation labels commutes
      anchor fixed first second compatible length
  unfold electionMarkedAnchorCoefficient
  rw [size,weights]

/-- Equal anchored histograms of complete original input cycles have
identical full marked rows, proved by a physical conjugacy fixing the
anchor vertex and retaining its entire component orbit. -/
theorem election_marked_anchor_coefficient_ENTIRE_original_histogram {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V)
    (first second : AnchoredInvariantSelection permutation anchor)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first) =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second)) :
    electionMarkedAnchorCoefficient vertices permutation anchor first =
      electionMarkedAnchorCoefficient vertices permutation anchor second :=
  election_marked_anchor_coefficient_ENTIRE_original_relabel vertices permutation
    (anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same)
    (anchored_cycle_histogram_conjugacy_commutes cycles permutation sizes positive atlas tag respects anchor first second same)
    anchor (anchored_cycle_histogram_conjugacy_fixes cycles permutation sizes positive atlas tag respects anchor first second same)
    first second (anchored_cycle_histogram_conjugacy_selected cycles permutation sizes positive atlas tag respects anchor first second same)

noncomputable def electionMarkedAnchorHistogramValue {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (anchor : V) :
    FiberSelectionVector (remainingCycleListing cycles (atlas.labels.forward anchor).fst) (fun i => tag i.val) → Int :=
  fiberConstantIntegerValue (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag)
    (fun selected => electionMarkedAnchorCoefficient vertices permutation anchor
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected))

theorem election_marked_anchor_histogram_ENTIRE_actual_weight_constant {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V)
    (first second : UnrootedAnchorBlock I (atlas.labels.forward anchor).fst)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag first =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag second) :
    electionMarkedAnchorCoefficient vertices permutation anchor
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward first) =
      electionMarkedAnchorCoefficient vertices permutation anchor
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward second) := by
  apply election_marked_anchor_coefficient_ENTIRE_original_histogram vertices cycles permutation sizes positive atlas tag respects anchor
  rw [(cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).right_inverse first,
    (cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).right_inverse second]
  exact same

/-- The chosen histogram value is PROVED to equal every original
physical support coefficient in its fiber; it is not an assumed grammar. -/
theorem election_marked_anchor_histogram_ENTIRE_actual_value_at {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V)
    (selected : UnrootedAnchorBlock I (atlas.labels.forward anchor).fst) :
    electionMarkedAnchorHistogramValue vertices cycles permutation sizes positive atlas tag anchor
        (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag selected) =
      electionMarkedAnchorCoefficient vertices permutation anchor
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected) :=
  fiber_constant_integer_value_at _ _
    (election_marked_anchor_histogram_ENTIRE_actual_weight_constant vertices cycles permutation sizes positive atlas tag respects anchor) selected

/-- ENTIRE ORIGINAL signed marked stock recurrence grouped by complete
anchored input-cycle histograms. The one distinguished cycle is removed
once; every remaining equal-length choice has its exact binomial factor.
Each row is the proved complete phase recurrence on smaller physical stocks. -/
theorem election_marked_stock_ENTIRE_original_anchor_cycle_histogram_recurrence {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (classes : FiniteListing C)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V) :
    electionMarkedPartitionContentNumber vertices permutation =
      ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst) classes
        (fun i => tag i.val)).elements.map (fun counts =>
          (classes.elements.map (fun c =>
            (Binomial (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
              (fun i => tag i.val) c).elements.length (counts c).val : Int))).prod *
            electionMarkedAnchorHistogramValue vertices cycles permutation sizes positive atlas tag anchor counts)).sum := by
  let labels := cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor
  have values : ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
      (electionMarkedAnchorCoefficient vertices permutation anchor)).sum =
    ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
      electionMarkedAnchorHistogramValue vertices cycles permutation sizes positive atlas tag anchor
        (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag (labels.forward selected)))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have original := election_marked_anchor_histogram_ENTIRE_actual_value_at vertices cycles permutation sizes positive atlas tag respects
      anchor (labels.forward selected)
    rw [labels.left_inverse] at original
    exact original.symm
  exact (election_marked_stock_ENTIRE_original_anchor_coefficient_sum vertices permutation anchor).trans
    (values.trans (cycle_atlas_anchored_histogram_integer_sum vertices cycles classes permutation sizes positive atlas anchor tag
      (electionMarkedAnchorHistogramValue vertices cycles permutation sizes positive atlas tag anchor)))

/-- Full original signed marked stock on actual cycle-LENGTH histograms,
with exact remaining-cycle multiplicities, original phase contents and
strictly smaller complement stocks; no fixed-header premise. -/
theorem election_marked_stock_ENTIRE_original_anchor_cycle_length_histogram_recurrence {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V) :
    electionMarkedPartitionContentNumber vertices permutation =
      ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
        (cycleLengthClassListing cycles sizes) (fun i => cycleLengthTag sizes i.val)).elements.map (fun counts =>
          ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
            (Binomial (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
              (fun i => cycleLengthTag sizes i.val) c).elements.length (counts c).val : Int))).prod *
            electionMarkedAnchorHistogramValue vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) anchor counts)).sum :=
  election_marked_stock_ENTIRE_original_anchor_cycle_histogram_recurrence vertices cycles (cycleLengthClassListing cycles sizes)
    permutation sizes positive atlas (cycleLengthTag sizes) (cycle_length_tag_respects sizes) anchor

end ReducibleFlow.Formal

/-! FR733: Actual MIXED signed source graph/header stock, literal empty -1 dictionary, full exact-period ordinary/marked phase key interfaces and general original parent key/sign update laws. Global colored anchor recursion remains open. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

/-- All whole ORIGINAL physical component orbits independently choose
the ordinary or marked source color. -/
noncomputable def electionSourceOrbitColorListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (StrongSetBlockOrbit partition → Bool) :=
  generalPiListing (equivariantPartitionBlockOrbitListing vertices partition) (fun _ => boolListing)

/-- Exactly the future-relevant unmarked header-cycle inventory. Marked
orbits contribute no stored header; ordinary ones contribute their full
ACTUAL physical period, not their return-vertex cycle type. -/
noncomputable def electionMixedSourceUnmarkedInventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (colors : StrongSetBlockOrbit partition → Bool) : Nat → Nat :=
  fun length => ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
    if colors orbit=true then 0 else if StrongSetBlockCyclePeriod vertices partition orbit=length then 1 else 0)).sum

/-- Literal source-block sign: one minus for every original component
orbit and an additional initial minus. Thus the empty source stock is -1. -/
noncomputable def electionMixedSignedPartitionContent (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (inventory : Nat → Nat) : Int :=
  -AlternatingSign (equivariantPartitionBlockOrbitListing vertices partition).elements.length *
    ((electionSourceOrbitColorListing vertices partition).elements.map (fun colors =>
      if electionMixedSourceUnmarkedInventory vertices partition colors=inventory then
        electionActualReturnOrbitContentProduct vertices partition (fun orbit => colors orbit=true) else 0)).sum

/-- Entire mixed source stock on ALL original physical partitions and
whole-orbit colorings. It retains precisely the source program's signed
unmarked inventory; this is distinct from the all-marked stock. -/
noncomputable def electionMixedSignedSourceContent (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) : Int :=
  ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
    electionMixedSignedPartitionContent vertices partition inventory)).sum

/-- Full source-cell signed weight is derived from actual original
strong graphs, all-root-valid marked corrections and actual covariant
ordinary header families, rather than supplied as a color-product grammar. -/
theorem election_mixed_source_partition_ENTIRE_original_graph_header_fibers (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (inventory : Nat → Nat) :
    electionMixedSignedPartitionContent vertices partition inventory =
      -AlternatingSign (equivariantPartitionBlockOrbitListing vertices partition).elements.length *
        ((electionSourceOrbitColorListing vertices partition).elements.map (fun colors =>
          ((strongSetAtomSectionListing vertices partition false).elements.map (fun regions =>
            if electionMixedSourceUnmarkedInventory vertices partition colors=inventory then
              electionIndependentMarkedReturnProduct vertices partition regions (fun orbit => colors orbit=true) *
                (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions
                  (electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true))⟩ : Int)
            else 0)).sum)).sum := by
  unfold electionMixedSignedPartitionContent
  apply congrArg (fun n : Int => -AlternatingSign
    (equivariantPartitionBlockOrbitListing vertices partition).elements.length * n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro colors _
  by_cases same : electionMixedSourceUnmarkedInventory vertices partition colors=inventory
  · simp only [ite_eq_left same]
    exact (fixed_election_partition_ENTIRE_original_strong_region_orbit_content vertices partition
      (fun orbit => colors orbit=true)).symm
  · simp only [ite_eq_right same]
    exact (sum_map_zero_integer (strongSetAtomSectionListing vertices partition false).elements).symm

/-- A physical single component orbit admits exactly the TWO native
color/key branches: ordinary stores its actual header period, marked
stores the empty inventory. The actual original graph masses are retained. -/
theorem election_mixed_source_ENTIRE_single_orbit_two_key_branches (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (anchor : V)
    (single : PartitionSingleBlockOrbit partition anchor) (inventory : Nat → Nat) :
    let orbit := permutationOrbitOf (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor)
    electionMixedSignedPartitionContent vertices partition inventory =
      (if singletonOrbitInventory (StrongSetBlockCyclePeriod vertices partition orbit)=inventory then
        electionActualReturnOrbitContentProduct vertices partition (fun _ => False) else 0) +
      (if (fun _ => 0)=inventory then
        electionActualReturnOrbitContentProduct vertices partition (fun _ => True) else 0) := by
  let orbit := permutationOrbitOf (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor)
  have unique (other : StrongSetBlockOrbit partition) : other=orbit := by
    induction other using Quotient.inductionOn with
    | h C => exact (permutation_orbit_eq_iff.mpr (single C)).symm
  have one := finite_listing_unique (equivariantPartitionBlockOrbitListing vertices partition) orbit unique
  let labels : LabelIso (StrongSetBlockOrbit partition → Bool) Bool := {
    forward colors := colors orbit
    backward color := fun _ => color
    left_inverse colors := funext (fun other => congrArg colors (unique other).symm)
    right_inverse _ := rfl }
  let weight := fun colors : StrongSetBlockOrbit partition → Bool =>
    if electionMixedSourceUnmarkedInventory vertices partition colors=inventory then
      electionActualReturnOrbitContentProduct vertices partition (fun O => colors O=true) else 0
  have colors := weighted_sum_relabel_integer (electionSourceOrbitColorListing vertices partition) boolListing labels
    weight (fun color => weight (labels.backward color))
    (fun colors => congrArg weight (labels.left_inverse colors).symm)
  have ordinaryKey : electionMixedSourceUnmarkedInventory vertices partition (fun _ => false)=
      singletonOrbitInventory (StrongSetBlockCyclePeriod vertices partition orbit) := by
    funext length
    simp [electionMixedSourceUnmarkedInventory,one,singletonOrbitInventory]
  have markedKey : electionMixedSourceUnmarkedInventory vertices partition (fun _ => true)=(fun _ => 0) := by
    funext length
    simp [electionMixedSourceUnmarkedInventory,one]
  have ordinaryMarks : (fun _ : StrongSetBlockOrbit partition => false=true)=(fun _ => False) := by
    funext O
    exact propext (by simp)
  have markedMarks : (fun _ : StrongSetBlockOrbit partition => true=true)=(fun _ => True) := by
    funext O
    exact propext (by simp)
  unfold electionMixedSignedPartitionContent
  rw [colors]
  change -AlternatingSign (equivariantPartitionBlockOrbitListing vertices partition).elements.length *
    ((boolListing.elements.map (fun color => weight (fun _ => color))).sum) = _
  rw [one]
  simp only [List.length_cons,List.length_nil,alternating_sign_succ,alternating_sign_zero,Int.neg_neg,Int.one_mul,
    boolListing,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  dsimp only [weight]
  rw [ordinaryKey,markedKey,ordinaryMarks,markedMarks]

/-- The canonical physical block-cycle period is the original exact
period even when its canonical base differs from the anchor block. -/
theorem election_exact_single_orbit_ENTIRE_actual_period (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V)
    (partition : ExactSingleBlockOrbitPartition permutation length anchor) :
    StrongSetBlockCyclePeriod vertices partition.val
      (permutationOrbitOf (equivariantPartitionBlockPermutation partition.val) (Quotient.mk partition.val.val anchor))=length+1 := by
  let orbit := permutationOrbitOf (equivariantPartitionBlockPermutation partition.val) (Quotient.mk partition.val.val anchor)
  have same := same_permutation_orbit_symm (permutation_orbit_eq_iff.mp
    (permutation_orbit_representative_member (equivariantPartitionBlockPermutation partition.val) orbit))
  have exactReturn := (exact_period_constant_on_orbit (equivariantPartitionBlockPermutation partition.val)
    (Quotient.mk partition.val.val anchor) (strongSetOrbitBase partition.val orbit) (length+1) same).mp partition.property.2
  exact exact_permutation_period_unique (equivariantPartitionBlockPermutation partition.val)
    (strongSetOrbitBase partition.val orbit) _ _
    (finite_orbit_period_exact (quotientListing vertices partition.val.val)
      (equivariantPartitionBlockPermutation partition.val) orbit) exactReturn

/-- BOTH source key branches on every original exact-period physical
partition; no period alphabet is assumed from the desired source grammar. -/
theorem election_mixed_source_ENTIRE_exact_period_two_key_branches (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V)
    (partition : ExactSingleBlockOrbitPartition permutation length anchor) (inventory : Nat → Nat) :
    electionMixedSignedPartitionContent vertices partition.val inventory =
      (if singletonOrbitInventory (length+1)=inventory then
        electionActualReturnOrbitContentProduct vertices partition.val (fun _ => False) else 0) +
      (if (fun _ => 0)=inventory then
        electionActualReturnOrbitContentProduct vertices partition.val (fun _ => True) else 0) := by
  have branches := election_mixed_source_ENTIRE_single_orbit_two_key_branches vertices partition.val anchor partition.property.1 inventory
  dsimp only at branches
  rw [election_exact_single_orbit_ENTIRE_actual_period vertices permutation length anchor partition] at branches
  exact branches

/-- The original ordinary exact-period graph/header population joins the
existing ordinary evaluator for EVERY anchor. -/
theorem election_exact_ordinary_orbit_ENTIRE_existing_evaluator (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      electionActualReturnOrbitContentProduct vertices partition.val (fun _ => False))).sum =
        (ExactSingleOrbitDecoratedNumber vertices permutation length anchor : Int) := by
  have rows := congrArg List.sum (List.map_congr_left
    (l := (exactSingleBlockOrbitListing vertices permutation length anchor).elements)
    (fun partition _ => fixed_election_ordinary_regions_ENTIRE_actual_return_content_existing_B vertices partition.val))
  exact rows.trans ((sum_map_nat_cast _ _).trans (congrArg (fun n : Nat => (n : Int))
    (exact_single_orbit_decorated_number_sum vertices permutation length anchor).symm))

/-- The ENTIRE original physical exact-period source stock, including
BOTH key branches, has the actual ordinary evaluator and marked signed
orbit content as its precise coefficients. -/
theorem election_mixed_source_ENTIRE_exact_period_original_stock_keys (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) (inventory : Nat → Nat) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      electionMixedSignedPartitionContent vertices partition.val inventory)).sum =
      (if singletonOrbitInventory (length+1)=inventory then
        (ExactSingleOrbitDecoratedNumber vertices permutation length anchor : Int) else 0) +
      (if (fun _ => 0)=inventory then electionExactMarkedOrbitContent vertices permutation length anchor else 0) := by
  have rows := congrArg List.sum (List.map_congr_left
    (l := (exactSingleBlockOrbitListing vertices permutation length anchor).elements)
    (fun partition _ => election_mixed_source_ENTIRE_exact_period_two_key_branches vertices permutation length anchor partition inventory))
  refine rows.trans ((sum_map_add_integer _ _ _).trans ?_)
  have ordinary : ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      if singletonOrbitInventory (length+1)=inventory then
        electionActualReturnOrbitContentProduct vertices partition.val (fun _ => False) else 0)).sum =
      if singletonOrbitInventory (length+1)=inventory then (ExactSingleOrbitDecoratedNumber vertices permutation length anchor : Int) else 0 := by
    by_cases same : singletonOrbitInventory (length+1)=inventory
    · simp only [ite_eq_left same]
      exact election_exact_ordinary_orbit_ENTIRE_existing_evaluator vertices permutation length anchor
    · simp only [ite_eq_right same]
      exact sum_map_zero_integer _
  have marked : ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      if (fun _ => 0)=inventory then
        electionActualReturnOrbitContentProduct vertices partition.val (fun _ => True) else 0)).sum =
      if (fun _ => 0)=inventory then electionExactMarkedOrbitContent vertices permutation length anchor else 0 := by
    by_cases same : (fun _ : Nat => 0)=inventory
    · simp only [ite_eq_left same]
      rfl
    · simp only [ite_eq_right same]
      exact sum_map_zero_integer _
  exact (congrArg (fun n : Int => n + _) ordinary).trans (congrArg (fun n : Int => _ + n) marked)

/-- BOTH literal source keys carry the original all-order phase masses:
ordinary has one stored header cycle; marked has none. -/
theorem election_mixed_source_ENTIRE_original_phase_two_key_interface {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (anchor : V) (inventory : Nat → Nat) :
    ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition =>
      electionMixedSignedPartitionContent vertices partition.val inventory)).sum =
      (if singletonOrbitInventory (length+1)=inventory then
        (((length+1)^slots * finiteCardinality ⟨pointedEquivariantRegionListing
          (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ : Nat) : Int) else 0) +
      (if (fun _ => 0)=inventory then
        ((length+1)^slots : Nat) *
          ((actualAllValidStrongFixedNumber (returnCycleVertexListing sizes) (returnCyclePermutation sizes) : Int) -
            (finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes)⟩ : Int))
        else 0) := by
  rw [election_mixed_source_ENTIRE_exact_period_original_stock_keys,
    exact_single_orbit_number_normalized_formula vertices permutation length sizes atlas anchor,
    election_exact_marked_orbit_ENTIRE_original_phase_content vertices permutation length sizes atlas anchor]

/-- The actual mixed source dictionary has EXACT empty key value -1;
all other whole inventories have zero coefficient. This is the source
base, distinct from the all-marked partition stock's value +1. -/
theorem election_mixed_source_ENTIRE_original_empty_dictionary (vertices : FiniteListing V)
    (permutation : LabelIso V V) (empty : ∀ _v : V,False) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory = if (fun _ => 0)=inventory then -1 else 0 := by
  let partition : EquivariantSetPartition permutation :=
    ⟨⟨(fun _ _ => True),⟨fun _ => True.intro,fun _ => True.intro,fun _ _ => True.intro⟩⟩,fun _ _ => Iff.rfl⟩
  have unique (other : EquivariantSetPartition permutation) : other=partition :=
    Subtype.ext (setoid_relation_ext (fun a _ => False.elim (empty a)))
  have partitions := finite_listing_unique (equivariantSetPartitionListing vertices permutation) partition unique
  have noOrbit (orbit : StrongSetBlockOrbit partition) : False :=
    empty (setPartitionBlockRepresentative partition.val (strongSetOrbitBase partition orbit))
  have orbits : (equivariantPartitionBlockOrbitListing vertices partition).elements=[] := by
    cases same : (equivariantPartitionBlockOrbitListing vertices partition).elements with
    | nil => rfl
    | cons orbit tail => exact False.elim (noOrbit orbit)
  have colorsUnique (colors : StrongSetBlockOrbit partition → Bool) : colors=(fun _ => false) :=
    funext (fun orbit => False.elim (noOrbit orbit))
  have colors := finite_listing_unique (electionSourceOrbitColorListing vertices partition) (fun _ => false) colorsUnique
  have key : electionMixedSourceUnmarkedInventory vertices partition (fun _ => false)=(fun _ => 0) := by
    funext length
    simp [electionMixedSourceUnmarkedInventory,orbits]
  have content : electionActualReturnOrbitContentProduct vertices partition (fun _ => false=true)=1 := by
    unfold electionActualReturnOrbitContentProduct
    rw [orbits]
    rfl
  unfold electionMixedSignedSourceContent electionMixedSignedPartitionContent
  rw [partitions]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  rw [colors,orbits]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,List.length_nil,
    alternating_sign_zero,key,content]
  by_cases same : (fun _ : Nat => 0)=inventory <;> simp only [same,ite_true,ite_false,Int.mul_one,Int.mul_zero]

/-- For EVERY actual parent orbit/color allocation, the ordinary branch
adds exactly its original period to the unmarked key. The marked branch
retains the entire rest key, including all other original orbit colors. -/
theorem election_mixed_source_ENTIRE_actual_parent_key_update (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (colors : StrongSetBlockOrbit partition → Bool) :
    electionMixedSourceUnmarkedInventory vertices partition (fun O => if O=orbit then false else colors O) =
      addOrbitInventories (singletonOrbitInventory (StrongSetBlockCyclePeriod vertices partition orbit))
        (electionMixedSourceUnmarkedInventory vertices partition (fun O => if O=orbit then true else colors O)) := by
  funext length
  let listing := equivariantPartitionBlockOrbitListing vertices partition
  let remainder := fun O : StrongSetBlockOrbit partition =>
    if (if O=orbit then true else colors O)=true then 0
    else if StrongSetBlockCyclePeriod vertices partition O=length then 1 else 0
  have terms : ∀ O : StrongSetBlockOrbit partition,
      (if (if O=orbit then false else colors O)=true then 0
        else if StrongSetBlockCyclePeriod vertices partition O=length then 1 else 0) =
      (if O=orbit then (if StrongSetBlockCyclePeriod vertices partition orbit=length then 1 else 0) else 0) + remainder O := by
    intro O
    by_cases same : O=orbit
    · subst O
      simp [remainder]
    · simp only [remainder,ite_eq_right same,Nat.zero_add]
  have summed := congrArg List.sum (List.map_congr_left (l := listing.elements) (fun O _ => terms O))
  refine summed.trans ((sum_map_add_weights listing.elements _ _).trans ?_)
  exact congrArg (fun n : Nat => n+(listing.elements.map remainder).sum)
    (sum_map_single_weight listing.nodup orbit (listing.complete orbit) _)

/-- Exactly one new original component orbit flips the child stock sign.
Together with the empty value -1 this DERIVES both literal source
subtractions for ordinary and marked branches, regardless of the child. -/
theorem election_mixed_source_ENTIRE_actual_anchor_sign_update (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (data : EquivariantAnchorOrbitSplit permutation anchor) :
    -AlternatingSign (equivariantPartitionBlockOrbitListing vertices
      (joinEquivariantAnchorOrbitSplit permutation anchor data)).elements.length =
      -(-AlternatingSign (equivariantPartitionBlockOrbitListing
        (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd).elements.length) := by
  have sign := strong_set_anchor_joined_sign vertices permutation anchor data
  exact congrArg Int.neg sign

/-- ENTIRE mixed signed source stock is joined to the independent
original physical strong-region and covariant valid-header fibers. The
stored key and source sign retain EVERY original component orbit. -/
theorem election_mixed_source_ENTIRE_original_graph_header_stock (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        -AlternatingSign (equivariantPartitionBlockOrbitListing vertices partition).elements.length *
          ((electionSourceOrbitColorListing vertices partition).elements.map (fun colors =>
            ((strongSetAtomSectionListing vertices partition false).elements.map (fun regions =>
              if electionMixedSourceUnmarkedInventory vertices partition colors=inventory then
                electionIndependentMarkedReturnProduct vertices partition regions (fun orbit => colors orbit=true) *
                  (finiteCardinality ⟨fixedElectionUnmarkedHeaderSystemListing vertices partition regions
                    (electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true))⟩ : Int)
              else 0)).sum)).sum)).sum := by
  exact congrArg List.sum (List.map_congr_left (fun partition _ =>
    election_mixed_source_partition_ENTIRE_original_graph_header_fibers vertices partition inventory))

end ReducibleFlow.Formal

/-! FR734: BOTH global actual colored anchor/rest maps, full key/mass/sign transport and ENTIRE original mixed signed dictionary two-branch physical/complete-cycle phase recurrence. Native profile/dictionary/assembly/cache joins remain open. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {I : Type u} {J : Type w} {V : Type u}
open Classical

noncomputable def electionOrbitColorKey (orbits : FiniteListing I) (period : I → Nat)
    (colors : I → Bool) : Nat → Nat := fun length => (orbits.elements.map (fun i =>
      if colors i=true then 0 else if period i=length then 1 else 0)).sum

noncomputable def electionOrbitColorMassSum (orbits : FiniteListing I) (period : I → Nat)
    (mass : I → Bool → Int) (inventory : Nat → Nat) : Int :=
  ((generalPiListing orbits (fun _ => boolListing)).elements.map (fun colors =>
    if electionOrbitColorKey orbits period colors=inventory then
      (orbits.elements.map (fun i => mass i (colors i))).prod else 0)).sum

noncomputable def electionSignedOrbitCoefficient (orbits : FiniteListing I) (period : I → Nat)
    (mass : I → Bool → Int) (inventory : Nat → Nat) : Int :=
  -AlternatingSign orbits.elements.length * electionOrbitColorMassSum orbits period mass inventory

/-- BOTH complete color maps preserve the actual key and mass whenever
an independently proved orbit relabeling preserves periods and graph masses. -/
theorem election_orbit_color_ENTIRE_mass_sum_relabel (source : FiniteListing I) (target : FiniteListing J)
    (labels : LabelIso I J) (sourcePeriod : I → Nat) (targetPeriod : J → Nat)
    (sourceMass : I → Bool → Int) (targetMass : J → Bool → Int)
    (periods : ∀ i,sourcePeriod i=targetPeriod (labels.forward i))
    (masses : ∀ i b,sourceMass i b=targetMass (labels.forward i) b) (inventory : Nat → Nat) :
    electionOrbitColorMassSum source sourcePeriod sourceMass inventory =
      electionOrbitColorMassSum target targetPeriod targetMass inventory := by
  let colorLabels := dependentPiReindexLabels labels (fun _ => Bool)
  have keys (colors : J → Bool) : electionOrbitColorKey source sourcePeriod (colorLabels.forward colors)=
      electionOrbitColorKey target targetPeriod colors := by
    funext length
    apply weighted_sum_relabel source target labels
    intro i
    rw [periods i]
    rfl
  have products (colors : J → Bool) :
      (source.elements.map (fun i => sourceMass i (colorLabels.forward colors i))).prod =
      (target.elements.map (fun j => targetMass j (colors j))).prod := by
    apply weighted_product_relabel_integer source target labels
    intro i
    exact masses i (colors (labels.forward i))
  exact (weighted_sum_relabel_integer (generalPiListing target (fun _ => boolListing))
    (generalPiListing source (fun _ => boolListing)) colorLabels
    (fun colors => if electionOrbitColorKey target targetPeriod colors=inventory then
      (target.elements.map (fun j => targetMass j (colors j))).prod else 0)
    (fun colors => if electionOrbitColorKey source sourcePeriod colors=inventory then
      (source.elements.map (fun i => sourceMass i (colors i))).prod else 0)
    (fun colors => by rw [keys colors,products colors])).symm

theorem election_signed_orbit_ENTIRE_coefficient_relabel (source : FiniteListing I) (target : FiniteListing J)
    (labels : LabelIso I J) (sourcePeriod : I → Nat) (targetPeriod : J → Nat)
    (sourceMass : I → Bool → Int) (targetMass : J → Bool → Int)
    (periods : ∀ i,sourcePeriod i=targetPeriod (labels.forward i))
    (masses : ∀ i b,sourceMass i b=targetMass (labels.forward i) b) (inventory : Nat → Nat) :
    electionSignedOrbitCoefficient source sourcePeriod sourceMass inventory =
      electionSignedOrbitCoefficient target targetPeriod targetMass inventory := by
  have size := bijection_listing_length source target labels.forward labels.backward labels.left_inverse labels.right_inverse
  unfold electionSignedOrbitCoefficient
  rw [size,election_orbit_color_ENTIRE_mass_sum_relabel source target labels sourcePeriod targetPeriod
    sourceMass targetMass periods masses inventory]

/-- BOTH independent anchor-bit/rest-color maps. -/
def electionAnchorRestColorLabels (I : Type u) : LabelIso (Sum Unit I → Bool) (Bool × (I → Bool)) where
  forward colors := (colors (Sum.inl ()),fun i => colors (Sum.inr i))
  backward pair := Sum.elim (fun _ => pair.fst) pair.snd
  left_inverse colors := by
    funext i
    cases i with
    | inl unitValue => cases unitValue; rfl
    | inr i => rfl
  right_inverse _ := rfl

/-- Prefixing the one actual ordinary header cycle derives the native
positive-count test and exact key removal, on complete inventories. -/
theorem election_prefixed_inventory_ENTIRE_fiber_sum (population : FiniteListing I)
    (key : I → Nat → Nat) (weight : I → Int) (period : Nat) (inventory : Nat → Nat) :
    (population.elements.map (fun i => if addOrbitInventories (singletonOrbitInventory period) (key i)=inventory then weight i else 0)).sum =
      if 0<inventory period then
        (population.elements.map (fun i => if key i=removeOrbitInventory inventory period then weight i else 0)).sum else 0 := by
  by_cases positive : 0<inventory period
  · rw [ite_eq_left positive]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    by_cases same : key i=removeOrbitInventory inventory period
    · rw [ite_eq_left same,ite_eq_left ((singleton_orbit_inventory_add_iff inventory (key i) period).mpr ⟨positive,same⟩)]
    · rw [ite_eq_right same,ite_eq_right (fun bad => same ((singleton_orbit_inventory_add_iff inventory (key i) period).mp bad).2)]
  · rw [ite_eq_right positive]
    have zero : ∀ i,(if addOrbitInventories (singletonOrbitInventory period) (key i)=inventory then weight i else 0)=(0 : Int) := by
      intro i
      exact ite_eq_right (fun bad => positive ((singleton_orbit_inventory_add_iff inventory (key i) period).mp bad).1)
    exact (congrArg List.sum (List.map_congr_left (fun i _ => zero i))).trans
      (sum_map_zero_integer population.elements)

theorem election_inventory_ENTIRE_weight_factor (population : FiniteListing I)
    (key : I → Nat → Nat) (weight : I → Int) (inventory : Nat → Nat) (factor : Int) :
    (population.elements.map (fun i => if key i=inventory then factor*weight i else 0)).sum =
      factor * (population.elements.map (fun i => if key i=inventory then weight i else 0)).sum := by
  have pointwise : ∀ i,(if key i=inventory then factor*weight i else 0) =
      factor*(if key i=inventory then weight i else 0) := by
    intro i
    by_cases same : key i=inventory
    · simp only [ite_eq_left same]
    · simp only [ite_eq_right same,Int.mul_zero]
  exact (congrArg List.sum (List.map_congr_left (fun i _ => pointwise i))).trans
    (sum_map_mul_left_integer population.elements factor _)

/-- Full TWO-branch coefficient recursion through BOTH anchor/rest color
maps: ordinary adds/removes its actual period; marked keeps the key;
both branches subtract the signed child. Empty child is retained. -/
theorem election_signed_orbit_ENTIRE_anchor_two_branch_recursion (rest : FiniteListing I)
    (restPeriod : I → Nat) (restMass : I → Bool → Int) (period : Nat) (ordinary marked : Int)
    (inventory : Nat → Nat) :
    electionSignedOrbitCoefficient (sumListing unitListing rest)
      (Sum.elim (fun _ => period) restPeriod)
      (Sum.elim (fun _ : Unit => fun b => if b=true then marked else ordinary) restMass) inventory =
      -(ordinary * (if 0<inventory period then
        electionSignedOrbitCoefficient rest restPeriod restMass (removeOrbitInventory inventory period) else 0)) -
      marked * electionSignedOrbitCoefficient rest restPeriod restMass inventory := by
  let colors := generalPiListing rest (fun _ => boolListing)
  let key := electionOrbitColorKey rest restPeriod
  let weight := fun coloring : I → Bool => (rest.elements.map (fun i => restMass i (coloring i))).prod
  let parentPeriod := Sum.elim (fun _ : Unit => period) restPeriod
  let parentMass := Sum.elim (fun _ : Unit => fun b => if b=true then marked else ordinary) restMass
  let parentWeight := fun coloring : Sum Unit I → Bool =>
    if electionOrbitColorKey (sumListing unitListing rest) parentPeriod coloring=inventory then
      ((sumListing unitListing rest).elements.map (fun i => parentMass i (coloring i))).prod else 0
  have transported := weighted_sum_relabel_integer (generalPiListing (sumListing unitListing rest) (fun _ => boolListing))
    (productListing boolListing colors) (electionAnchorRestColorLabels I) parentWeight
    (fun pair => parentWeight ((electionAnchorRestColorLabels I).backward pair))
    (fun coloring => congrArg parentWeight ((electionAnchorRestColorLabels I).left_inverse coloring).symm)
  have keyOrd (coloring : I → Bool) :
      electionOrbitColorKey (sumListing unitListing rest) parentPeriod
        ((electionAnchorRestColorLabels I).backward (false,coloring)) =
      addOrbitInventories (singletonOrbitInventory period) (key coloring) := by
    funext length
    simp [electionOrbitColorKey,sumListing,unitListing,electionAnchorRestColorLabels,parentPeriod,key,
      addOrbitInventories,singletonOrbitInventory,Function.comp_def]
    apply congrArg (fun n : Nat => (if period=length then 1 else 0)+n)
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    by_cases marked : coloring i=true <;> by_cases hit : restPeriod i=length <;>
      simp only [marked,hit,ite_true,ite_false]
  have keyMarked (coloring : I → Bool) :
      electionOrbitColorKey (sumListing unitListing rest) parentPeriod
        ((electionAnchorRestColorLabels I).backward (true,coloring)) = key coloring := by
    funext length
    simp [electionOrbitColorKey,sumListing,unitListing,electionAnchorRestColorLabels,parentPeriod,key,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    by_cases marked : coloring i=true <;> by_cases hit : restPeriod i=length <;>
      simp only [marked,hit,ite_true,ite_false]
  have product (b : Bool) (coloring : I → Bool) :
      ((sumListing unitListing rest).elements.map (fun i => parentMass i
        ((electionAnchorRestColorLabels I).backward (b,coloring) i))).prod =
      (if b=true then marked else ordinary) * weight coloring := by
    simp [sumListing,unitListing,electionAnchorRestColorLabels,parentMass,weight,Function.comp_def]
  have rowOrd : (colors.elements.map (fun coloring => parentWeight
      ((electionAnchorRestColorLabels I).backward (false,coloring)))).sum =
      ordinary * (if 0<inventory period then electionOrbitColorMassSum rest restPeriod restMass
        (removeOrbitInventory inventory period) else 0) := by
    have terms : (colors.elements.map (fun coloring => parentWeight
        ((electionAnchorRestColorLabels I).backward (false,coloring)))).sum =
        (colors.elements.map (fun coloring => if addOrbitInventories (singletonOrbitInventory period) (key coloring)=inventory then
          ordinary*weight coloring else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro coloring _
      dsimp only [parentWeight]
      rw [keyOrd coloring,product false coloring]
      by_cases same : addOrbitInventories (singletonOrbitInventory period) (key coloring)=inventory <;> simp [same]
    exact terms.trans ((election_inventory_ENTIRE_weight_factor colors
      (fun coloring => addOrbitInventories (singletonOrbitInventory period) (key coloring)) weight inventory ordinary).trans
      (congrArg (fun n : Int => ordinary*n) (election_prefixed_inventory_ENTIRE_fiber_sum colors key weight period inventory)))
  have rowMarked : (colors.elements.map (fun coloring => parentWeight
      ((electionAnchorRestColorLabels I).backward (true,coloring)))).sum =
      marked * electionOrbitColorMassSum rest restPeriod restMass inventory := by
    have terms : (colors.elements.map (fun coloring => parentWeight
        ((electionAnchorRestColorLabels I).backward (true,coloring)))).sum =
        (colors.elements.map (fun coloring => if key coloring=inventory then marked*weight coloring else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro coloring _
      dsimp only [parentWeight]
      rw [keyMarked coloring,product true coloring]
      by_cases same : key coloring=inventory <;> simp [same]
    exact terms.trans (election_inventory_ENTIRE_weight_factor colors key weight inventory marked)
  have rows := transported.trans (weighted_product_sum_integer boolListing colors
    (fun pair => parentWeight ((electionAnchorRestColorLabels I).backward pair)))
  simp only [boolListing,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at rows
  rw [rowOrd,rowMarked] at rows
  have size : (sumListing unitListing rest).elements.length=rest.elements.length+1 := by
    simp [sumListing,unitListing]
  have massSum : electionOrbitColorMassSum (sumListing unitListing rest) parentPeriod parentMass inventory =
      ordinary*(if 0<inventory period then electionOrbitColorMassSum rest restPeriod restMass
        (removeOrbitInventory inventory period) else 0) + marked*electionOrbitColorMassSum rest restPeriod restMass inventory := rows
  unfold electionSignedOrbitCoefficient
  change -AlternatingSign (sumListing unitListing rest).elements.length *
    electionOrbitColorMassSum (sumListing unitListing rest) parentPeriod parentMass inventory = _
  rw [massSum,size,alternating_sign_succ]
  by_cases positive : 0<inventory period <;>
    simp only [positive,ite_true,ite_false,Int.mul_zero,Int.mul_add,Int.neg_mul,Int.mul_neg,Int.sub_eq_add_neg,
      Int.neg_neg,Int.mul_comm,Int.mul_left_comm]
  simp

noncomputable def electionActualSourceOrbitMass (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (color : Bool) : Int :=
  if color=true then
    (actualAllValidStrongFixedNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit) : Int) -
      (finiteCardinality ⟨pointedEquivariantRegionListing
        (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (strongSetOrbitReturn vertices partition orbit)⟩ : Int)
  else (finiteCardinality ⟨pointedEquivariantRegionListing
    (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
    (strongSetOrbitReturn vertices partition orbit)⟩ : Int)

/-- The coefficient engine is EXACTLY the already derived actual mixed
original graph/header stock, including the full sign and physical key. -/
theorem election_mixed_partition_ENTIRE_actual_signed_coefficient (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (inventory : Nat → Nat) :
    electionMixedSignedPartitionContent vertices partition inventory =
      electionSignedOrbitCoefficient (equivariantPartitionBlockOrbitListing vertices partition)
        (StrongSetBlockCyclePeriod vertices partition) (electionActualSourceOrbitMass vertices partition) inventory := by
  unfold electionMixedSignedPartitionContent electionSignedOrbitCoefficient electionOrbitColorMassSum
  apply congrArg (fun n : Int => -AlternatingSign
    (equivariantPartitionBlockOrbitListing vertices partition).elements.length * n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro colors _
  have keys : electionMixedSourceUnmarkedInventory vertices partition colors =
      electionOrbitColorKey (equivariantPartitionBlockOrbitListing vertices partition)
        (StrongSetBlockCyclePeriod vertices partition) colors := rfl
  rw [keys]
  by_cases hit : electionOrbitColorKey (equivariantPartitionBlockOrbitListing vertices partition)
      (StrongSetBlockCyclePeriod vertices partition) colors=inventory
  · simp only [ite_eq_left hit]
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    unfold electionActualSourceOrbitMass
    by_cases marked : colors orbit=true <;> simp only [marked,ite_true]
  · simp only [ite_eq_right hit]

theorem election_restricted_partition_ENTIRE_actual_color_mass (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected)) (color : Bool) :
    electionActualSourceOrbitMass vertices partition
      ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val color =
    electionActualSourceOrbitMass (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected) orbit color := by
  have masses := election_restricted_partition_return_ENTIRE_original_masses vertices partition selected saturated orbit
  unfold electionActualSourceOrbitMass
  by_cases marked : color=true
  · simp only [ite_eq_left marked]
    rw [masses.1,masses.2]
  · simp only [ite_eq_right marked]
    rw [masses.2]

noncomputable def electionComplementRestrictedPartitionOrbitLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (StrongSetBlockOrbit (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))
      {orbit : StrongSetBlockOrbit partition // ¬ (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
        (equivariantPartitionBlockSelection partition selected saturated) orbit} := by
  let complement := complementInvariantPredicate permutation selected
  let complementSaturated := complementPartitionSaturated partition.val selected.val saturated
  let labels := electionRestrictedPartitionOrbitLabels partition complement complementSaturated
  have predicates : (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
      (equivariantPartitionBlockSelection partition complement complementSaturated) =
      fun orbit => ¬ (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
        (equivariantPartitionBlockSelection partition selected saturated) orbit := by
    rw [equivariant_partition_block_selection_complement partition selected saturated,
      election_orbit_predicate_ENTIRE_complement]
  exact labels.trans (restrictedLabelIso (LabelIso.identity _) _ _ (fun orbit => Iff.of_eq (congrFun predicates orbit)))

/-- BOTH global maps partition ALL original component orbits into the
actual selected and complementary physical restrictions. -/
noncomputable def electionPartitionOrbitRestrictionSplitLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (Sum (StrongSetBlockOrbit (equivariantPartitionRestriction partition selected))
      (StrongSetBlockOrbit (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))))
      (StrongSetBlockOrbit partition) :=
  (sumLabelIso (electionRestrictedPartitionOrbitLabels partition selected saturated)
    (electionComplementRestrictedPartitionOrbitLabels partition selected saturated)).trans
      (predicateLabelIso ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
        (equivariantPartitionBlockSelection partition selected saturated))).symm

theorem election_partition_orbit_split_ENTIRE_left_coordinate {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected)) :
    (electionPartitionOrbitRestrictionSplitLabels partition selected saturated).forward (Sum.inl orbit) =
      ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val := rfl

theorem election_partition_orbit_split_ENTIRE_right_coordinate {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))) :
    (electionPartitionOrbitRestrictionSplitLabels partition selected saturated).forward (Sum.inr orbit) =
      ((electionRestrictedPartitionOrbitLabels partition (complementInvariantPredicate permutation selected)
        (complementPartitionSaturated partition.val selected.val saturated)).forward orbit).val := rfl

/-- The entire actual mixed color/key sum factors through BOTH original
physical restriction maps, for every color allocation and inventory.
Full-return graph masses and true periods are transported, not assumed. -/
theorem election_mixed_partition_ENTIRE_actual_color_key_restriction (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (inventory : Nat → Nat) :
    electionMixedSignedPartitionContent vertices partition inventory =
      electionSignedOrbitCoefficient
        (sumListing (equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val)
          (equivariantPartitionRestriction partition selected))
          (equivariantPartitionBlockOrbitListing (subtypeListing vertices (fun v => ¬ selected.val v))
            (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))))
        (Sum.elim (StrongSetBlockCyclePeriod (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected))
          (StrongSetBlockCyclePeriod (subtypeListing vertices (fun v => ¬ selected.val v))
            (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))))
        (Sum.elim (electionActualSourceOrbitMass (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected))
          (electionActualSourceOrbitMass (subtypeListing vertices (fun v => ¬ selected.val v))
            (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))) inventory := by
  rw [election_mixed_partition_ENTIRE_actual_signed_coefficient]
  apply Eq.symm
  apply election_signed_orbit_ENTIRE_coefficient_relabel _ _ (electionPartitionOrbitRestrictionSplitLabels partition selected saturated)
  · intro orbit
    cases orbit with
    | inl orbit =>
      rw [election_partition_orbit_split_ENTIRE_left_coordinate]
      exact election_restricted_partition_orbit_ENTIRE_actual_period vertices partition selected saturated orbit
    | inr orbit =>
      rw [election_partition_orbit_split_ENTIRE_right_coordinate]
      exact election_restricted_partition_orbit_ENTIRE_actual_period vertices partition
        (complementInvariantPredicate permutation selected) (complementPartitionSaturated partition.val selected.val saturated) orbit
  · intro orbit color
    cases orbit with
    | inl orbit =>
      rw [election_partition_orbit_split_ENTIRE_left_coordinate]
      exact (election_restricted_partition_ENTIRE_actual_color_mass vertices partition selected saturated orbit color).symm
    | inr orbit =>
      rw [election_partition_orbit_split_ENTIRE_right_coordinate]
      exact (election_restricted_partition_ENTIRE_actual_color_mass vertices partition
        (complementInvariantPredicate permutation selected) (complementPartitionSaturated partition.val selected.val saturated) orbit color).symm

theorem election_single_orbit_ENTIRE_original_color_mass (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (anchor : V)
    (single : PartitionSingleBlockOrbit partition anchor) (color : Bool) :
    electionActualSourceOrbitMass vertices partition
      (permutationOrbitOf (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor)) color =
      if color=true then electionActualReturnOrbitContentProduct vertices partition (fun _ => True)
      else electionActualReturnOrbitContentProduct vertices partition (fun _ => False) := by
  let orbit := permutationOrbitOf (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor)
  have unique (other : StrongSetBlockOrbit partition) : other=orbit := by
    induction other using Quotient.inductionOn with
    | h C => exact (permutation_orbit_eq_iff.mpr (single C)).symm
  have one := finite_listing_unique (equivariantPartitionBlockOrbitListing vertices partition) orbit unique
  unfold electionActualSourceOrbitMass electionActualReturnOrbitContentProduct
  rw [one]
  cases color <;> simp
  rfl

/-- Collapse the ONE derived anchor-orbit index, retaining the complete
independent remaining orbit/color population. -/
theorem election_signed_orbit_ENTIRE_single_left_recursion (left : FiniteListing I) (right : FiniteListing J)
    (origin : I) (unique : ∀ i,i=origin) (leftPeriod : I → Nat) (rightPeriod : J → Nat)
    (leftMass : I → Bool → Int) (rightMass : J → Bool → Int) (inventory : Nat → Nat) :
    electionSignedOrbitCoefficient (sumListing left right) (Sum.elim leftPeriod rightPeriod)
      (Sum.elim leftMass rightMass) inventory =
      -(leftMass origin false * (if 0<inventory (leftPeriod origin) then
        electionSignedOrbitCoefficient right rightPeriod rightMass (removeOrbitInventory inventory (leftPeriod origin)) else 0)) -
        leftMass origin true * electionSignedOrbitCoefficient right rightPeriod rightMass inventory := by
  let labels : LabelIso (Sum Unit J) (Sum I J) := {
    forward := Sum.elim (fun _ => Sum.inl origin) Sum.inr
    backward := Sum.elim (fun _ => Sum.inl ()) Sum.inr
    left_inverse value := by cases value with | inl value => cases value; rfl | inr value => rfl
    right_inverse value := by cases value with | inl value => exact congrArg Sum.inl (unique value).symm | inr value => rfl }
  have transported := election_signed_orbit_ENTIRE_coefficient_relabel (sumListing unitListing right)
    (sumListing left right) labels (Sum.elim (fun _ => leftPeriod origin) rightPeriod) (Sum.elim leftPeriod rightPeriod)
    (Sum.elim (fun _ : Unit => fun color => if color=true then leftMass origin true else leftMass origin false) rightMass)
    (Sum.elim leftMass rightMass)
    (fun i => by cases i <;> rfl)
    (fun i color => by cases i with | inl i => cases color <;> simp [labels] | inr i => rfl) inventory
  exact transported.symm.trans (election_signed_orbit_ENTIRE_anchor_two_branch_recursion right rightPeriod rightMass
    (leftPeriod origin) (leftMass origin false) (leftMass origin true) inventory)

/-- Complete actual parent stock on a genuine independent exact-period
anchor piece and remaining partition. BOTH global color maps justify ALL
key/mass/sign factors. This is the native two-branch update on every
original physical parent, not an assumed grammar. -/
theorem election_mixed_source_ENTIRE_original_exact_parent_recursion (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (length : Nat)
    (anchor : {v // selected.val v})
    (left : ExactSingleBlockOrbitPartition (invariantSubsetPermutation permutation selected) length anchor)
    (right : EquivariantSetPartition (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (inventory : Nat → Nat) :
    electionMixedSignedPartitionContent vertices (joinEquivariantPartitions permutation selected left.val right) inventory =
      -(electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left.val (fun _ => False) *
        (if 0<inventory (length+1) then electionMixedSignedPartitionContent
          (subtypeListing vertices (fun v => ¬ selected.val v)) right (removeOrbitInventory inventory (length+1)) else 0)) -
      electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left.val (fun _ => True) *
        electionMixedSignedPartitionContent (subtypeListing vertices (fun v => ¬ selected.val v)) right inventory := by
  let joined := joinEquivariantPartitions permutation selected left.val right
  have split := election_mixed_partition_ENTIRE_actual_color_key_restriction vertices joined selected
    (joined_equivariant_partition_saturated permutation selected left.val right) inventory
  have leftEq := restrict_join_equivariant_partition_left permutation selected left.val right
  have rightEq := restrict_join_equivariant_partition_right permutation selected left.val right
  change equivariantPartitionRestriction joined selected=left.val at leftEq
  change equivariantPartitionRestriction joined (complementInvariantPredicate permutation selected)=right at rightEq
  rw [leftEq,rightEq] at split
  let orbit := permutationOrbitOf (equivariantPartitionBlockPermutation left.val) (Quotient.mk left.val.val anchor)
  have unique (O : StrongSetBlockOrbit left.val) : O=orbit := by
    induction O using Quotient.inductionOn with
    | h C => exact (permutation_orbit_eq_iff.mpr (left.property.1 C)).symm
  have branches := election_signed_orbit_ENTIRE_single_left_recursion
    (equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val) left.val)
    (equivariantPartitionBlockOrbitListing (subtypeListing vertices (fun v => ¬ selected.val v)) right)
    orbit unique (StrongSetBlockCyclePeriod (subtypeListing vertices selected.val) left.val)
    (StrongSetBlockCyclePeriod (subtypeListing vertices (fun v => ¬ selected.val v)) right)
    (electionActualSourceOrbitMass (subtypeListing vertices selected.val) left.val)
    (electionActualSourceOrbitMass (subtypeListing vertices (fun v => ¬ selected.val v)) right) inventory
  have ordinary := election_single_orbit_ENTIRE_original_color_mass (subtypeListing vertices selected.val) left.val anchor left.property.1 false
  have marked := election_single_orbit_ENTIRE_original_color_mass (subtypeListing vertices selected.val) left.val anchor left.property.1 true
  simp only [Bool.false_eq_true,ite_false] at ordinary
  simp only [ite_true] at marked
  rw [ordinary,marked,election_exact_single_orbit_ENTIRE_actual_period (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) length anchor left] at branches
  rw [←election_mixed_partition_ENTIRE_actual_signed_coefficient (subtypeListing vertices (fun v => ¬ selected.val v)) right
    (removeOrbitInventory inventory (length+1)),
    ←election_mixed_partition_ENTIRE_actual_signed_coefficient (subtypeListing vertices (fun v => ¬ selected.val v)) right inventory] at branches
  exact split.trans branches

theorem election_sum_ENTIRE_two_subtractions (population : List I) (first second : I → Int) :
    (population.map (fun i => -(first i)-second i)).sum =
      -(population.map first).sum-(population.map second).sum := by
  simp only [Int.sub_eq_add_neg]
  exact (sum_map_add_integer population (fun i => -(first i)) (fun i => -(second i))).trans
    ((congrArg (fun n : Int => n+(population.map (fun i => -(second i))).sum) (sum_map_neg_integer population first)).trans
      (congrArg (fun n : Int => -(population.map first).sum+n) (sum_map_neg_integer population second)))

theorem election_sum_ENTIRE_two_branch_left_factors (population : List I) (first second : I → Int)
    (ordinary marked : Int) :
    (population.map (fun i => -(ordinary*first i)-marked*second i)).sum =
      -(ordinary*(population.map first).sum)-marked*(population.map second).sum := by
  rw [election_sum_ENTIRE_two_subtractions,sum_map_mul_left_integer,sum_map_mul_left_integer]

theorem election_sum_ENTIRE_two_branch_right_factors (population : List I) (ordinary marked : I → Int)
    (first second : Int) :
    (population.map (fun i => -(ordinary i*first)-marked i*second)).sum =
      -((population.map ordinary).sum*first)-(population.map marked).sum*second := by
  rw [election_sum_ENTIRE_two_subtractions,sum_map_mul_right_integer,sum_map_mul_right_integer]

/-- Complete remaining original partition/color stock for one actual exact-period anchor piece. -/
theorem election_mixed_source_ENTIRE_exact_parent_remaining_stock (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (length : Nat)
    (anchor : {v // selected.val v}) (inventory : Nat → Nat)
    (left : ExactSingleBlockOrbitPartition (invariantSubsetPermutation permutation selected) length anchor) :
      ((equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map (fun right => electionMixedSignedPartitionContent vertices
        (joinEquivariantPartitions permutation selected left.val right) inventory)).sum =
      -(electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left.val (fun _ => False) *
        (if 0<inventory (length+1) then electionMixedSignedSourceContent
          (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
          (removeOrbitInventory inventory (length+1)) else 0)) -
      electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left.val (fun _ => True) *
        electionMixedSignedSourceContent (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) inventory := by
  let rights := equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  have terms := congrArg List.sum (List.map_congr_left (l := rights.elements) (fun right _ =>
    election_mixed_source_ENTIRE_original_exact_parent_recursion vertices permutation selected length anchor left right inventory))
  let first := fun right : EquivariantSetPartition (invariantSubsetPermutation permutation
      (complementInvariantPredicate permutation selected)) =>
    electionMixedSignedPartitionContent (subtypeListing vertices (fun v => ¬ selected.val v)) right
      (removeOrbitInventory inventory (length+1))
  let second := fun right : EquivariantSetPartition (invariantSubsetPermutation permutation
      (complementInvariantPredicate permutation selected)) =>
    electionMixedSignedPartitionContent (subtypeListing vertices (fun v => ¬ selected.val v)) right inventory
  let ordinary := electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left.val (fun _ => False)
  let marked := electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left.val (fun _ => True)
  by_cases present : 0<inventory (length+1)
  · simp only [ite_eq_left present] at terms ⊢
    exact terms.trans (election_sum_ENTIRE_two_branch_left_factors rights.elements first second ordinary marked)
  · simp only [ite_eq_right present,Int.mul_zero] at terms ⊢
    have counted := election_sum_ENTIRE_two_branch_left_factors rights.elements (fun _ => 0) second ordinary marked
    simp only [sum_map_zero_integer,Int.mul_zero] at counted
    exact terms.trans counted


/-- Summing ALL original independent anchor/remainder partitions gives
both genuine recursive source stocks, with EXACT graph-derived masses
and the native positive key-removal guard. -/
theorem election_mixed_source_ENTIRE_selected_exact_period_stock_recursion (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (length : Nat)
    (anchor : {v // selected.val v}) (inventory : Nat → Nat) :
    ((exactSingleBlockOrbitListing (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation selected) length anchor).elements.map (fun left =>
        ((equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map
            (fun right => electionMixedSignedPartitionContent vertices
              (joinEquivariantPartitions permutation selected left.val right) inventory)).sum)).sum =
      -((ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val)
          (invariantSubsetPermutation permutation selected) length anchor : Int) *
        (if 0<inventory (length+1) then electionMixedSignedSourceContent
          (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
          (removeOrbitInventory inventory (length+1)) else 0)) -
      electionExactMarkedOrbitContent (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) length anchor *
        electionMixedSignedSourceContent (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) inventory := by
  let lefts := exactSingleBlockOrbitListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) length anchor
  let ordinary := fun left : ExactSingleBlockOrbitPartition (invariantSubsetPermutation permutation selected) length anchor =>
    electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left.val (fun _ => False)
  let marked := fun left : ExactSingleBlockOrbitPartition (invariantSubsetPermutation permutation selected) length anchor =>
    electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) left.val (fun _ => True)
  let childOrdinary := if 0<inventory (length+1) then electionMixedSignedSourceContent
    (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (removeOrbitInventory inventory (length+1)) else 0
  let childMarked := electionMixedSignedSourceContent (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) inventory
  have rows := congrArg List.sum (List.map_congr_left (l := lefts.elements) (fun left _ =>
    election_mixed_source_ENTIRE_exact_parent_remaining_stock vertices permutation selected length anchor inventory left))
  have counted := election_sum_ENTIRE_two_branch_right_factors lefts.elements ordinary marked childOrdinary childMarked
  refine rows.trans (counted.trans ?_)
  exact congrArg (fun n : Int => -(n*childOrdinary)-
    electionExactMarkedOrbitContent (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation selected) length anchor * childMarked)
    (election_exact_ordinary_orbit_ENTIRE_existing_evaluator (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation selected) length anchor)

/-- ENTIRE ORIGINAL mixed signed source dictionary obeys the literal
TWO-branch anchor-support/period recurrence. Both complete color maps,
true graph masses, key guard/removal and ALL remaining source stocks are
derived from the original populations. No assumed grammar or truncation. -/
theorem election_mixed_source_ENTIRE_original_anchor_period_recursion (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
        ((finListing (subtypeListing vertices selected.val.val).elements.length).elements.map (fun length =>
          -((ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
              (invariantSubsetPermutation permutation selected.val) length.val ⟨anchor,selected.property⟩ : Int) *
            (if 0<inventory (length.val+1) then electionMixedSignedSourceContent
              (subtypeListing vertices (fun v => ¬ selected.val.val v))
              (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
              (removeOrbitInventory inventory (length.val+1)) else 0)) -
          electionExactMarkedOrbitContent (subtypeListing vertices selected.val.val)
            (invariantSubsetPermutation permutation selected.val) length.val ⟨anchor,selected.property⟩ *
            electionMixedSignedSourceContent (subtypeListing vertices (fun v => ¬ selected.val.val v))
              (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) inventory)).sum)).sum := by
  have split := equivariant_partition_anchor_orbit_weighted_sum vertices permutation anchor
    (fun partition => electionMixedSignedPartitionContent vertices partition inventory)
  refine split.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  let lefts := selectedSingleBlockOrbitListing vertices permutation anchor selected
  let rights := equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
  let weight := fun left : EquivariantSetPartition (invariantSubsetPermutation permutation selected.val) =>
    (rights.elements.map (fun right => electionMixedSignedPartitionContent vertices
      (joinEquivariantPartitions permutation selected.val left right) inventory)).sum
  have rows := weighted_product_sum_integer lefts rights (fun parts =>
    electionMixedSignedPartitionContent vertices (joinEquivariantPartitions permutation selected.val parts.fst.val parts.snd) inventory)
  have periods := election_single_block_orbit_ENTIRE_signed_period_weighted_sum (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) ⟨anchor,selected.property⟩ weight
  refine rows.trans (periods.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact election_mixed_source_ENTIRE_selected_exact_period_stock_recursion vertices permutation selected.val length.val
    ⟨anchor,selected.property⟩ inventory

/-- ENTIRE original mixed dictionary recurrence with the literal full
ordinary/marked cycle-phase coefficients. Incompatible physical period
fibers are proved empty; derangement source classes remain included. -/
theorem election_mixed_source_ENTIRE_original_complete_cycle_phase_recursion {C : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing C) (permutation : LabelIso V V)
    (sizes : C → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          ((finListing (subtypeListing vertices selected.val.val).elements.length).elements.map (fun length =>
            -((selectedSingleOrbitContent cycles permutation sizes positive atlas anchor selected length.val : Int) *
              (if 0<inventory (length.val+1) then electionMixedSignedSourceContent
                (subtypeListing vertices (fun v => ¬ selected.val.val v))
                (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
                (removeOrbitInventory inventory (length.val+1)) else 0)) -
            electionSelectedMarkedCycleContent cycles permutation sizes positive atlas anchor selected length.val *
              electionMixedSignedSourceContent (subtypeListing vertices (fun v => ¬ selected.val.val v))
                (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) inventory)).sum)).sum := by
  refine (election_mixed_source_ENTIRE_original_anchor_period_recursion vertices permutation anchor inventory).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  rw [selected_single_orbit_content_total vertices cycles permutation sizes positive atlas anchor selected length.val,
    election_selected_marked_orbit_ENTIRE_original_cycle_content_total vertices cycles permutation sizes positive atlas anchor selected length.val]

end ReducibleFlow.Formal

/-! FR735: ENTIRE original mixed source stock under physical conjugacy, exact anchored cycle-histogram multiplicities and period-first divisor/compatible-support recursion. Literal multiset/dictionary/assembly/cache joins remain open. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w z
variable {V W : Type u}
open Classical

/-- Every original source-orbit color, true period, full-return mass and
complete header key survives an independent physical vertex relabeling. -/
theorem election_mixed_partition_ENTIRE_original_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (inventory : Nat → Nat) :
    electionMixedSignedPartitionContent source partition inventory =
      electionMixedSignedPartitionContent target (relabelEquivariantSetPartition labels first second commutes partition) inventory := by
  rw [election_mixed_partition_ENTIRE_actual_signed_coefficient,
    election_mixed_partition_ENTIRE_actual_signed_coefficient]
  apply election_signed_orbit_ENTIRE_coefficient_relabel _ _
    (electionRelabeledPartitionOrbitLabels labels first second commutes partition)
  · exact election_relabeled_partition_orbit_ENTIRE_period source target labels first second commutes partition
  · intro orbit color
    have masses := election_relabeled_partition_return_ENTIRE_original_masses source target labels first second commutes partition orbit
    unfold electionActualSourceOrbitMass
    cases color with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      exact congrArg Int.ofNat masses.2
    | true =>
      simp only [ite_true]
      rw [masses.1,masses.2]

/-- The whole mixed signed graph/header stock, for EVERY complete
unmarked inventory, is constant on conjugate original vertex actions. -/
theorem election_mixed_source_ENTIRE_original_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent source first inventory = electionMixedSignedSourceContent target second inventory :=
  weighted_sum_relabel_integer (equivariantSetPartitionListing source first) (equivariantSetPartitionListing target second)
    (equivariantPartitionRelabelLabels labels first second commutes)
    (fun partition => electionMixedSignedPartitionContent source partition inventory)
    (fun partition => electionMixedSignedPartitionContent target partition inventory)
    (fun partition => election_mixed_partition_ENTIRE_original_relabel source target labels first second commutes partition inventory)

/-- The independently restricted ordinary anchor stock retains the
actual distinguished vertex, rather than assuming aligned return bases. -/
theorem election_selected_exact_ordinary_orbit_ENTIRE_anchor_relabel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (labels : LabelIso V V)
    (commutes : ∀ v,labels.forward (permutation.forward v)=permutation.forward (labels.forward v))
    (anchor : V) (fixed : labels.forward anchor=anchor) (first second : AnchoredInvariantSelection permutation anchor)
    (compatible : ∀ v,second.val.val (labels.forward v) ↔ first.val.val v) (length : Nat) :
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices first.val.val)
      (invariantSubsetPermutation permutation first.val) length ⟨anchor,first.property⟩ =
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices second.val.val)
      (invariantSubsetPermutation permutation second.val) length ⟨anchor,second.property⟩ := by
  let selectedLabels := restrictedLabelIso labels first.val.val second.val.val (fun v => (compatible v).symm)
  have anchorSame : selectedLabels.forward ⟨anchor,first.property⟩=⟨anchor,second.property⟩ := Subtype.ext fixed
  have selectedCommutes := restricted_invariant_labels_commute labels permutation commutes first.val second.val
    (fun v => (compatible v).symm)
  exact (exact_single_orbit_number_relabel (subtypeListing vertices first.val.val)
    (subtypeListing vertices second.val.val) selectedLabels (invariantSubsetPermutation permutation first.val)
    (invariantSubsetPermutation permutation second.val) selectedCommutes length ⟨anchor,first.property⟩).trans
      (congrArg (ExactSingleOrbitDecoratedNumber (subtypeListing vertices second.val.val)
        (invariantSubsetPermutation permutation second.val) length) anchorSame)

noncomputable def electionMixedAnchorPeriodCoefficient (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (inventory : Nat → Nat) (selected : AnchoredInvariantSelection permutation anchor) (length : Nat) : Int :=
  -((ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor,selected.property⟩ : Int) *
    (if 0<inventory (length+1) then electionMixedSignedSourceContent
      (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
      (removeOrbitInventory inventory (length+1)) else 0)) -
  electionExactMarkedOrbitContent (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) length ⟨anchor,selected.property⟩ *
    electionMixedSignedSourceContent (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) inventory

noncomputable def electionMixedAnchorCoefficient (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (inventory : Nat → Nat) (selected : AnchoredInvariantSelection permutation anchor) : Int :=
  IntPrefixSum (subtypeListing vertices selected.val.val).elements.length
    (electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected)

/-- Both literal source subtractions and their different recursive keys
are the proved original complete phase row, including empty period fibers. -/
theorem election_mixed_anchor_coefficient_ENTIRE_original_complete_phase_value {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (inventory : Nat → Nat) (selected : AnchoredInvariantSelection permutation anchor) :
    electionMixedAnchorCoefficient vertices permutation anchor inventory selected =
      IntPrefixSum (subtypeListing vertices selected.val.val).elements.length (fun length =>
        -((selectedSingleOrbitContent cycles permutation sizes positive atlas anchor selected length : Int) *
          (if 0<inventory (length+1) then electionMixedSignedSourceContent
            (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
            (removeOrbitInventory inventory (length+1)) else 0)) -
        electionSelectedMarkedCycleContent cycles permutation sizes positive atlas anchor selected length *
          electionMixedSignedSourceContent (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) inventory) := by
  unfold electionMixedAnchorCoefficient
  apply int_prefix_sum_congr
  intro length _
  unfold electionMixedAnchorPeriodCoefficient
  rw [selected_single_orbit_content_total vertices cycles permutation sizes positive atlas anchor selected length,
    election_selected_marked_orbit_ENTIRE_original_cycle_content_total vertices cycles permutation sizes positive atlas anchor selected length]

theorem election_mixed_source_ENTIRE_original_anchor_coefficient_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (electionMixedAnchorCoefficient vertices permutation anchor inventory)).sum :=
  election_mixed_source_ENTIRE_original_anchor_period_recursion vertices permutation anchor inventory

/-- An anchor-fixing physical conjugacy preserves BOTH source colors
and BOTH entire recursive child stocks, with their actual header keys. -/
theorem election_mixed_anchor_period_coefficient_ENTIRE_original_relabel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (labels : LabelIso V V)
    (commutes : ∀ v,labels.forward (permutation.forward v)=permutation.forward (labels.forward v))
    (anchor : V) (inventory : Nat → Nat) (fixed : labels.forward anchor=anchor)
    (first second : AnchoredInvariantSelection permutation anchor)
    (compatible : ∀ v,second.val.val (labels.forward v) ↔ first.val.val v) (length : Nat) :
    electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory first length =
      electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory second length := by
  have ordinary := election_selected_exact_ordinary_orbit_ENTIRE_anchor_relabel vertices permutation labels commutes
    anchor fixed first second compatible length
  have marked := election_selected_exact_marked_orbit_ENTIRE_anchor_relabel vertices permutation labels commutes
    anchor fixed first second compatible length
  have complementCompatible : ∀ v,¬ first.val.val v ↔ ¬ second.val.val (labels.forward v) :=
    fun v => ⟨fun missing member => missing ((compatible v).mp member),
      fun missing member => missing ((compatible v).mpr member)⟩
  let complementLabels := restrictedLabelIso labels (fun v => ¬ first.val.val v)
    (fun v => ¬ second.val.val v) complementCompatible
  have child (key : Nat → Nat) := election_mixed_source_ENTIRE_original_relabel
    (subtypeListing vertices (fun v => ¬ first.val.val v))
    (subtypeListing vertices (fun v => ¬ second.val.val v)) complementLabels
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation first.val))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation second.val))
    (restricted_invariant_labels_commute labels permutation commutes
      (complementInvariantPredicate permutation first.val) (complementInvariantPredicate permutation second.val) complementCompatible) key
  unfold electionMixedAnchorPeriodCoefficient
  rw [ordinary,marked,child inventory,child (removeOrbitInventory inventory (length+1))]

/-- Full bounded physical period rows survive the same independent
support conjugacy, for every complete target dictionary key. -/
theorem election_mixed_anchor_coefficient_ENTIRE_original_relabel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (labels : LabelIso V V)
    (commutes : ∀ v,labels.forward (permutation.forward v)=permutation.forward (labels.forward v))
    (anchor : V) (inventory : Nat → Nat) (fixed : labels.forward anchor=anchor)
    (first second : AnchoredInvariantSelection permutation anchor)
    (compatible : ∀ v,second.val.val (labels.forward v) ↔ first.val.val v) :
    electionMixedAnchorCoefficient vertices permutation anchor inventory first =
      electionMixedAnchorCoefficient vertices permutation anchor inventory second := by
  let selectedLabels := restrictedLabelIso labels first.val.val second.val.val (fun v => (compatible v).symm)
  have size := bijection_listing_length (subtypeListing vertices first.val.val) (subtypeListing vertices second.val.val)
    selectedLabels.forward selectedLabels.backward selectedLabels.left_inverse selectedLabels.right_inverse
  have weights : electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory first =
      electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory second := by
    funext length
    exact election_mixed_anchor_period_coefficient_ENTIRE_original_relabel vertices permutation labels commutes
      anchor inventory fixed first second compatible length
  unfold electionMixedAnchorCoefficient
  rw [size,weights]

/-- Equal anchored input-cycle histograms have equal entire mixed source
rows, by a derived physical conjugacy fixing the actual anchor vertex. -/
theorem election_mixed_anchor_coefficient_ENTIRE_original_histogram {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V) (inventory : Nat → Nat)
    (first second : AnchoredInvariantSelection permutation anchor)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first) =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second)) :
    electionMixedAnchorCoefficient vertices permutation anchor inventory first =
      electionMixedAnchorCoefficient vertices permutation anchor inventory second :=
  election_mixed_anchor_coefficient_ENTIRE_original_relabel vertices permutation
    (anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same)
    (anchored_cycle_histogram_conjugacy_commutes cycles permutation sizes positive atlas tag respects anchor first second same)
    anchor inventory (anchored_cycle_histogram_conjugacy_fixes cycles permutation sizes positive atlas tag respects anchor first second same)
    first second (anchored_cycle_histogram_conjugacy_selected cycles permutation sizes positive atlas tag respects anchor first second same)

noncomputable def electionMixedAnchorHistogramValue {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (anchor : V) (inventory : Nat → Nat) :
    FiberSelectionVector (remainingCycleListing cycles (atlas.labels.forward anchor).fst) (fun i => tag i.val) → Int :=
  fiberConstantIntegerValue (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag)
    (fun selected => electionMixedAnchorCoefficient vertices permutation anchor inventory
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected))

theorem election_mixed_anchor_histogram_ENTIRE_actual_weight_constant {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V) (inventory : Nat → Nat)
    (first second : UnrootedAnchorBlock I (atlas.labels.forward anchor).fst)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag first =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag second) :
    electionMixedAnchorCoefficient vertices permutation anchor inventory
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward first) =
      electionMixedAnchorCoefficient vertices permutation anchor inventory
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward second) := by
  apply election_mixed_anchor_coefficient_ENTIRE_original_histogram vertices cycles permutation sizes positive atlas tag respects anchor inventory
  rw [(cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).right_inverse first,
    (cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).right_inverse second]
  exact same

/-- Every chosen histogram value equals every original physical row in
its fiber. No content or recurrence is supplied as a premise. -/
theorem election_mixed_anchor_histogram_ENTIRE_actual_value_at {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V) (inventory : Nat → Nat)
    (selected : UnrootedAnchorBlock I (atlas.labels.forward anchor).fst) :
    electionMixedAnchorHistogramValue vertices cycles permutation sizes positive atlas tag anchor inventory
        (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag selected) =
      electionMixedAnchorCoefficient vertices permutation anchor inventory
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected) :=
  fiber_constant_integer_value_at _ _
    (election_mixed_anchor_histogram_ENTIRE_actual_weight_constant vertices cycles permutation sizes positive atlas tag respects anchor inventory) selected

/-- ENTIRE original mixed signed dictionary recurrence grouped by ALL
anchored cycle histograms with EXACT remaining-cycle binomial factors. -/
theorem election_mixed_source_ENTIRE_original_anchor_cycle_histogram_recurrence {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (classes : FiniteListing C)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory =
      ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst) classes
        (fun i => tag i.val)).elements.map (fun counts =>
          (classes.elements.map (fun c =>
            (Binomial (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
              (fun i => tag i.val) c).elements.length (counts c).val : Int))).prod *
            electionMixedAnchorHistogramValue vertices cycles permutation sizes positive atlas tag anchor inventory counts)).sum := by
  let labels := cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor
  have values : ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
      (electionMixedAnchorCoefficient vertices permutation anchor inventory)).sum =
    ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
      electionMixedAnchorHistogramValue vertices cycles permutation sizes positive atlas tag anchor inventory
        (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag (labels.forward selected)))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have original := election_mixed_anchor_histogram_ENTIRE_actual_value_at vertices cycles permutation sizes positive atlas tag respects
      anchor inventory (labels.forward selected)
    rw [labels.left_inverse] at original
    exact original.symm
  exact (election_mixed_source_ENTIRE_original_anchor_coefficient_sum vertices permutation anchor inventory).trans
    (values.trans (cycle_atlas_anchored_histogram_integer_sum vertices cycles classes permutation sizes positive atlas anchor tag
      (electionMixedAnchorHistogramValue vertices cycles permutation sizes positive atlas tag anchor inventory)))

/-- Complete original source-key recurrence on actual cycle-LENGTH
histograms. Both ordinary/marked recursive branches and all header keys
are retained; the distinguished input cycle is removed exactly once. -/
theorem election_mixed_source_ENTIRE_original_anchor_cycle_length_histogram_recurrence {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory =
      ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
        (cycleLengthClassListing cycles sizes) (fun i => cycleLengthTag sizes i.val)).elements.map (fun counts =>
          ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
            (Binomial (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
              (fun i => cycleLengthTag sizes i.val) c).elements.length (counts c).val : Int))).prod *
            electionMixedAnchorHistogramValue vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) anchor inventory counts)).sum :=
  election_mixed_source_ENTIRE_original_anchor_cycle_histogram_recurrence vertices cycles (cycleLengthClassListing cycles sizes)
    permutation sizes positive atlas (cycleLengthTag sizes) (cycle_length_tag_respects sizes) anchor inventory


/-- A nondivisible occupied input cycle has no physical anchor partition
in EITHER color. Thus the entire mixed source coefficient is zero. -/
theorem election_mixed_anchor_period_ENTIRE_incompatible_cycle_zero {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (inventory : Nat → Nat) (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (i : SelectedCycleIndex permutation sizes positive atlas selected.val) (missing : ¬ length+1 ∣ sizes i.val) :
    electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected length = 0 := by
  have absent : ¬ ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val :=
    fun all => missing (all i)
  unfold electionMixedAnchorPeriodCoefficient
  rw [selected_single_orbit_content_total vertices cycles permutation sizes positive atlas anchor selected length,
    election_selected_marked_orbit_ENTIRE_original_cycle_content_total vertices cycles permutation sizes positive atlas anchor selected length]
  unfold selectedSingleOrbitContent electionSelectedMarkedCycleContent
  rw [ite_eq_right absent,ite_eq_right absent]
  simp only [Int.natCast_zero,Int.zero_mul,Int.neg_zero,Int.sub_zero]

/-- The literal source loop bounds its positive period by the actual
anchor cycle L, and skips precisely its nondivisors. All discarded
original graph/header fibers are proved zero before truncation. -/
theorem election_mixed_anchor_coefficient_ENTIRE_original_divisor_sum {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (inventory : Nat → Nat) (selected : AnchoredInvariantSelection permutation anchor) :
    electionMixedAnchorCoefficient vertices permutation anchor inventory selected =
      IntPrefixSum (sizes (atlas.labels.forward anchor).fst) (fun length =>
        if length+1 ∣ sizes (atlas.labels.forward anchor).fst then
          electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected length else 0) := by
  let anchorLength := sizes (atlas.labels.forward anchor).fst
  let weight := electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected
  have zero : ∀ length,¬ length+1 ∣ anchorLength → weight length=0 := fun length missing =>
    election_mixed_anchor_period_ENTIRE_incompatible_cycle_zero vertices cycles permutation sizes positive atlas anchor inventory
      selected length (selectedAnchorCycle permutation sizes positive atlas anchor selected) missing
  have truncated := int_prefix_sum_truncate weight anchorLength (subtypeListing vertices selected.val.val).elements.length
    (selected_anchor_cycle_length_bound vertices permutation sizes positive atlas anchor selected) (by
      intro length lower _
      apply zero length
      intro divides
      have below := Nat.le_of_dvd (positive (atlas.labels.forward anchor).fst) divides
      omega)
  refine truncated.trans ?_
  apply congrArg (IntPrefixSum anchorLength)
  funext length
  by_cases divides : length+1 ∣ anchorLength
  · rw [ite_eq_left divides]
  · rw [ite_eq_right divides,zero length divides]

/-- Entire physical support row is restricted exactly to the selected
input cycles divisible by this period. BOTH source colors and ALL child
keys survive; omitted supports have empty original partition fibers. -/
theorem election_mixed_anchor_period_ENTIRE_divisible_support_sum {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (inventory : Nat → Nat) (length : Nat) :
    ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
      electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected length)).sum =
    ((subtypeListing (anchoredInvariantSelectionListing vertices permutation anchor)
      (fun selected => ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val)).elements.map
        (fun selected => electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected.val length)).sum := by
  let supports := anchoredInvariantSelectionListing vertices permutation anchor
  let compatible := fun selected : AnchoredInvariantSelection permutation anchor =>
    ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val
  let weight := fun selected => electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected length
  refine Eq.trans ?_ (weighted_subtype_sum_integer supports compatible weight).symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  by_cases divides : compatible selected
  · rw [ite_eq_left divides]
  · rw [ite_eq_right divides]
    have witness : ∃ i : SelectedCycleIndex permutation sizes positive atlas selected.val,¬ length+1 ∣ sizes i.val := by
      apply Classical.byContradiction
      intro absent
      apply divides
      intro i
      apply Classical.byContradiction
      intro missing
      exact absent ⟨i,missing⟩
    obtain ⟨i,missing⟩ := witness
    exact election_mixed_anchor_period_ENTIRE_incompatible_cycle_zero vertices cycles permutation sizes positive atlas
      anchor inventory selected length i missing

/-- ENTIRE original mixed signed dictionary in the literal source loop
order: positive period 1..L, divisor test, then EVERY compatible anchored
cycle support. No finite prefix, assumed grammar or ordinary-only filter. -/
theorem election_mixed_source_ENTIRE_original_period_first_divisible_support_recursion {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory =
      IntPrefixSum (sizes (atlas.labels.forward anchor).fst) (fun length =>
        if length+1 ∣ sizes (atlas.labels.forward anchor).fst then
          ((subtypeListing (anchoredInvariantSelectionListing vertices permutation anchor)
            (fun selected => ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val,length+1 ∣ sizes i.val)).elements.map
              (fun selected => electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected.val length)).sum
        else 0) := by
  let supports := anchoredInvariantSelectionListing vertices permutation anchor
  let anchorLength := sizes (atlas.labels.forward anchor).fst
  have rows : (supports.elements.map (electionMixedAnchorCoefficient vertices permutation anchor inventory)).sum =
      (supports.elements.map (fun selected => IntPrefixSum anchorLength (fun length =>
        if length+1 ∣ anchorLength then electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected length else 0))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact election_mixed_anchor_coefficient_ENTIRE_original_divisor_sum vertices cycles permutation sizes positive atlas anchor inventory selected
  refine (election_mixed_source_ENTIRE_original_anchor_coefficient_sum vertices permutation anchor inventory).trans (rows.trans ?_)
  have exchange := sum_map_exchange_integer supports.elements (finListing anchorLength).elements
    (fun selected length => if length.val+1 ∣ anchorLength then
      electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected length.val else 0)
  refine exchange.trans ?_
  unfold IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  by_cases divides : length.val+1 ∣ anchorLength
  · dsimp only [anchorLength] at divides ⊢
    simp only [ite_eq_left divides]
    exact election_mixed_anchor_period_ENTIRE_divisible_support_sum vertices cycles permutation sizes positive atlas anchor inventory length.val
  · dsimp only [anchorLength] at divides ⊢
    simp only [ite_eq_right divides,sum_map_zero_integer]


/-- The entire mixed period coefficient is constant on equal anchored
input-cycle histograms, including its TWO different recursive keys. -/
theorem election_mixed_anchor_period_coefficient_ENTIRE_original_histogram {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V) (inventory : Nat → Nat)
    (first second : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first) =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second)) :
    electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory first length =
      electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory second length :=
  election_mixed_anchor_period_coefficient_ENTIRE_original_relabel vertices permutation
    (anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same)
    (anchored_cycle_histogram_conjugacy_commutes cycles permutation sizes positive atlas tag respects anchor first second same)
    anchor inventory (anchored_cycle_histogram_conjugacy_fixes cycles permutation sizes positive atlas tag respects anchor first second same)
    first second (anchored_cycle_histogram_conjugacy_selected cycles permutation sizes positive atlas tag respects anchor first second same) length

noncomputable def electionMixedAnchorPeriodHistogramValue {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (anchor : V) (inventory : Nat → Nat) (length : Nat) :
    FiberSelectionVector (remainingCycleListing cycles (atlas.labels.forward anchor).fst) (fun i => tag i.val) → Int :=
  fiberConstantIntegerValue (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag)
    (fun selected => electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected) length)

/-- The histogram value is proved equal to EVERY independently supplied
original physical support row; the representative is not a premise. -/
theorem election_mixed_anchor_period_histogram_ENTIRE_actual_value_at {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V) (inventory : Nat → Nat)
    (length : Nat) (selected : UnrootedAnchorBlock I (atlas.labels.forward anchor).fst) :
    electionMixedAnchorPeriodHistogramValue vertices cycles permutation sizes positive atlas tag anchor inventory length
        (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag selected) =
      electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected) length := by
  apply fiber_constant_integer_value_at _ _ _ selected
  intro first second same
  apply election_mixed_anchor_period_coefficient_ENTIRE_original_histogram vertices cycles permutation sizes positive atlas tag respects anchor inventory
  rw [(cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).right_inverse first,
    (cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).right_inverse second]
  exact same

/-- All original physical supports in this fixed period row regroup
with the exact remaining-cycle binomial multiplicities. -/
theorem election_mixed_anchor_period_ENTIRE_actual_cycle_histogram_sum {I : Type w} {C : Type z}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (classes : FiniteListing C)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j,tag i=tag j → sizes i=sizes j) (anchor : V) (inventory : Nat → Nat) (length : Nat) :
    ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
      electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected length)).sum =
      ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst) classes
        (fun i => tag i.val)).elements.map (fun counts =>
          (classes.elements.map (fun c =>
            (Binomial (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
              (fun i => tag i.val) c).elements.length (counts c).val : Int))).prod *
            electionMixedAnchorPeriodHistogramValue vertices cycles permutation sizes positive atlas tag anchor inventory length counts)).sum := by
  let labels := cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor
  have values : ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
      electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selected length)).sum =
    ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
      electionMixedAnchorPeriodHistogramValue vertices cycles permutation sizes positive atlas tag anchor inventory length
        (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag (labels.forward selected)))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have original := election_mixed_anchor_period_histogram_ENTIRE_actual_value_at vertices cycles permutation sizes positive atlas tag respects
      anchor inventory length (labels.forward selected)
    rw [labels.left_inverse] at original
    exact original.symm
  exact values.trans (cycle_atlas_anchored_histogram_integer_sum vertices cycles classes permutation sizes positive atlas anchor tag
    (electionMixedAnchorPeriodHistogramValue vertices cycles permutation sizes positive atlas tag anchor inventory length))

/-- ENTIRE original mixed dictionary in source period-first order and
actual input cycle-LENGTH multisets, with the literal divisor guard and
EXACT binomial multiplicities after removing the anchor cycle ONCE.
Each coefficient equals its full original two-color graph/header row. -/
theorem election_mixed_source_ENTIRE_original_period_first_cycle_length_histogram_recursion {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory =
      IntPrefixSum (sizes (atlas.labels.forward anchor).fst) (fun length =>
        if length+1 ∣ sizes (atlas.labels.forward anchor).fst then
          ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
            (cycleLengthClassListing cycles sizes) (fun i => cycleLengthTag sizes i.val)).elements.map (fun counts =>
              ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
                (Binomial (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
                  (fun i => cycleLengthTag sizes i.val) c).elements.length (counts c).val : Int))).prod *
                electionMixedAnchorPeriodHistogramValue vertices cycles permutation sizes positive atlas
                  (cycleLengthTag sizes) anchor inventory length counts)).sum
        else 0) := by
  refine (election_mixed_source_ENTIRE_original_period_first_divisible_support_recursion vertices cycles permutation sizes positive atlas
    anchor inventory).trans ?_
  apply int_prefix_sum_congr
  intro length _
  by_cases divides : length+1 ∣ sizes (atlas.labels.forward anchor).fst
  · rw [ite_eq_left divides,ite_eq_left divides,
      ← election_mixed_anchor_period_ENTIRE_divisible_support_sum vertices cycles permutation sizes positive atlas anchor inventory length]
    exact election_mixed_anchor_period_ENTIRE_actual_cycle_histogram_sum vertices cycles (cycleLengthClassListing cycles sizes)
      permutation sizes positive atlas (cycleLengthTag sizes) (cycle_length_tag_respects sizes) anchor inventory length
  · rw [ite_eq_right divides,ite_eq_right divides]

end ReducibleFlow.Formal

/-! FR736: ENTIRE original mixed signed stock joined to exact quotient V_all-minus-ordinary masses, BOTH recursive physical stocks and literal last-anchor/Vp/divisor/Vdiv/_ms_subs/_ms_choice/gamma/complement source-word counting recurrence. Sparse dictionary/cache execution and V_all source evaluators remain open. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionNumericAllValidStrongCount (profile : NumericCycleProfile) : Nat :=
  actualAllValidStrongFixedNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

theorem election_all_valid_strong_ENTIRE_numeric_profile_model {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    actualAllValidStrongFixedNumber vertices permutation=electionNumericAllValidStrongCount profile :=
  actual_all_valid_strong_fixed_number_ENTIRE_relabel vertices (numericCycleProfileVertexListing profile)
    (numericCycleProfileSourceLabels vertices permutation profile same) permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same)

noncomputable def electionNumericMixedSourceStock (profile : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  electionMixedSignedSourceContent (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory

theorem election_mixed_source_ENTIRE_numeric_profile_model {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (inventory : Nat → Nat) :
    electionMixedSignedSourceContent vertices permutation inventory=electionNumericMixedSourceStock profile inventory :=
  election_mixed_source_ENTIRE_original_relabel vertices (numericCycleProfileVertexListing profile)
    (numericCycleProfileSourceLabels vertices permutation profile same) permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same) inventory

/-- Marked single-orbit content retains the actual unpointed all-valid
quotient graph class. There is no unit-cycle or fixed-header guard. -/
noncomputable def electionNumericMarkedSingleOrbitContent (profile : NumericCycleProfile) (length : Nat) : Int :=
  if NumericCycleProfileDivisible profile (length+1) then
    ((length+1)^(numericCycleProfileCycleCount profile-1) : Nat) *
      (electionNumericAllValidStrongCount (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) : Int) -
      (singleOrbitContentCell numericFixedHeaderTable profile length : Int)
  else 0

/-- The actual marked original graph/header orbit stock is precisely
phase times the complete quotient V_all count minus the ordinary stock. -/
theorem election_exact_marked_orbit_ENTIRE_numeric_quotient_model {V : Type} {I : Type}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity)
    (length : Nat) (anchor : V) :
    electionExactMarkedOrbitContent vertices permutation length anchor=electionNumericMarkedSingleOrbitContent profile length := by
  unfold electionNumericMarkedSingleOrbitContent
  by_cases divisible : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divisible]
    have divides := (numeric_cycle_profile_divisible_model cycles sizes profile same (length+1)).mp divisible
    let witness := (atlas.labels.forward anchor).fst
    let offsets := normalizedCycleOffsets cycles witness sizes length
    let normalized := normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides
    have content := election_exact_marked_orbit_ENTIRE_original_phase_content vertices permutation length offsets normalized anchor
    have ordinary := exact_single_orbit_number_normalized_formula vertices permutation length offsets normalized anchor
    have quotient := numeric_normalized_return_quotient_profile cycles witness sizes positive length divides profile same
    have vall := election_all_valid_strong_ENTIRE_numeric_profile_model (returnCycleVertexListing offsets)
      (returnCyclePermutation offsets) (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) quotient
    have originalOrdinary := numeric_single_orbit_content_table_model vertices permutation profile
      ((permutation_orbit_inventory_atlas vertices cycles permutation sizes positive atlas).trans same) length anchor
    have cycleCount := numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same
    rw [Int.mul_sub] at content
    have ordinaryProduct :
        (((length+1)^(cycles.elements.length-1) : Nat) : Int) *
          (finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing offsets) (returnCyclePermutation offsets)⟩ : Int) =
            (singleOrbitContentCell numericFixedHeaderTable profile length : Int) := by
      rw [←Int.natCast_mul,←ordinary,originalOrdinary]
    rw [ordinaryProduct,vall,←cycleCount] at content
    exact content
  · rw [ite_eq_right divisible]
    have incompatible : ∃ i,¬ length+1 ∣ sizes i := by
      apply Classical.byContradiction
      intro absent
      apply divisible
      apply (numeric_cycle_profile_divisible_model cycles sizes profile same (length+1)).mpr
      intro i
      apply Classical.byContradiction
      intro missing
      exact absent ⟨i,missing⟩
    obtain ⟨i,missing⟩ := incompatible
    let vertex := atlas.labels.backward (cyclicAtlasOrigin sizes positive i)
    have returns := (cycle_atlas_exact_period atlas vertex).2.1
    change (permutation.power (sizes (atlas.labels.forward
      (atlas.labels.backward (cyclicAtlasOrigin sizes positive i))).fst)).forward vertex=vertex at returns
    rw [atlas.labels.right_inverse] at returns
    exact election_exact_marked_orbit_ENTIRE_nondvd_empty vertices permutation length anchor vertex (sizes i) returns missing


/-- Full original marked single-orbit stock on any physical action with
this inventory, with no anchor or return-base alignment premise. -/
theorem election_exact_marked_orbit_ENTIRE_numeric_profile_model {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (length : Nat) (anchor : V) :
    electionExactMarkedOrbitContent vertices permutation length anchor=electionNumericMarkedSingleOrbitContent profile length :=
  election_exact_marked_orbit_ENTIRE_numeric_quotient_model vertices (numericCycleProfileIndexListing profile) permutation
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    ⟨numericCycleProfileSourceLabels vertices permutation profile same,
      numeric_cycle_profile_source_labels_commutes vertices permutation profile same⟩
    profile (numeric_cycle_profile_index_inventory profile) length anchor

noncomputable def electionNumericMixedAnchorPeriodCell (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) (length : Nat) : Int :=
  -((singleOrbitContentCell numericFixedHeaderTable selected length : Int) *
    (if 0<inventory (length+1) then electionNumericMixedSourceStock remainder
      (removeOrbitInventory inventory (length+1)) else 0)) -
    electionNumericMarkedSingleOrbitContent selected length * electionNumericMixedSourceStock remainder inventory

/-- Both complete source child stocks and actual marked/ordinary graph
masses are joined to independent physical support inventories. -/
theorem election_mixed_anchor_period_ENTIRE_numeric_cell {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V)
    (selection : AnchoredInvariantSelection permutation anchor) (selected remainder : NumericCycleProfile)
    (selectedInventory : PermutationOrbitInventory (subtypeListing vertices selection.val.val)
      (invariantSubsetPermutation permutation selection.val)=selected.multiplicity)
    (remainderInventory : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selection.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selection.val))=remainder.multiplicity)
    (inventory : Nat → Nat) (length : Nat) :
    electionMixedAnchorPeriodCoefficient vertices permutation anchor inventory selection length =
      electionNumericMixedAnchorPeriodCell selected remainder inventory length := by
  unfold electionMixedAnchorPeriodCoefficient electionNumericMixedAnchorPeriodCell
  rw [numeric_single_orbit_content_table_model (subtypeListing vertices selection.val.val)
      (invariantSubsetPermutation permutation selection.val) selected selectedInventory length ⟨anchor,selection.property⟩,
    election_exact_marked_orbit_ENTIRE_numeric_profile_model (subtypeListing vertices selection.val.val)
      (invariantSubsetPermutation permutation selection.val) selected selectedInventory length ⟨anchor,selection.property⟩,
    election_mixed_source_ENTIRE_numeric_profile_model (subtypeListing vertices (fun v => ¬ selection.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selection.val))
      remainder remainderInventory inventory,
    election_mixed_source_ENTIRE_numeric_profile_model (subtypeListing vertices (fun v => ¬ selection.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selection.val))
      remainder remainderInventory (removeOrbitInventory inventory (length+1))]

theorem election_numeric_mixed_period_histogram_ENTIRE_actual_value_at_vector (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (vector : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor)) (inventory : Nat → Nat) (length : Nat) :
    electionMixedAnchorPeriodHistogramValue (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile)
      (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (fun index => index.fst)
      (numericCycleAnchorVertex profile anchor) inventory length
      ((numericAnchorHistogramVectorLabels profile anchor).forward vector) =
        electionNumericMixedAnchorPeriodCell
          (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
          (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) inventory length := by
  obtain ⟨selected,same⟩ := anchored_cycle_histogram_surjective (numericCycleProfileIndexListing profile) anchor
    (fun index => index.fst) ((numericAnchorHistogramVectorLabels profile anchor).forward vector)
  rw [←same]
  refine (election_mixed_anchor_period_histogram_ENTIRE_actual_value_at (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (fun index => index.fst)
    (fun _ _ equal => congrArg Fin.val equal) (numericCycleAnchorVertex profile anchor) inventory length selected).trans ?_
  exact election_mixed_anchor_period_ENTIRE_numeric_cell (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) (numericCycleAnchorVertex profile anchor) (numericAnchoredCycleSelection profile anchor selected)
    _ _ (numeric_anchored_selected_permutation_inventory profile anchor vector selected same)
    (numeric_anchored_remainder_permutation_inventory profile anchor vector selected same) inventory length

/-- ENTIRE original mixed stock in source period-FIRST order on actual
numeric multiplicity vectors, with exact anchor removal/binomials and
BOTH complete child stocks. The unpointed quotient count is original V_all. -/
theorem election_numeric_mixed_source_ENTIRE_anchored_period_vector_recursion (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (inventory : Nat → Nat) :
    electionNumericMixedSourceStock profile inventory =
      IntPrefixSum anchor.fst.val (fun length => if length+1 ∣ anchor.fst.val then
        ((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun vector =>
          numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector *
            electionNumericMixedAnchorPeriodCell
              (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
              (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
              inventory length)).sum else 0) := by
  have recurrence := election_mixed_source_ENTIRE_original_period_first_divisible_support_recursion
    (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
    (numericCycleAnchorVertex profile anchor) inventory
  have anchorLength : numericCycleProfileIndexLength profile
      ((numericCycleProfileAtlas profile).labels.forward (numericCycleAnchorVertex profile anchor)).fst=anchor.fst.val := rfl
  rw [anchorLength] at recurrence
  refine recurrence.trans ?_
  apply int_prefix_sum_congr
  intro length _
  by_cases divides : length+1 ∣ anchor.fst.val
  · rw [ite_eq_left divides,ite_eq_left divides,
      ←election_mixed_anchor_period_ENTIRE_divisible_support_sum (numericCycleProfileVertexListing profile)
        (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
        (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (numericCycleAnchorVertex profile anchor) inventory length]
    refine (election_mixed_anchor_period_ENTIRE_actual_cycle_histogram_sum (numericCycleProfileVertexListing profile)
      (numericCycleProfileIndexListing profile) (finListing (profile.bound+1)) (numericCycleProfilePermutation profile)
      (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
      (fun index => index.fst) (fun _ _ equal => congrArg Fin.val equal) (numericCycleAnchorVertex profile anchor) inventory length).trans ?_
    exact numeric_anchor_vector_histogram_sum profile anchor
      (electionMixedAnchorPeriodHistogramValue (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile)
        (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
        (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (fun index => index.fst)
        (numericCycleAnchorVertex profile anchor) inventory length)
      (fun vector => electionNumericMixedAnchorPeriodCell
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) inventory length)
      (fun vector => election_numeric_mixed_period_histogram_ENTIRE_actual_value_at_vector profile anchor vector inventory length)
  · rw [ite_eq_right divides,ite_eq_right divides]


theorem election_numeric_mixed_stock_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) (inventory : Nat → Nat) :
    electionNumericMixedSourceStock first inventory=electionNumericMixedSourceStock second inventory :=
  election_mixed_source_ENTIRE_numeric_profile_model (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same) inventory

theorem election_numeric_all_valid_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) :
    electionNumericAllValidStrongCount first=electionNumericAllValidStrongCount second :=
  election_all_valid_strong_ENTIRE_numeric_profile_model (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same)

/-- Total word adapters are counts of the ENTIRE original physical
stocks; they do not assert correctness of the source V_all evaluator. -/
noncomputable def electionMixedSourceWordStock (word : List Nat) (inventory : Nat → Nat) : Int :=
  if positive : ∀ length,length ∈ word → 0<length then
    electionNumericMixedSourceStock (standaloneUnlabeledWordProfile word positive) inventory else 0

noncomputable def electionAllValidSourceWordCount (word : List Nat) : Nat :=
  if positive : ∀ length,length ∈ word → 0<length then
    electionNumericAllValidStrongCount (standaloneUnlabeledWordProfile word positive) else 0

noncomputable def electionOrdinarySourceWordContent (period : Nat) (gamma : List Nat) : Int :=
  if positive : ∀ length,length ∈ gamma → 0<length then standaloneUnlabeledContentNative period gamma positive else 0

noncomputable def electionMarkedSourceWordContent (period : Nat) (gamma : List Nat) : Int :=
  (period^(gamma.length-1) : Nat) * (electionAllValidSourceWordCount gamma : Int) -
    electionOrdinarySourceWordContent period gamma

theorem election_mixed_source_word_ENTIRE_numeric_profile (profile : NumericCycleProfile) (inventory : Nat → Nat) :
    electionMixedSourceWordStock (unrestrictedCycleProfileWord profile) inventory=electionNumericMixedSourceStock profile inventory := by
  unfold electionMixedSourceWordStock
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  exact election_numeric_mixed_stock_ENTIRE_profile_invariant _ profile
    (funext (unrestricted_profile_word_multiplicity profile)) inventory

theorem election_all_valid_source_word_ENTIRE_numeric_profile (profile : NumericCycleProfile) :
    electionAllValidSourceWordCount (unrestrictedCycleProfileWord profile)=electionNumericAllValidStrongCount profile := by
  unfold electionAllValidSourceWordCount
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  exact election_numeric_all_valid_ENTIRE_profile_invariant _ profile
    (funext (unrestricted_profile_word_multiplicity profile))

/-- Literal _eq_content on the whole quotient tuple is the protected
ordinary graph coefficient, including its absent-unit zero branch. -/
theorem election_ordinary_source_word_ENTIRE_quotient_cell (profile : NumericCycleProfile) (length : Nat)
    (divisible : NumericCycleProfileDivisible profile (length+1)) :
    electionOrdinarySourceWordContent (length+1)
      (unrestrictedCycleProfileWord (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))) =
        (singleOrbitContentCell numericFixedHeaderTable profile length : Int) := by
  unfold electionOrdinarySourceWordContent
  rw [dite_eq_left (unrestricted_profile_word_positive _)]
  have cell := standalone_unlabeled_quotient_content_native profile length divisible
    (standalone_unlabeled_quotient_content_positive_word profile length divisible)
  simpa only [standalone_unlabeled_quotient_word_native profile (length+1) (Nat.zero_lt_succ length) divisible] using cell

/-- The actual complete gamma tuple gives the marked phase/V_all-minus-
ordinary coefficient, with no fixed-point guard on its source count. -/
theorem election_marked_source_word_ENTIRE_quotient_cell (profile : NumericCycleProfile) (length : Nat)
    (divisible : NumericCycleProfileDivisible profile (length+1)) :
    electionMarkedSourceWordContent (length+1)
      (unrestrictedCycleProfileWord (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))) =
        electionNumericMarkedSingleOrbitContent profile length := by
  have quotientLength : (unrestrictedCycleProfileWord
      (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))).length=numericCycleProfileCycleCount profile := by
    rw [←standalone_unlabeled_quotient_word_native profile (length+1) (Nat.zero_lt_succ length) divisible,
      standalone_unlabeled_quotient_word_length,standalone_unlabeled_profile_word_cycle_count]
  unfold electionMarkedSourceWordContent electionNumericMarkedSingleOrbitContent
  rw [ite_eq_left divisible,quotientLength,election_all_valid_source_word_ENTIRE_numeric_profile,
    election_ordinary_source_word_ENTIRE_quotient_cell profile length divisible]

noncomputable def electionMixedSourceWordPeriodCell (period largest : Nat) (selected remainder : List Nat)
    (inventory : Nat → Nat) : Int :=
  let gamma := standaloneUnlabeledGamma period largest selected;
  -(electionOrdinarySourceWordContent period gamma *
    (if 0<inventory period then electionMixedSourceWordStock remainder (removeOrbitInventory inventory period) else 0)) -
    electionMarkedSourceWordContent period gamma * electionMixedSourceWordStock remainder inventory

/-- Literal gamma division/sort, ORIGINAL complement tuple and both
complete recursive source keys agree on EVERY compatible vector. -/
theorem election_mixed_source_word_period_ENTIRE_actual_vector_cell (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (vector : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor)) (length : Nat)
    (divisible : NumericCycleProfileDivisible
      (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) (length+1))
    (inventory : Nat → Nat) :
    electionMixedSourceWordPeriodCell (length+1) anchor.fst.val
      (standaloneUnlabeledVectorWord (numericAnchorIndexRemainder profile anchor) vector)
      (unrestrictedCycleProfileWord (numericAnchoredRemainderProfile profile anchor.fst.val
        (numeric_anchor_index_cycle_present profile anchor) vector)) inventory =
    electionNumericMixedAnchorPeriodCell
      (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
      (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) inventory length := by
  unfold electionMixedSourceWordPeriodCell electionNumericMixedAnchorPeriodCell
  dsimp only
  rw [standalone_unlabeled_anchored_gamma_native profile anchor vector length divisible,
    election_ordinary_source_word_ENTIRE_quotient_cell _ length divisible,
    election_marked_source_word_ENTIRE_quotient_cell _ length divisible,
    election_mixed_source_word_ENTIRE_numeric_profile,election_mixed_source_word_ENTIRE_numeric_profile]

/-- Divisibility can be tested on EVERY occupied length, independently
of the numeric representation's chosen finite bound. -/
theorem election_numeric_profile_ENTIRE_divisible_occupied (profile : NumericCycleProfile) (period : Nat) :
    NumericCycleProfileDivisible profile period ↔ ∀ length,0<profile.multiplicity length → period ∣ length := by
  constructor
  · intro divisible length occupied
    have within : length<profile.bound+1 := by
      by_cases before : length≤profile.bound
      · omega
      · have zero := profile.outside length (by omega)
        omega
    exact divisible ⟨length,within⟩ occupied
  · intro divisible length occupied
    exact divisible length.val occupied

/-- Exact source Vdiv criterion: the anchor period divides L, and ALL
selected remaining cycle digits at excluded lengths are zero. -/
theorem election_numeric_anchored_profile_ENTIRE_divisible_selection (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (vector : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor)) (period : Nat) :
    NumericCycleProfileDivisible
      (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) period ↔
        period ∣ anchor.fst.val ∧ StandaloneUnlabeledDivisibleSelection (numericAnchorIndexRemainder profile anchor) period vector := by
  let previous := numericAnchorIndexRemainder profile anchor
  let selected := numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector
  have multiplicity (target : Nat) : selected.multiplicity target = singletonOrbitInventory anchor.fst.val target +
      numericCycleSelectionMultiplicity previous vector target := by
    change numericCycleSelectionMultiplicity profile (numericCycleAnchorSelection profile anchor.fst.val
      (numeric_anchor_index_cycle_present profile anchor)) target + numericCycleSelectionMultiplicity previous vector target = _
    rw [congrFun (numeric_cycle_anchor_selection_inventory profile anchor.fst.val
      (numeric_anchor_index_cycle_present profile anchor)) target]
  rw [election_numeric_profile_ENTIRE_divisible_occupied]
  constructor
  · intro divisible
    constructor
    · apply divisible anchor.fst.val
      rw [multiplicity]
      simp only [singletonOrbitInventory,ite_true]
      omega
    · intro length excluded
      by_cases empty : (vector length).val=0
      · exact empty
      · have occupied : 0<selected.multiplicity length.val := by
          rw [multiplicity,numeric_cycle_selection_multiplicity_at]
          omega
        exact False.elim (excluded (Nat.dvd_iff_mod_eq_zero.mp (divisible length.val occupied)))
  · rintro ⟨anchorFits,allowed⟩ target occupied
    rw [multiplicity] at occupied
    by_cases isAnchor : anchor.fst.val=target
    · exact isAnchor ▸ anchorFits
    · have chosen : 0<numericCycleSelectionMultiplicity previous vector target := by
        simp only [singletonOrbitInventory,ite_eq_right isAnchor,Nat.zero_add] at occupied
        exact occupied
      have within : target≤previous.bound := by
        by_cases fits : target≤previous.bound
        · exact fits
        · have zero := numeric_cycle_selection_multiplicity_outside previous vector target (by omega)
          omega
      let index : Fin (previous.bound+1) := ⟨target,by omega⟩
      have positive := (numeric_cycle_selection_multiplicity_at previous vector index).symm ▸ chosen
      apply Nat.dvd_iff_mod_eq_zero.mpr
      apply Classical.byContradiction
      intro excluded
      have zero := allowed index excluded
      omega

theorem election_numeric_mixed_period_cell_ENTIRE_incompatible_zero (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) (length : Nat) (missing : ¬ NumericCycleProfileDivisible selected (length+1)) :
    electionNumericMixedAnchorPeriodCell selected remainder inventory length=0 := by
  have ordinary : singleOrbitContentCell numericFixedHeaderTable selected length=0 := by
    unfold singleOrbitContentCell
    by_cases absent : selected.multiplicity (length+1)=0
    · rw [ite_eq_left absent]
    · rw [ite_eq_right absent,ite_eq_right missing]
  unfold electionNumericMixedAnchorPeriodCell electionNumericMarkedSingleOrbitContent
  rw [ordinary,ite_eq_right missing]
  simp only [Int.natCast_zero,Int.zero_mul,Int.neg_zero,Int.sub_zero]


/-- Exact _ms_subs(Vdiv), _ms_choice(Vp,U) and ORIGINAL Vp-minus-U
loop, now joined to BOTH complete mixed-source recursive graph stocks. -/
theorem election_numeric_mixed_period_ENTIRE_filtered_source_loop (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (length : Nat) (dividesAnchor : length+1 ∣ anchor.fst.val)
    (inventory : Nat → Nat) :
    ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord (length+1)
      (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)))).map (fun word =>
        (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)) word : Int) *
          electionMixedSourceWordPeriodCell (length+1) anchor.fst.val word
            (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)) word) inventory)).sum =
    ((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun vector =>
      numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector *
        electionNumericMixedAnchorPeriodCell
          (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
          (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
          inventory length)).sum := by
  have loops := standalone_unlabeled_source_filtered_full_vector_loop (numericAnchorIndexRemainder profile anchor)
    (length+1) (fun word remainder => electionMixedSourceWordPeriodCell (length+1) anchor.fst.val word remainder inventory)
  refine loops.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  by_cases allowed : StandaloneUnlabeledDivisibleSelection (numericAnchorIndexRemainder profile anchor) (length+1) vector
  · rw [ite_eq_left allowed]
    apply congrArg (fun scalar : Int => numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector * scalar)
    exact election_mixed_source_word_period_ENTIRE_actual_vector_cell profile anchor vector length
      ((election_numeric_anchored_profile_ENTIRE_divisible_selection profile anchor vector (length+1)).mpr ⟨dividesAnchor,allowed⟩) inventory
  · rw [ite_eq_right allowed]
    have missing : ¬ NumericCycleProfileDivisible
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) (length+1) :=
      fun fits => allowed ((election_numeric_anchored_profile_ENTIRE_divisible_selection profile anchor vector (length+1)).mp fits).2
    rw [election_numeric_mixed_period_cell_ENTIRE_incompatible_zero _ _ inventory length missing,Int.mul_zero]

/-- ENTIRE original mixed signed stock on its literal source word.
The actual last anchor/Vp, ascending positive divisor loop, Vdiv, EVERY
_ms_subs choice, ORIGINAL _ms_choice and complement, sorted/divided gamma,
ordinary/marked phase masses and BOTH complete child keys are retained.
This is the source counting recurrence; dictionary/cache execution is separate. -/
theorem election_mixed_source_ENTIRE_literal_last_anchor_multiset_recursion (profile : NumericCycleProfile)
    (nonempty : unrestrictedCycleProfileWord profile≠[]) (inventory : Nat → Nat) :
    electionMixedSourceWordStock (unrestrictedCycleProfileWord profile) inventory =
      let largest := (unrestrictedCycleProfileWord profile).getLast nonempty
      let previous := standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) [largest]
      ((List.range' 1 largest).map (fun period => if largest % period=0 then
        ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).map (fun word =>
          (standaloneUnlabeledMsChoice previous word : Int) * electionMixedSourceWordPeriodCell period largest word
            (standaloneUnlabeledMsSub previous word) inventory)).sum else 0)).sum := by
  let anchor := standaloneUnlabeledLastAnchor profile nonempty
  have native := election_numeric_mixed_source_ENTIRE_anchored_period_vector_recursion profile anchor inventory
  rw [election_mixed_source_word_ENTIRE_numeric_profile]
  have last : (unrestrictedCycleProfileWord profile).getLast nonempty=anchor.fst.val :=
    (standalone_unlabeled_last_anchor_literal profile nonempty).symm
  dsimp only
  rw [last,standalone_unlabeled_anchor_remainder_word]
  have rangeSum (n : Nat) (weight : Nat → Int) : IntPrefixSum n weight=((List.range n).map weight).sum := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [int_prefix_sum_succ,List.range_succ,List.map_append,List.sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,ih]
  rw [List.range'_eq_map_range,List.map_map]
  refine native.trans ?_
  rw [rangeSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  dsimp only [Function.comp_apply]
  have guards : (anchor.fst.val % (1+length)=0) ↔ length+1 ∣ anchor.fst.val := by
    rw [Nat.add_comm 1 length]
    exact Nat.dvd_iff_mod_eq_zero.symm
  by_cases divides : length+1 ∣ anchor.fst.val
  · rw [ite_eq_left divides,ite_eq_left (guards.mpr divides)]
    rw [Nat.add_comm 1 length]
    exact (election_numeric_mixed_period_ENTIRE_filtered_source_loop profile anchor length divides inventory).symm
  · rw [ite_eq_right divides,ite_eq_right (fun fits => divides (guards.mp fits))]


/-- Every literal positive sorted source tuple, rather than only a
chosen numeric profile representation, satisfies the original full
last-anchor/divisor/Vdiv/multiset TWO-branch counting recurrence. -/
theorem election_mixed_source_ENTIRE_all_positive_sorted_word_recursion (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·))
    (nonempty : word≠[]) (inventory : Nat → Nat) :
    electionMixedSourceWordStock word inventory =
      let largest := word.getLast?.getD 0
      let previous := standaloneUnlabeledMsSub word [largest]
      ((List.range' 1 largest).map (fun period => if largest % period=0 then
        ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).map (fun selected =>
          (standaloneUnlabeledMsChoice previous selected : Int) * electionMixedSourceWordPeriodCell period largest selected
            (standaloneUnlabeledMsSub previous selected) inventory)).sum else 0)).sum := by
  let profile := standaloneUnlabeledWordProfile word positive
  have canonical : unrestrictedCycleProfileWord profile=word :=
    (standalone_unlabeled_word_profile_sorted word positive).trans
      (List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
        (sorted_mass_list_ordered word) ordered (sorted_mass_list_permutation word))
  have inhabited : unrestrictedCycleProfileWord profile≠[] := fun empty => nonempty (canonical.symm.trans empty)
  have native := election_mixed_source_ENTIRE_literal_last_anchor_multiset_recursion profile inhabited inventory
  have last : (unrestrictedCycleProfileWord profile).getLast inhabited=word.getLast?.getD 0 := by
    have optional := congrArg (fun xs : List Nat => xs.getLast?.getD 0) canonical
    rw [List.getLast?_eq_some_getLast inhabited,Option.getD_some] at optional
    exact optional
  dsimp only at native
  rw [last,canonical] at native
  exact native

/-- The actual empty original source population gives exactly the
literal {():-1} coefficient, on EVERY complete unmarked key. -/
theorem election_mixed_source_word_ENTIRE_empty_dictionary (inventory : Nat → Nat) :
    electionMixedSourceWordStock [] inventory=if (fun _ => 0)=inventory then -1 else 0 := by
  unfold electionMixedSourceWordStock
  rw [dite_eq_left (by simp)]
  apply election_mixed_source_ENTIRE_original_empty_dictionary
  intro vertex
  exact Fin.elim0 vertex.fst.snd

end ReducibleFlow.Formal

/-! FR737: ENTIRE literal mixed source sparse dictionary body, both item branches/subtractive assignments/zero filtering, complete inventory/key inverses and unfuelled full original-stock evaluator with actual getters, positive sorted unique nonzero keys. Primitive V_all source evaluators, cache/assembly/Burnside/PROGRAM remain open. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The TWO literal item branches retain every child entry, including
zero values. Their positive masses are subtracted by the actual writer. -/
def electionMixedSourceItemTerms (ordinary marked : Int) (choice period : Nat) (entry : List Nat × Int) :
    FiniteWeightedTable (List Nat) :=
  (if ordinary=0 then [] else [(sortedMassList (entry.fst++[period]),(choice : Int)*ordinary*entry.snd)]) ++
    (if marked=0 then [] else [(entry.fst,(choice : Int)*marked*entry.snd)])

def electionMixedSourceDictionaryTerms (ordinary : Nat → List Nat → Int) (sources : List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) : FiniteWeightedTable (List Nat) :=
  if word=[] then [] else
    let largest := word.getLast?.getD 0
    let previous := standaloneUnlabeledMsSub word [largest]
    (List.range' 1 largest).flatMap (fun period => if largest % period=0 then
      (standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).flatMap (fun selected =>
        let gamma := standaloneUnlabeledGamma period largest selected
        let unmarked := ordinary period gamma
        let marked := (period^(gamma.length-1) : Nat)*sources gamma-unmarked
        if unmarked=0 ∧ marked=0 then [] else
          (blocks (standaloneUnlabeledMsSub previous selected)).flatMap
            (electionMixedSourceItemTerms unmarked marked (standaloneUnlabeledMsChoice previous selected) period)) else [])

/-- Literal get(default0)-choice*mass*b assignments, then the source's
complete zero-value dictionary filter. Empty input returns {():-1}. -/
def electionMixedSourceDictionaryRow (ordinary : Nat → List Nat → Int) (sources : List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) : FiniteWeightedTable (List Nat) :=
  if word=[] then [([],-1)] else weightedTableRemoveZeros
    ((electionMixedSourceDictionaryTerms ordinary sources blocks word).foldl (fun out entry =>
      standaloneCfgDictionaryWrite (entry.fst,standaloneCfgDictionaryRead out entry.fst-entry.snd) out) [])

theorem election_mixed_source_item_ENTIRE_observation (ordinary marked : Int) (choice period : Nat)
    (entry : List Nat × Int) (observe : List Nat → Int) :
    weightedTableObservation (electionMixedSourceItemTerms ordinary marked choice period entry) observe =
      (choice : Int)*ordinary*entry.snd*observe (sortedMassList (entry.fst++[period]))+
        (choice : Int)*marked*entry.snd*observe entry.fst := by
  by_cases first : ordinary=0 <;> by_cases second : marked=0 <;>
    simp [electionMixedSourceItemTerms,weightedTableObservation,first,second]

theorem election_source_dictionary_ENTIRE_subtract_observation
    (entries table : FiniteWeightedTable (List Nat)) (observe : List Nat → Int) :
    weightedTableObservation (entries.foldl (fun out entry => standaloneCfgDictionaryWrite
      (entry.fst,standaloneCfgDictionaryRead out entry.fst-entry.snd) out) table) observe =
        weightedTableObservation table observe-weightedTableObservation entries observe := by
  induction entries generalizing table with
  | nil => simp only [List.foldl_nil,weightedTableObservation,List.map_nil,List.sum_nil,Int.sub_zero]
  | cons head tail ih =>
    have assignment : standaloneCfgDictionaryWrite
        (head.fst,standaloneCfgDictionaryRead table head.fst-head.snd) table =
          weightedTableInsert (head.fst,-head.snd) table := by
      rw [Int.sub_eq_add_neg,standalone_cfg_dictionary_assignment_as_increment]
    rw [List.foldl_cons,ih,assignment,weighted_table_insert_observation]
    change weightedTableObservation table observe + -head.snd*observe head.fst-weightedTableObservation tail observe =
      weightedTableObservation table observe-(head.snd*observe head.fst+weightedTableObservation tail observe)
    rw [Int.neg_mul]
    omega

/-- The complete loop value retains the two distinct physical child-key
observations. All scalar-zero skips are removed only after proof. -/
def electionMixedSourceDictionaryLoopValue (ordinary : Nat → List Nat → Int) (sources : List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) (observe : List Nat → Int) : Int :=
  if word=[] then -observe [] else
    let largest := word.getLast?.getD 0
    let previous := standaloneUnlabeledMsSub word [largest];
    -((List.range' 1 largest).map (fun period => if largest % period=0 then
      ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).map (fun selected =>
        let gamma := standaloneUnlabeledGamma period largest selected
        let unmarked := ordinary period gamma
        let marked := (period^(gamma.length-1) : Nat)*sources gamma-unmarked
        (standaloneUnlabeledMsChoice previous selected : Int)*
          (unmarked*weightedTableObservation (blocks (standaloneUnlabeledMsSub previous selected))
            (fun child => observe (sortedMassList (child++[period])))+
          marked*weightedTableObservation (blocks (standaloneUnlabeledMsSub previous selected)) observe))).sum else 0)).sum

/-- EVERY actual child item and BOTH literal branches join their whole
observations, even when either or both source masses or child values vanish. -/
theorem election_mixed_source_items_ENTIRE_observation (ordinary marked : Int) (choice period : Nat)
    (table : FiniteWeightedTable (List Nat)) (observe : List Nat → Int) :
    weightedTableObservation (if ordinary=0 ∧ marked=0 then [] else
      table.flatMap (electionMixedSourceItemTerms ordinary marked choice period)) observe =
        (choice : Int)*(ordinary*weightedTableObservation table (fun child => observe (sortedMassList (child++[period])))+
          marked*weightedTableObservation table observe) := by
  by_cases both : ordinary=0 ∧ marked=0
  · rw [ite_eq_left both,both.1,both.2]
    simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.zero_mul,Int.zero_add,Int.mul_zero]
  · rw [ite_eq_right both]
    unfold weightedTableObservation
    rw [flat_map_weight_sum_integer]
    have terms := congrArg List.sum (List.map_congr_left (l := table) (fun entry _ =>
      election_mixed_source_item_ENTIRE_observation ordinary marked choice period entry observe))
    refine terms.trans ?_
    have factor (mass : Int) (value : List Nat → Int) :
        (table.map (fun entry => (choice : Int)*mass*entry.snd*value entry.fst)).sum =
          (choice : Int)*(mass*(table.map (fun entry => entry.snd*value entry.fst)).sum) := by
      simp only [Int.mul_assoc]
      rw [sum_map_mul_left_integer,sum_map_mul_left_integer]
    rw [sum_map_add_integer,Int.mul_add,
      factor ordinary (fun child => observe (sortedMassList (child++[period]))),factor marked observe]

/-- The literal dictionary's EVERY observation equals the complete
source loop. This includes both branches, overwrite collisions,
negative values, all zero skips and final dictionary zero filtering. -/
theorem election_mixed_source_dictionary_ENTIRE_whole_observation (ordinary : Nat → List Nat → Int)
    (sources : List Nat → Int) (blocks : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat) (observe : List Nat → Int) :
    weightedTableObservation (electionMixedSourceDictionaryRow ordinary sources blocks word) observe =
      electionMixedSourceDictionaryLoopValue ordinary sources blocks word observe := by
  unfold electionMixedSourceDictionaryRow electionMixedSourceDictionaryLoopValue
  by_cases empty : word=[]
  · rw [ite_eq_left empty,ite_eq_left empty]
    simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    exact Int.neg_one_mul _
  · rw [ite_eq_right empty,ite_eq_right empty,weighted_table_remove_zeros_observation,
      election_source_dictionary_ENTIRE_subtract_observation]
    change (0 : Int)-weightedTableObservation (electionMixedSourceDictionaryTerms ordinary sources blocks word) observe = _
    rw [Int.zero_sub]
    apply congrArg Int.neg
    unfold electionMixedSourceDictionaryTerms
    rw [ite_eq_right empty]
    unfold weightedTableObservation
    rw [flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro period _
    by_cases divides : word.getLast?.getD 0 % period=0
    · rw [ite_eq_left divides,ite_eq_left divides,flat_map_weight_sum_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      exact election_mixed_source_items_ENTIRE_observation _ _ _ _ _ observe
    · rw [ite_eq_right divides,ite_eq_right divides]
      rfl


theorem election_source_dictionary_ENTIRE_remove_zeros_unique (table : FiniteWeightedTable (List Nat))
    (unique : (table.map Prod.fst).Nodup) : ((weightedTableRemoveZeros table).map Prod.fst).Nodup := by
  induction table with
  | nil => exact List.nodup_nil
  | cons head tail ih =>
    obtain ⟨fresh,remaining⟩ := List.nodup_cons.mp unique
    by_cases zero : head.snd=0
    · rw [weightedTableRemoveZeros,ite_eq_left zero]
      exact ih remaining
    · rw [weightedTableRemoveZeros,ite_eq_right zero,List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,ih remaining⟩
      intro member
      obtain ⟨entry,present,same⟩ := List.mem_map.mp member
      have keeps := weighted_table_remove_zeros_preserves_key_property tail (fun key => key≠head.fst)
        (fun entry inside equal => fresh (List.mem_map.mpr ⟨entry,inside,equal⟩))
      exact keeps entry present same

theorem election_mixed_source_dictionary_ENTIRE_unique_keys (ordinary : Nat → List Nat → Int)
    (sources : List Nat → Int) (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) :
    ((electionMixedSourceDictionaryRow ordinary sources blocks word).map Prod.fst).Nodup := by
  unfold electionMixedSourceDictionaryRow
  by_cases empty : word=[]
  · rw [ite_eq_left empty]
    simp only [List.map_cons,List.map_nil,List.nodup_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self]
  · rw [ite_eq_right empty]
    exact election_source_dictionary_ENTIRE_remove_zeros_unique _
      (standalone_cfg_dictionary_subtraction_loop_unique _ [] List.nodup_nil)

theorem election_mixed_source_dictionary_ENTIRE_every_getter (ordinary : Nat → List Nat → Int)
    (sources : List Nat → Int) (blocks : List Nat → FiniteWeightedTable (List Nat)) (word key : List Nat) :
    standaloneCfgDictionaryRead (electionMixedSourceDictionaryRow ordinary sources blocks word) key =
      electionMixedSourceDictionaryLoopValue ordinary sources blocks word (fun child => if child=key then 1 else 0) := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
      (election_mixed_source_dictionary_ENTIRE_unique_keys ordinary sources blocks word)]
  exact election_mixed_source_dictionary_ENTIRE_whole_observation ordinary sources blocks word _

/-- The actual sorted ordinary header key has the full target inventory
iff that period is present and the child inventory removes it ONCE. -/
theorem election_source_sorted_period_key_ENTIRE_inventory_iff (child : List Nat) (period : Nat) (inventory : Nat → Nat) :
    (sortedMassList (child++[period])).count=inventory ↔
      0<inventory period ∧ child.count=removeOrbitInventory inventory period := by
  have counts (length : Nat) : (sortedMassList (child++[period])).count length=child.count length+[period].count length := by
    rw [(sorted_mass_list_permutation _).count_eq,List.count_append]
  constructor
  · intro same
    have full (length : Nat) : child.count length+[period].count length=inventory length :=
      (counts length).symm.trans (congrFun same length)
    have here := full period
    simp only [List.count_cons_self,List.count_nil] at here
    refine ⟨by omega,?_⟩
    funext length
    have value := full length
    by_cases equal : period=length
    · subst length
      simp only [List.count_cons_self,List.count_nil] at value
      simp only [removeOrbitInventory,ite_true]
      omega
    · simp only [List.count_cons_of_ne equal,List.count_nil,Nat.add_zero] at value
      simpa only [removeOrbitInventory,ite_eq_right equal] using value
  · rintro ⟨present,same⟩
    funext length
    rw [counts,congrFun same length]
    by_cases equal : period=length
    · subst length
      simp only [removeOrbitInventory,ite_true,List.count_cons_self,List.count_nil]
      omega
    · simp only [removeOrbitInventory,ite_eq_right equal,List.count_cons_of_ne equal,List.count_nil,Nat.add_zero]

noncomputable def electionSourceInventoryObservation (inventory : Nat → Nat) (key : List Nat) : Int :=
  if key.count=inventory then 1 else 0

/-- The sorted-key ordinary branch and the unchanged-key marked branch
retain precisely the two original full child inventories. No tuple
normalization or nonzero-child premise is assumed in this identity. -/
theorem election_source_sorted_period_key_ENTIRE_inventory_observation
    (table : FiniteWeightedTable (List Nat)) (period : Nat) (inventory : Nat → Nat) :
    weightedTableObservation table (fun child => electionSourceInventoryObservation inventory (sortedMassList (child++[period]))) =
      if 0<inventory period then weightedTableObservation table
        (electionSourceInventoryObservation (removeOrbitInventory inventory period)) else 0 := by
  unfold weightedTableObservation electionSourceInventoryObservation
  by_cases present : 0<inventory period
  · rw [ite_eq_left present]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    dsimp only
    have keys := election_source_sorted_period_key_ENTIRE_inventory_iff entry.fst period inventory
    by_cases same : entry.fst.count=removeOrbitInventory inventory period
    · rw [ite_eq_left same,ite_eq_left (keys.mpr ⟨present,same⟩)]
    · rw [ite_eq_right same,ite_eq_right (fun full => same (keys.mp full).2)]
  · rw [ite_eq_right present]
    have rows : table.map (fun entry => entry.snd *
        (if (sortedMassList (entry.fst++[period])).count=inventory then (1 : Int) else 0)) = table.map (fun _ => 0) := by
      apply List.map_congr_left
      intro entry _
      rw [ite_eq_right (fun full => present ((election_source_sorted_period_key_ENTIRE_inventory_iff entry.fst period inventory).mp full).1),Int.mul_zero]
    rw [rows,sum_map_zero_integer]


/-- Counter subtraction cannot increase the actual full input mass,
including over-selected tuples. This is a general all-order bound. -/
theorem election_source_ms_sub_ENTIRE_mass_le (word selected : List Nat) :
    (standaloneUnlabeledMsSub word selected).sum≤word.sum := by
  let child := standaloneUnlabeledMsSub word selected
  have bounds : ∀ length,length ∈ child → length≤word.sum := by
    intro length member
    have occupied := List.count_pos_iff.mpr member
    rw [standalone_unlabeled_ms_sub_count] at occupied
    have original : 0<word.count length := by omega
    exact nat_member_le_list_sum (List.count_pos_iff.mp original)
  have childMass := python_partition_word_count_weight word.sum child bounds
  have parentMass := python_partition_word_count_weight word.sum word (fun _ member => nat_member_le_list_sum member)
  have compare (rows : List (Fin (word.sum+1))) :
      (rows.map (fun length => length.val*child.count length.val)).sum≤
        (rows.map (fun length => length.val*word.count length.val)).sum := by
    induction rows with
    | nil => exact Nat.le_refl 0
    | cons length rows ih =>
      apply Nat.add_le_add _ ih
      apply Nat.mul_le_mul_left
      rw [standalone_unlabeled_ms_sub_count]
      exact Nat.sub_le _ _
  calc
    child.sum=((finListing (word.sum+1)).elements.map (fun length => length.val*child.count length.val)).sum := childMass.symm
    _ ≤ ((finListing (word.sum+1)).elements.map (fun length => length.val*word.count length.val)).sum := compare _
    _ = word.sum := parentMass

/-- EVERY literal recursive complement is strictly smaller than its
positive nonempty original word. No Vdiv/child-count premise is needed. -/
theorem election_source_ENTIRE_literal_remaining_strict (word selected : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (nonempty : word≠[]) :
    (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected).sum<word.sum := by
  let largest := word.getLast nonempty
  have member : largest ∈ word := List.getLast_mem nonempty
  have present : 0<word.count largest := List.count_pos_iff.mpr member
  have restored : ((standaloneUnlabeledMsSub word [largest])++[largest]).Perm word := by
    apply List.perm_iff_count.mpr
    intro length
    rw [List.count_append,standalone_unlabeled_ms_sub_count]
    by_cases same : largest=length
    · subst length
      simp only [List.count_cons_self,List.count_nil]
      omega
    · simp only [List.count_cons_of_ne same,List.count_nil,Nat.sub_zero,Nat.add_zero]
  have mass := permutation_sum_nat restored
  rw [List.sum_append] at mass
  change (standaloneUnlabeledMsSub word [largest]).sum+largest=word.sum at mass
  have strict := positive largest member
  have bound := election_source_ms_sub_ENTIRE_mass_le (standaloneUnlabeledMsSub word [largest]) selected
  rw [List.getLast?_eq_some_getLast nonempty,Option.getD_some]
  change (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [largest]) selected).sum<word.sum
  omega

/-- ALL original inventory coefficients of the literal complete source
body agree with original physical stocks whenever its STRICTLY SMALLER
actual recursive child dictionaries do. Both sparse item branches and
zero filtering are already discharged; this is the induction interface. -/
theorem election_mixed_source_dictionary_ENTIRE_original_body_count
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·))
    (children : ∀ child,child.sum<word.sum → (∀ length,length ∈ child → 0<length) → child.Pairwise (· ≤ ·) →
      ∀ inventory,weightedTableObservation (blocks child) (electionSourceInventoryObservation inventory)=
        electionMixedSourceWordStock child inventory) (inventory : Nat → Nat) :
    weightedTableObservation (electionMixedSourceDictionaryRow electionOrdinarySourceWordContent
      (fun gamma => (electionAllValidSourceWordCount gamma : Int)) blocks word) (electionSourceInventoryObservation inventory) =
        electionMixedSourceWordStock word inventory := by
  rw [election_mixed_source_dictionary_ENTIRE_whole_observation]
  by_cases empty : word=[]
  · subst word
    rw [electionMixedSourceDictionaryLoopValue,ite_eq_left rfl,election_mixed_source_word_ENTIRE_empty_dictionary]
    unfold electionSourceInventoryObservation
    change (-(if (fun _ : Nat => 0)=inventory then (1 : Int) else 0))=if (fun _ : Nat => 0)=inventory then -1 else 0
    by_cases same : (fun _ : Nat => 0)=inventory <;> simp only [same,ite_true,ite_false,Int.neg_zero]
  · have original := election_mixed_source_ENTIRE_all_positive_sorted_word_recursion word positive ordered empty inventory
    refine Eq.trans ?_ original.symm
    unfold electionMixedSourceDictionaryLoopValue
    rw [ite_eq_right empty]
    dsimp only
    rw [←sum_map_neg_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro period _
    by_cases divides : word.getLast?.getD 0 % period=0
    · rw [ite_eq_left divides,ite_eq_left divides,←sum_map_neg_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      let previous := standaloneUnlabeledMsSub word [word.getLast?.getD 0]
      let child := standaloneUnlabeledMsSub previous selected
      have childPositive : ∀ length,length ∈ child → 0<length :=
        standalone_unlabeled_ms_sub_positive previous selected
          (standalone_unlabeled_ms_sub_positive word _ positive)
      have childOrdered : child.Pairwise (· ≤ ·) := sorted_mass_list_ordered _
      have childModel (key : Nat → Nat) := children child
        (election_source_ENTIRE_literal_remaining_strict word selected positive empty) childPositive childOrdered key
      rw [election_source_sorted_period_key_ENTIRE_inventory_observation,childModel inventory,
        childModel (removeOrbitInventory inventory period)]
      unfold electionMixedSourceWordPeriodCell electionMarkedSourceWordContent
      dsimp only
      rw [Int.mul_add,Int.neg_add,Int.mul_sub,Int.mul_neg]
      dsimp only [child,previous]
      omega
    · rw [ite_eq_right divides,ite_eq_right divides,Int.neg_zero]


/-- Unfuelled mathematical source dictionary evaluator, using the true
original all-valid graph primitive. Its separate cycle-index source
implementation/cache is NOT supplied or assumed by this definition. -/
noncomputable def electionMixedSourceDictionaryEvaluate (word : List Nat) : FiniteWeightedTable (List Nat) :=
  electionMixedSourceDictionaryRow electionOrdinarySourceWordContent
    (fun gamma => (electionAllValidSourceWordCount gamma : Int))
    (fun child => if _smaller : child.sum<word.sum then electionMixedSourceDictionaryEvaluate child else []) word
termination_by word.sum

/-- On the original positive-word domain EVERY actual recursive call
passes its proved strict decrease, so the evaluator executes the literal
unguarded complete source body. No extra source branch or fuel is used. -/
theorem election_mixed_source_dictionary_evaluate_ENTIRE_literal_body (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) :
    electionMixedSourceDictionaryEvaluate word =
      electionMixedSourceDictionaryRow electionOrdinarySourceWordContent
        (fun gamma => (electionAllValidSourceWordCount gamma : Int)) electionMixedSourceDictionaryEvaluate word := by
  rw [electionMixedSourceDictionaryEvaluate]
  by_cases empty : word=[]
  · simp only [electionMixedSourceDictionaryRow,ite_eq_left empty]
  · have calls (selected : List Nat) :
        (if smaller : (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected).sum<word.sum
          then electionMixedSourceDictionaryEvaluate
            (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected) else []) =
          electionMixedSourceDictionaryEvaluate
            (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected) :=
      dite_eq_left (election_source_ENTIRE_literal_remaining_strict word selected positive empty)
    simp only [electionMixedSourceDictionaryRow,electionMixedSourceDictionaryTerms,ite_eq_right empty]
    simp only [calls]

/-- ENTIRE unfuelled source dictionary evaluator counts the actual
original mixed graph/header stock for EVERY positive sorted tuple and
EVERY complete target inventory. All recursive child-model premises are
discharged by strict physical mass induction, with no assumed grammar. -/
theorem election_mixed_source_dictionary_evaluate_ENTIRE_original_stock (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·)) (inventory : Nat → Nat) :
    weightedTableObservation (electionMixedSourceDictionaryEvaluate word) (electionSourceInventoryObservation inventory) =
      electionMixedSourceWordStock word inventory := by
  rw [electionMixedSourceDictionaryEvaluate]
  apply election_mixed_source_dictionary_ENTIRE_original_body_count _ word positive ordered
  intro child smaller childPositive childOrdered key
  rw [dite_eq_left smaller]
  exact election_mixed_source_dictionary_evaluate_ENTIRE_original_stock child childPositive childOrdered key
termination_by word.sum

/-- Every source row actually removes ALL zero coefficients, while
retaining negative values and preserving every previous observation. -/
theorem election_mixed_source_dictionary_ENTIRE_nonzero_entries (ordinary : Nat → List Nat → Int)
    (sources : List Nat → Int) (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) :
    ∀ entry,entry ∈ electionMixedSourceDictionaryRow ordinary sources blocks word → entry.snd≠0 := by
  have filtered (table : FiniteWeightedTable (List Nat)) :
      ∀ entry,entry ∈ weightedTableRemoveZeros table → entry.snd≠0 := by
    induction table with
    | nil => intro entry member; cases member
    | cons head tail ih =>
      intro entry member
      by_cases zero : head.snd=0
      · rw [weightedTableRemoveZeros,ite_eq_left zero] at member
        exact ih entry member
      · rw [weightedTableRemoveZeros,ite_eq_right zero] at member
        rcases List.mem_cons.mp member with equal | later
        · exact equal ▸ zero
        · exact ih entry later
  unfold electionMixedSourceDictionaryRow
  by_cases empty : word=[]
  · rw [ite_eq_left empty]
    intro entry member
    have same : entry=([],-1) := List.mem_singleton.mp member
    rw [same]
    decide
  · rw [ite_eq_right empty]
    exact filtered _


/-- The literal subtractive writer preserves the actual key alphabet,
independently of coefficients, collisions and cancellation. -/
theorem election_source_dictionary_ENTIRE_subtract_key_property
    (entries table : FiniteWeightedTable (List Nat)) (property : List Nat → Prop)
    (newKeys : ∀ entry,entry ∈ entries → property entry.fst)
    (oldKeys : ∀ entry,entry ∈ table → property entry.fst) :
    ∀ entry,entry ∈ entries.foldl (fun out added => standaloneCfgDictionaryWrite
      (added.fst,standaloneCfgDictionaryRead out added.fst-added.snd) out) table → property entry.fst := by
  induction entries generalizing table with
  | nil => exact oldKeys
  | cons head tail ih =>
    have next : ∀ entry,entry ∈ standaloneCfgDictionaryWrite
        (head.fst,standaloneCfgDictionaryRead table head.fst-head.snd) table → property entry.fst := by
      rw [Int.sub_eq_add_neg,standalone_cfg_dictionary_assignment_as_increment]
      exact weighted_table_insert_preserves_key_property (head.fst,-head.snd) table property
        (newKeys head List.mem_cons_self) oldKeys
    exact ih _ (fun entry member => newKeys entry (List.mem_cons_of_mem head member)) next

/-- Every actual output tuple is positive and sorted. The ordinary
branch inserts its positive PHYSICAL period; the marked branch retains
the child's entire key. No fixed-header source restriction is introduced. -/
theorem election_mixed_source_dictionary_ENTIRE_key_alphabet (ordinary : Nat → List Nat → Int)
    (sources : List Nat → Int) (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat)
    (children : ∀ child entry,entry ∈ blocks child →
      (∀ length,length ∈ entry.fst → 0<length) ∧ entry.fst.Pairwise (· ≤ ·)) :
    ∀ entry,entry ∈ electionMixedSourceDictionaryRow ordinary sources blocks word →
      (∀ length,length ∈ entry.fst → 0<length) ∧ entry.fst.Pairwise (· ≤ ·) := by
  let good := fun key : List Nat => (∀ length,length ∈ key → 0<length) ∧ key.Pairwise (· ≤ ·)
  have terms : ∀ entry,entry ∈ electionMixedSourceDictionaryTerms ordinary sources blocks word → good entry.fst := by
    unfold electionMixedSourceDictionaryTerms
    by_cases empty : word=[]
    · rw [ite_eq_left empty]
      intro entry member
      cases member
    · rw [ite_eq_right empty]
      intro entry member
      obtain ⟨period,inRange,member⟩ := List.mem_flatMap.mp member
      have periodPositive : 0<period := by
        obtain ⟨offset,_,same⟩ := List.mem_range'.mp inRange
        omega
      by_cases divides : word.getLast?.getD 0 % period=0
      · rw [ite_eq_left divides] at member
        obtain ⟨selected,_,member⟩ := List.mem_flatMap.mp member
        dsimp only at member
        split at member
        · cases member
        · obtain ⟨child,childMember,member⟩ := List.mem_flatMap.mp member
          have childKeys := children _ child childMember
          unfold electionMixedSourceItemTerms at member
          rcases List.mem_append.mp member with ordinaryBranch | markedBranch
          · split at ordinaryBranch
            · cases ordinaryBranch
            · have same := List.mem_singleton.mp ordinaryBranch
              subst entry
              constructor
              · intro length present
                have raw := (sorted_mass_list_permutation (child.fst++[period])).mem_iff.mp present
                rcases List.mem_append.mp raw with before | added
                · exact childKeys.1 length before
                · have same : length=period := List.mem_singleton.mp added
                  exact same ▸ periodPositive
              · exact sorted_mass_list_ordered _
          · split at markedBranch
            · cases markedBranch
            · have same := List.mem_singleton.mp markedBranch
              subst entry
              exact childKeys
      · rw [ite_eq_right divides] at member
        cases member
  unfold electionMixedSourceDictionaryRow
  by_cases empty : word=[]
  · rw [ite_eq_left empty]
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    exact ⟨fun _ member => False.elim (List.not_mem_nil member),by simp⟩
  · rw [ite_eq_right empty]
    exact weighted_table_remove_zeros_preserves_key_property _ good
      (election_source_dictionary_ENTIRE_subtract_key_property _ [] good terms (fun _ member => False.elim (List.not_mem_nil member)))

theorem election_mixed_source_dictionary_evaluate_ENTIRE_key_alphabet (word : List Nat) :
    ∀ entry,entry ∈ electionMixedSourceDictionaryEvaluate word →
      (∀ length,length ∈ entry.fst → 0<length) ∧ entry.fst.Pairwise (· ≤ ·) := by
  rw [electionMixedSourceDictionaryEvaluate]
  apply election_mixed_source_dictionary_ENTIRE_key_alphabet
  intro child entry member
  by_cases smaller : child.sum<word.sum
  · rw [dite_eq_left smaller] at member
    exact election_mixed_source_dictionary_evaluate_ENTIRE_key_alphabet child entry member
  · rw [dite_eq_right smaller] at member
    cases member
termination_by word.sum

theorem election_mixed_source_dictionary_evaluate_ENTIRE_unique_keys (word : List Nat) :
    ((electionMixedSourceDictionaryEvaluate word).map Prod.fst).Nodup := by
  rw [electionMixedSourceDictionaryEvaluate]
  exact election_mixed_source_dictionary_ENTIRE_unique_keys _ _ _ word

theorem election_mixed_source_dictionary_evaluate_ENTIRE_nonzero_entries (word : List Nat) :
    ∀ entry,entry ∈ electionMixedSourceDictionaryEvaluate word → entry.snd≠0 := by
  rw [electionMixedSourceDictionaryEvaluate]
  exact election_mixed_source_dictionary_ENTIRE_nonzero_entries _ _ _ word

/-- Every actual canonical dictionary getter equals the ENTIRE original
mixed graph/header stock coefficient. Sorted-key/inventory equivalence,
both source branches, all recursive models and zero filtering are proved. -/
theorem election_mixed_source_dictionary_evaluate_ENTIRE_actual_getter (word : List Nat)
    (positive : ∀ length,length ∈ word → 0<length) (ordered : word.Pairwise (· ≤ ·))
    (key : List Nat) (keyOrdered : key.Pairwise (· ≤ ·)) :
    standaloneCfgDictionaryRead (electionMixedSourceDictionaryEvaluate word) key =
      electionMixedSourceWordStock word key.count := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (election_mixed_source_dictionary_evaluate_ENTIRE_unique_keys word)]
  refine Eq.trans ?_ (election_mixed_source_dictionary_evaluate_ENTIRE_original_stock word positive ordered key.count)
  unfold weightedTableLookup weightedTableObservation electionSourceInventoryObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  dsimp only
  have entryOrdered := (election_mixed_source_dictionary_evaluate_ENTIRE_key_alphabet word entry member).2
  by_cases same : entry.fst=key
  · rw [ite_eq_left same,ite_eq_left (congrArg (fun word : List Nat => word.count) same)]
  · have different : entry.fst.count≠key.count := by
      intro counts
      apply same
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
        entryOrdered keyOrdered (List.perm_iff_count.mpr (fun length => congrFun counts length))
    rw [ite_eq_right same,ite_eq_right different]

end ReducibleFlow.Formal

/-! FR738: ENTIRE original fixed-graph/mixed assembly inventory/source-orbit sieve with BOTH independent physical layer maps, actual old-marked remainder/full unmarked-header gcd cross factor and exact empty+1. Global source/assembly stock regrouping, literal assembly/cache/V_all/Burnside/PROGRAM remain open. -/
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u v w z
variable {V : Type u} {I : Type v} {A : Type u} {B : Type w} {C : Type v} {D : Type z}
open Classical

/-- BOTH original marked-header source-event maps retain the physical
edge relation and all preexisting marked-source requirements. -/
noncomputable def electionEquivariantMarkedSourceEventLabels (heads : FiniteListing I) (owner : V → I)
    (tails : LabelIso V V) (headers : LabelIso I I)
    (commutes : ∀ v,owner (tails.forward v)=headers.forward (owner v))
    (marked : I → Prop) (selected : PermutationOrbit headers → Prop) :
    LabelIso {graph : EquivariantMarkedSourceHeaderGraph owner marked tails headers //
      SelectionHit (quotientListing heads (permutationOrbitSetoid headers)).elements
        (fun orbit => Source (PermutationOrbitRelation (headerCondensation owner graph.val.val.val) headers) orbit) selected}
      (EquivariantMarkedSourceHeaderGraph owner (unionSourceMarks marked (sourceOrbitSelectionPredicate headers selected).val) tails headers) where
  forward graph := ⟨⟨graph.val.val.val,fun head chosen => chosen.elim
    (graph.val.val.property head) (fun selectedHead =>
      (permutation_orbit_source_iff (header_condensation_permutation_invariant owner tails headers commutes graph.val.property) head).mp
        (graph.property _ ((quotientListing heads (permutationOrbitSetoid headers)).complete _) selectedHead))⟩,graph.val.property⟩
  backward graph := ⟨⟨⟨graph.val.val,fun head chosen => graph.val.property head (Or.inl chosen)⟩,graph.property⟩,by
    intro orbit _ chosen
    induction orbit using Quotient.inductionOn with
    | h head =>
      exact (permutation_orbit_source_iff
        (header_condensation_permutation_invariant owner tails headers commutes graph.property) head).mpr
          (graph.val.property head (Or.inr chosen))⟩
  left_inverse _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

/-- The source-orbit sieve on the ACTUAL invariant acyclic marked
header population, retaining all old marks while selecting NEW sources. -/
theorem election_equivariant_marked_header_ENTIRE_source_orbit_sieve (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v,owner (tailPermutation.forward v)=headPermutation.forward (owner v))
    (marked : I → Prop) (nonempty : Nonempty I) :
    (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing tails heads owner marked tailPermutation headPermutation⟩ : Int) =
      ((predicateCandidates (quotientListing heads (permutationOrbitSetoid headPermutation)).elements).map (fun selected =>
        (if selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected=0 then 0 else
          AlternatingSign (selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected+1)) *
        (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing tails heads owner
          (unionSourceMarks marked (sourceOrbitSelectionPredicate headPermutation selected).val) tailPermutation headPermutation⟩ : Int))).sum := by
  have sieve := equivariant_source_population_count_sieve
    (equivariantMarkedSourceHeaderGraphListing tails heads owner marked tailPermutation headPermutation)
    heads headPermutation (fun graph => headerCondensation owner graph.val.val.val)
    (fun graph => header_condensation_permutation_invariant owner tailPermutation headPermutation commutes graph.property)
    (fun graph => graph.val.val.property.2) nonempty
  refine sieve.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun n : Nat => (if selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected=0
    then 0 else AlternatingSign (selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected+1)) * (n : Int))
  let labels := electionEquivariantMarkedSourceEventLabels heads owner tailPermutation headPermutation commutes marked selected
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- Independent right marked-source core and ALL allowed cross edges
into exactly the UNMARKED remaining headers. -/
noncomputable def electionEquivariantMarkedRemainderLayerEncode (leftOwner : A → C) (rightOwner : B → D)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B) (leftHead : LabelIso C C) (rightHead : LabelIso D D)
    (marked : InvariantPredicate rightHead)
    (graph : EquivariantMarkedSourceHeaderGraph (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked.val)
      (leftTail.sum rightTail) (leftHead.sum rightHead)) :
    EquivariantMarkedSourceHeaderGraph rightOwner marked.val rightTail rightHead ×
      InvariantPredicate (leftTail.product (invariantSubsetPermutation rightHead (complementInvariantPredicate rightHead marked))) :=
  (⟨(markedRemainderLayerEncode leftOwner rightOwner marked.val graph.val).fst,
    fun b d => graph.property (Sum.inr b) (Sum.inr d)⟩,
    ⟨(markedRemainderLayerEncode leftOwner rightOwner marked.val graph.val).snd,
      fun pair => graph.property (Sum.inl pair.fst) (Sum.inr pair.snd.val)⟩)

noncomputable def electionEquivariantMarkedRemainderLayerDecode (leftOwner : A → C) (rightOwner : B → D)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B) (leftHead : LabelIso C C) (rightHead : LabelIso D D)
    (marked : InvariantPredicate rightHead)
    (data : EquivariantMarkedSourceHeaderGraph rightOwner marked.val rightTail rightHead ×
      InvariantPredicate (leftTail.product (invariantSubsetPermutation rightHead (complementInvariantPredicate rightHead marked)))) :
    EquivariantMarkedSourceHeaderGraph (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked.val)
      (leftTail.sum rightTail) (leftHead.sum rightHead) := by
  refine ⟨markedRemainderLayerDecode leftOwner rightOwner marked.val (data.fst.val,data.snd.val),?_⟩
  apply (source_header_layer_invariant_iff leftTail rightTail leftHead rightHead _ _).mpr
  refine ⟨data.fst.property,?_⟩
  intro a d
  change (∃ absent : ¬ marked.val d,data.snd.val (a,⟨d,absent⟩)) ↔
    ∃ absent : ¬ marked.val (rightHead.forward d),data.snd.val (leftTail.forward a,⟨rightHead.forward d,absent⟩)
  constructor
  · rintro ⟨absent,edge⟩
    exact ⟨fun hit => absent ((marked.property d).mpr hit),(data.snd.property (a,⟨d,absent⟩)).mp edge⟩
  · rintro ⟨absent,edge⟩
    have original : ¬ marked.val d := fun hit => absent ((marked.property d).mp hit)
    exact ⟨original,(data.snd.property (a,⟨d,original⟩)).mpr edge⟩

/-- BOTH full layer maps, before any cross-edge or inventory count. -/
noncomputable def electionEquivariantMarkedRemainderLayerLabels (leftOwner : A → C) (rightOwner : B → D)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B) (leftHead : LabelIso C C) (rightHead : LabelIso D D)
    (marked : InvariantPredicate rightHead) :
    LabelIso (EquivariantMarkedSourceHeaderGraph (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked.val)
      (leftTail.sum rightTail) (leftHead.sum rightHead))
      (EquivariantMarkedSourceHeaderGraph rightOwner marked.val rightTail rightHead ×
        InvariantPredicate (leftTail.product (invariantSubsetPermutation rightHead (complementInvariantPredicate rightHead marked)))) where
  forward := electionEquivariantMarkedRemainderLayerEncode leftOwner rightOwner leftTail rightTail leftHead rightHead marked
  backward := electionEquivariantMarkedRemainderLayerDecode leftOwner rightOwner leftTail rightTail leftHead rightHead marked
  left_inverse graph := Subtype.ext (marked_remainder_layer_decode_encode leftOwner rightOwner marked.val graph.val)
  right_inverse data := by
    have original := marked_remainder_layer_encode_decode leftOwner rightOwner marked.val (data.fst.val,data.snd.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst original)) (Subtype.ext (congrArg Prod.snd original))

/-- Exact complete gcd-inventory factor for an independently supplied
marked remainder. Edges into marked heads are absent by the original
source condition; EVERY edge into unmarked heads is counted. -/
theorem election_equivariant_marked_remainder_layer_ENTIRE_gcd_factor
    (leftTails : FiniteListing A) (rightTails : FiniteListing B) (leftHeads : FiniteListing C) (rightHeads : FiniteListing D)
    (leftOwner : A → C) (rightOwner : B → D)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B) (leftHead : LabelIso C C) (rightHead : LabelIso D D)
    (marked : InvariantPredicate rightHead) :
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked.val) (leftTail.sum rightTail) (leftHead.sum rightHead)⟩ =
      finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing rightTails rightHeads rightOwner marked.val rightTail rightHead⟩ *
        2 ^ OrbitInventoryEdgeKernel leftTails.elements.length (subtypeListing rightHeads (fun d => ¬ marked.val d)).elements.length
          (PermutationOrbitInventory leftTails leftTail)
          (PermutationOrbitInventory (subtypeListing rightHeads (fun d => ¬ marked.val d))
            (invariantSubsetPermutation rightHead (complementInvariantPredicate rightHead marked))) := by
  let right := equivariantMarkedSourceHeaderGraphListing rightTails rightHeads rightOwner marked.val rightTail rightHead
  let unmarked := subtypeListing rightHeads (fun d => ¬ marked.val d)
  let unmarkedPermutation := invariantSubsetPermutation rightHead (complementInvariantPredicate rightHead marked)
  let cross := invariantPredicateListing (productListing leftTails unmarked) (leftTail.product unmarkedPermutation)
  let labels := electionEquivariantMarkedRemainderLayerLabels leftOwner rightOwner leftTail rightTail leftHead rightHead marked
  have count := cardinality_bijection
    ⟨equivariantMarkedSourceHeaderGraphListing (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) (markedRemainderLayerSources marked.val) (leftTail.sum rightTail) (leftHead.sum rightHead)⟩
    ⟨productListing right cross⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine count.trans ((cardinality_product ⟨right⟩ ⟨cross⟩ _).trans ?_)
  exact congrArg (fun n => finiteCardinality ⟨right⟩*n)
    (finite_invariant_cross_edge_inventory_kernel leftTails unmarked leftTail unmarkedPermutation
      leftTails.elements.length unmarked.elements.length
      (finite_permutation_orbit_length_bounded _ _) (finite_permutation_orbit_length_bounded _ _))


/-- Physical remainder count times the complete gcd cross factor. Old
marks remain in the right core and remove their incoming cross positions. -/
noncomputable def electionMarkedSourceRemainderFactor (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v,owner (tailPermutation.forward v)=headPermutation.forward (owner v))
    (marked selected : InvariantPredicate headPermutation) : Nat :=
  let tailSelection := ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected
  let leftTails := subtypeListing tails tailSelection.val
  let rightTails := subtypeListing tails (fun v => ¬ selected.val (owner v))
  let rightHeads := subtypeListing heads (fun head => ¬ selected.val head)
  let leftTail := invariantSubsetPermutation tailPermutation tailSelection
  let rightTail := invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation tailSelection)
  let rightHead := invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)
  let rightMarks := invariantPredicateRestriction headPermutation (complementInvariantPredicate headPermutation selected) marked
  let unmarkedHeads := subtypeListing rightHeads (fun head => ¬ rightMarks.val head)
  let unmarkedPermutation := invariantSubsetPermutation rightHead (complementInvariantPredicate rightHead rightMarks)
  finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing rightTails rightHeads
    (complementHeaderOwner owner selected.val) rightMarks.val rightTail rightHead⟩ *
    2 ^ OrbitInventoryEdgeKernel leftTails.elements.length unmarkedHeads.elements.length
      (PermutationOrbitInventory leftTails leftTail) (PermutationOrbitInventory unmarkedHeads unmarkedPermutation)

/-- ENTIRE actual invariant marked-header population after selecting
new source orbits equals its independent marked remainder and ALL allowed
cross cells. BOTH physical layer inverses precede the complete gcd count. -/
theorem election_equivariant_header_ENTIRE_old_marks_new_sources_gcd_factor
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v,owner (tailPermutation.forward v)=headPermutation.forward (owner v))
    (marked selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing tails heads owner
      (unionSourceMarks marked.val selected.val) tailPermutation headPermutation⟩ =
      electionMarkedSourceRemainderFactor tails heads owner tailPermutation headPermutation commutes marked selected := by
  let tailSelection := ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected
  let leftTails := subtypeListing tails tailSelection.val
  let rightTails := subtypeListing tails (fun v => ¬ selected.val (owner v))
  let leftHeads := subtypeListing heads selected.val
  let rightHeads := subtypeListing heads (fun head => ¬ selected.val head)
  let leftTail := invariantSubsetPermutation tailPermutation tailSelection
  let rightTail := invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation tailSelection)
  let leftHead := invariantSubsetPermutation headPermutation selected
  let rightHead := invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)
  let rightMarks := invariantPredicateRestriction headPermutation (complementInvariantPredicate headPermutation selected) marked
  have marks (head : I) : markedRemainderLayerSources rightMarks.val ((predicateLabelIso selected.val).forward head) ↔
      unionSourceMarks marked.val selected.val head := by
    change markedRemainderLayerSources rightMarks.val (predicateSplit selected.val head) ↔ _
    unfold predicateSplit
    by_cases contained : selected.val head
    · rw [dite_eq_left contained]
      change True ↔ marked.val head ∨ selected.val head
      exact ⟨fun _ => Or.inr contained,fun _ => True.intro⟩
    · rw [dite_eq_right contained]
      change marked.val head ↔ marked.val head ∨ selected.val head
      exact ⟨Or.inl,fun hit => hit.elim id (fun chosen => False.elim (contained chosen))⟩
  have relabeled := equivariant_marked_source_header_count_relabel tails (sumListing leftTails rightTails)
    heads (sumListing leftHeads rightHeads) (predicateLabelIso tailSelection.val) (predicateLabelIso selected.val)
    owner (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
    (selected_header_owner_split_commutes owner selected.val) (unionSourceMarks marked.val selected.val)
    (markedRemainderLayerSources rightMarks.val) marks tailPermutation (leftTail.sum rightTail)
    headPermutation (leftHead.sum rightHead) (invariant_subset_split_commutes tailPermutation tailSelection)
    (invariant_subset_split_commutes headPermutation selected)
  exact relabeled.trans (election_equivariant_marked_remainder_layer_ENTIRE_gcd_factor leftTails rightTails leftHeads rightHeads
    (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val) leftTail rightTail leftHead rightHead rightMarks)

/-- Whole original source-orbit sieve with its ACTUAL marked remainder
and full unmarked-header gcd factor. No loss of preexisting marks or
independent graph populations is allowed in the source peeling. -/
theorem election_equivariant_marked_header_ENTIRE_source_sieve_gcd_remainder
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v,owner (tailPermutation.forward v)=headPermutation.forward (owner v))
    (marked : InvariantPredicate headPermutation) (nonempty : Nonempty I) :
    (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing tails heads owner marked.val tailPermutation headPermutation⟩ : Int) =
      ((predicateCandidates (quotientListing heads (permutationOrbitSetoid headPermutation)).elements).map (fun selected =>
        (if selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected=0 then 0 else
          AlternatingSign (selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected+1)) *
        (electionMarkedSourceRemainderFactor tails heads owner tailPermutation headPermutation commutes marked
          (sourceOrbitSelectionPredicate headPermutation selected) : Int))).sum := by
  refine (election_equivariant_marked_header_ENTIRE_source_orbit_sieve tails heads owner tailPermutation headPermutation
    commutes marked.val nonempty).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [election_equivariant_header_ENTIRE_old_marks_new_sources_gcd_factor tails heads owner tailPermutation headPermutation
    commutes marked (sourceOrbitSelectionPredicate headPermutation selected)]


noncomputable def electionOrbitBoolPredicateLabels (J : Type u) : LabelIso (J → Bool) (J → Prop) where
  forward colors := fun j => colors j=true
  backward marked := fun j => decide (marked j)
  left_inverse colors := by
    funext j
    cases same : colors j <;> simp [same]
  right_inverse marked := by
    funext j
    exact propext (decide_eq_true_iff)

abbrev ElectionMixedAssemblyData (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation => StrongSetBlockOrbit partition → Bool)

noncomputable def electionMixedAssemblyDataListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (ElectionMixedAssemblyData permutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (electionSourceOrbitColorListing vertices)

noncomputable def electionMixedAssemblyDataInventory (vertices : FiniteListing V) {permutation : LabelIso V V}
    (data : ElectionMixedAssemblyData permutation) : Nat → Nat :=
  electionMixedSourceUnmarkedInventory vertices data.fst data.snd

/-- The actual all-color signed return graphs and invariant acyclic
header graphs, retaining the original marked-source restriction. -/
noncomputable def electionMixedAssemblyDataWeight (vertices : FiniteListing V) {permutation : LabelIso V V}
    (data : ElectionMixedAssemblyData permutation) : Int :=
  electionActualReturnOrbitContentProduct vertices data.fst (fun orbit => data.snd orbit=true) *
    (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices data.fst.val)
      (Quotient.mk data.fst.val) (electionWholeOrbitBlockMarks data.fst (fun orbit => data.snd orbit=true)).val
      permutation (equivariantPartitionBlockPermutation data.fst)⟩ : Int)

/-- ENTIRE physical mixed assembly stock on EVERY original partition,
color allocation and complete unmarked header inventory. This population
is defined independently of the desired source grammar or evaluator. -/
noncomputable def electionMixedAssemblyStock (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Int :=
  ((electionMixedAssemblyDataListing vertices permutation).elements.map (fun data =>
    if electionMixedAssemblyDataInventory vertices data=inventory then electionMixedAssemblyDataWeight vertices data else 0)).sum

/-- BOTH complete Boolean/predicate color maps preserve every original
physical graph/header weight; no color family is omitted or duplicated. -/
theorem election_mixed_assembly_ENTIRE_original_color_sum (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((electionMixedAssemblyDataListing vertices permutation).elements.map (electionMixedAssemblyDataWeight vertices)).sum := by
  refine (actual_fixed_election_ENTIRE_original_graph_actual_return_content_formula vertices permutation).trans ?_
  have pairs := weighted_sigma_sum_integer (equivariantSetPartitionListing vertices permutation)
    (electionSourceOrbitColorListing vertices) (fun data => electionMixedAssemblyDataWeight vertices data)
  refine Eq.trans ?_ pairs.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  let orbits := equivariantPartitionBlockOrbitListing vertices partition
  let predicates := predicateListing orbits.elements orbits.complete
  have listed : predicates.elements=predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  rw [←listed]
  exact (weighted_sum_relabel_integer (electionSourceOrbitColorListing vertices partition) predicates
    (electionOrbitBoolPredicateLabels (StrongSetBlockOrbit partition))
    (fun colors => electionMixedAssemblyDataWeight vertices ⟨partition,colors⟩)
    (fun marked => electionActualReturnOrbitContentProduct vertices partition marked *
      (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
        (Quotient.mk partition.val) (electionWholeOrbitBlockMarks partition marked).val permutation
        (equivariantPartitionBlockPermutation partition)⟩ : Int)) (fun _ => rfl)).symm

/-- Group every original signed weight by the COMPLETE finite image
of an arbitrary tag, preserving zero and negative fiber values. -/
theorem election_finite_tag_ENTIRE_signed_fiber_sum {X : Type u} {T : Type v}
    (population : FiniteListing X) (tag : X → T) (weight : X → Int) :
    (population.elements.map weight).sum =
      ((finiteTagImageListing population tag).elements.map (fun image =>
        (population.elements.map (fun value => if tag value=image.val then weight value else 0)).sum)).sum := by
  let support := finiteTagImageListing population tag
  have grouped := weighted_tag_grouping_integer population.elements support (finiteTagImageTag tag) weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro image _
  apply congrArg List.sum
  apply List.map_congr_left
  intro value _
  by_cases same : tag value=image.val
  · rw [ite_eq_left same,ite_eq_left (show finiteTagImageTag tag value=image from Subtype.ext same)]
  · rw [ite_eq_right same,ite_eq_right (fun full : finiteTagImageTag tag value=image => same (congrArg Subtype.val full))]

/-- The original complete fixed-graph count is the sum of ALL actual
mixed assembly inventory fibers, including their full signed weights.
The support is a finite image of the complete physical population. -/
theorem election_mixed_assembly_ENTIRE_original_fixed_graph_inventory_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((finiteTagImageListing (electionMixedAssemblyDataListing vertices permutation)
        (electionMixedAssemblyDataInventory vertices)).elements.map (fun inventory =>
          electionMixedAssemblyStock vertices permutation inventory.val)).sum := by
  exact (election_mixed_assembly_ENTIRE_original_color_sum vertices permutation).trans
    (election_finite_tag_ENTIRE_signed_fiber_sum (electionMixedAssemblyDataListing vertices permutation)
      (electionMixedAssemblyDataInventory vertices) (electionMixedAssemblyDataWeight vertices))

noncomputable def electionMixedAssemblySourceTerm (vertices : FiniteListing V) {permutation : LabelIso V V}
    (data : ElectionMixedAssemblyData permutation) (selected : StrongSetBlockOrbit data.fst → Prop) : Int :=
  (if selectionSize (equivariantPartitionBlockOrbitListing vertices data.fst).elements selected=0 then 0 else
    AlternatingSign (selectionSize (equivariantPartitionBlockOrbitListing vertices data.fst).elements selected+1)) *
      (electionActualReturnOrbitContentProduct vertices data.fst (fun orbit => data.snd orbit=true) *
        (electionMarkedSourceRemainderFactor vertices (quotientListing vertices data.fst.val) (Quotient.mk data.fst.val)
          permutation (equivariantPartitionBlockPermutation data.fst) (fun _ => rfl)
          (electionWholeOrbitBlockMarks data.fst (fun orbit => data.snd orbit=true))
          (sourceOrbitSelectionPredicate (equivariantPartitionBlockPermutation data.fst) selected) : Int))

/-- EVERY original physical colored partition has the complete source
sieve with its actual marked remainder and full unmarked gcd cross factor. -/
theorem election_mixed_assembly_data_ENTIRE_original_source_gcd_remainder (vertices : FiniteListing V)
    {permutation : LabelIso V V} (data : ElectionMixedAssemblyData permutation) (nonempty : Nonempty V) :
    electionMixedAssemblyDataWeight vertices data =
      ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices data.fst).elements).map
        (electionMixedAssemblySourceTerm vertices data)).sum := by
  have heads : Nonempty (Quotient data.fst.val) := nonempty.elim (fun v => ⟨Quotient.mk data.fst.val v⟩)
  have sieve := election_equivariant_marked_header_ENTIRE_source_sieve_gcd_remainder vertices
    (quotientListing vertices data.fst.val) (Quotient.mk data.fst.val) permutation
    (equivariantPartitionBlockPermutation data.fst) (fun _ => rfl)
    (electionWholeOrbitBlockMarks data.fst (fun orbit => data.snd orbit=true)) heads
  unfold electionMixedAssemblyDataWeight
  rw [sieve,←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  unfold electionMixedAssemblySourceTerm
  ac_rfl

/-- ENTIRE independently defined mixed assembly stock, at EVERY full
unmarked key, has the original source-orbit inclusion-exclusion and the
actual marked-remainder/full-gcd factors. No grammar is a hypothesis. -/
theorem election_mixed_assembly_stock_ENTIRE_original_source_gcd_recurrence (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) (nonempty : Nonempty V) :
    electionMixedAssemblyStock vertices permutation inventory =
      ((electionMixedAssemblyDataListing vertices permutation).elements.map (fun data =>
        if electionMixedAssemblyDataInventory vertices data=inventory then
          ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices data.fst).elements).map
            (electionMixedAssemblySourceTerm vertices data)).sum else 0)).sum := by
  unfold electionMixedAssemblyStock
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  by_cases same : electionMixedAssemblyDataInventory vertices data=inventory
  · rw [ite_eq_left same,ite_eq_left same,election_mixed_assembly_data_ENTIRE_original_source_gcd_remainder vertices data nonempty]
  · rw [ite_eq_right same,ite_eq_right same]

/-- Whole original fixed-graph/source-assembly count, on ALL physical
partitions/colors/source orbits with true full-return masses and both
independent marked-remainder/cross factors. -/
theorem election_mixed_assembly_ENTIRE_original_fixed_graph_source_gcd_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (nonempty : Nonempty V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((electionMixedAssemblyDataListing vertices permutation).elements.map (fun data =>
        ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices data.fst).elements).map
          (electionMixedAssemblySourceTerm vertices data)).sum)).sum :=
  (election_mixed_assembly_ENTIRE_original_color_sum vertices permutation).trans
    (congrArg List.sum (List.map_congr_left (fun data _ =>
      election_mixed_assembly_data_ENTIRE_original_source_gcd_remainder vertices data nonempty)))


/-- The ACTUAL empty assembly population has exactly the source's
{():1} dictionary coefficient, on EVERY complete unmarked inventory. -/
theorem election_mixed_assembly_stock_ENTIRE_original_empty_dictionary (vertices : FiniteListing V)
    (permutation : LabelIso V V) (empty : ∀ _v : V,False) (inventory : Nat → Nat) :
    electionMixedAssemblyStock vertices permutation inventory=if (fun _ => 0)=inventory then 1 else 0 := by
  let partition : EquivariantSetPartition permutation :=
    ⟨⟨(fun _ _ => True),⟨fun _ => True.intro,fun _ => True.intro,fun _ _ => True.intro⟩⟩,fun _ _ => Iff.rfl⟩
  have uniquePartition (other : EquivariantSetPartition permutation) : other=partition :=
    Subtype.ext (setoid_relation_ext (fun a _ => False.elim (empty a)))
  have noHead (head : Quotient partition.val) : False := empty (setPartitionBlockRepresentative partition.val head)
  have noOrbit (orbit : StrongSetBlockOrbit partition) : False := noHead (strongSetOrbitBase partition orbit)
  have orbits : (equivariantPartitionBlockOrbitListing vertices partition).elements=[] := by
    cases same : (equivariantPartitionBlockOrbitListing vertices partition).elements with
    | nil => rfl
    | cons orbit tail => exact False.elim (noOrbit orbit)
  have uniqueColor (colors : StrongSetBlockOrbit partition → Bool) : colors=(fun _ => false) :=
    funext (fun orbit => False.elim (noOrbit orbit))
  let data : ElectionMixedAssemblyData permutation := ⟨partition,fun _ => false⟩
  have unique (other : ElectionMixedAssemblyData permutation) : other=data := by
    rcases other with ⟨part,colors⟩
    have same := uniquePartition part
    subst part
    exact congrArg (Sigma.mk partition) (uniqueColor colors)
  have population := finite_listing_unique (electionMixedAssemblyDataListing vertices permutation) data unique
  have key : electionMixedAssemblyDataInventory vertices data=(fun _ => 0) := by
    funext length
    simp [electionMixedAssemblyDataInventory,electionMixedSourceUnmarkedInventory,data,orbits]
  let marked := electionWholeOrbitBlockMarks partition (fun _ => false=true)
  let graph : EquivariantMarkedSourceHeaderGraph (Quotient.mk partition.val) marked.val permutation
      (equivariantPartitionBlockPermutation partition) :=
    ⟨⟨emptyAcyclicHeaderGraph (Quotient.mk partition.val),fun head _ => False.elim (noHead head)⟩,fun _ _ => Iff.rfl⟩
  have uniqueHeader (other : EquivariantMarkedSourceHeaderGraph (Quotient.mk partition.val) marked.val permutation
      (equivariantPartitionBlockPermutation partition)) : other=graph := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext tail head
    exact False.elim (noHead head)
  have headerCount := finite_listing_unique_cardinality
    (equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
      marked.val permutation (equivariantPartitionBlockPermutation partition)) graph uniqueHeader
  have content : electionActualReturnOrbitContentProduct vertices partition (fun _ => false=true)=1 := by
    unfold electionActualReturnOrbitContentProduct
    rw [orbits]
    rfl
  have weight : electionMixedAssemblyDataWeight vertices data=1 := by
    unfold electionMixedAssemblyDataWeight
    change electionActualReturnOrbitContentProduct vertices partition (fun _ => false=true) *
      (finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing vertices partition.val)
        (Quotient.mk partition.val) marked.val permutation (equivariantPartitionBlockPermutation partition)⟩ : Int)=1
    rw [content,headerCount,Int.natCast_one,Int.one_mul]
  unfold electionMixedAssemblyStock
  rw [population]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,key,weight]

end ReducibleFlow.Formal


-- FR739: ENTIRE original mixed source/assembly stock convolution on ALL actual physical supports and complete inventories.
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u}
open Classical

def electionOrbitSumColorLabels (I : Type u) (J : Type w) :
    LabelIso (Sum I J → Bool) ((I → Bool) × (J → Bool)) where
  forward colors := (fun i => colors (Sum.inl i),fun j => colors (Sum.inr j))
  backward colors := Sum.elim colors.fst colors.snd
  left_inverse colors := by funext value; cases value <;> rfl
  right_inverse _ := rfl

/-- BOTH maps on ALL original orbit color allocations, across both
actual physical partition restrictions. -/
noncomputable def electionPartitionColorRestrictionLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (StrongSetBlockOrbit partition → Bool)
      ((StrongSetBlockOrbit (equivariantPartitionRestriction partition selected) → Bool) ×
        (StrongSetBlockOrbit (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) → Bool)) :=
  (dependentPiReindexLabels (electionPartitionOrbitRestrictionSplitLabels partition selected saturated) (fun _ => Bool)).trans
    (electionOrbitSumColorLabels _ _)

theorem election_partition_color_restriction_ENTIRE_left_coordinate {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (colors : StrongSetBlockOrbit partition → Bool)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition selected)) :
    ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).fst orbit =
      colors ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val := rfl

theorem election_partition_color_restriction_ENTIRE_right_coordinate {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (colors : StrongSetBlockOrbit partition → Bool)
    (orbit : StrongSetBlockOrbit (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))) :
    ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd orbit =
      colors ((electionRestrictedPartitionOrbitLabels partition (complementInvariantPredicate permutation selected)
        (complementPartitionSaturated partition.val selected.val saturated)).forward orbit).val := rfl

theorem election_actual_partition_ENTIRE_color_mass_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (colors : StrongSetBlockOrbit partition → Bool) :
    electionActualReturnOrbitContentProduct vertices partition (fun orbit => colors orbit=true) =
      ((equivariantPartitionBlockOrbitListing vertices partition).elements.map
        (fun orbit => electionActualSourceOrbitMass vertices partition orbit (colors orbit))).prod := by
  unfold electionActualReturnOrbitContentProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  unfold electionActualSourceOrbitMass
  by_cases marked : colors orbit=true <;> simp only [marked,ite_true]

/-- ALL original physical full-return graph masses split for EVERY
color allocation, not merely the constant-color source subfamilies. -/
theorem election_partition_ENTIRE_variable_color_content_restriction (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (colors : StrongSetBlockOrbit partition → Bool) :
    electionActualReturnOrbitContentProduct vertices partition (fun orbit => colors orbit=true) =
      electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected)
        (fun orbit => ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).fst orbit=true) *
      electionActualReturnOrbitContentProduct (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
        (fun orbit => ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd orbit=true) := by
  have parentProduct := election_actual_partition_ENTIRE_color_mass_product vertices partition colors
  have leftProduct := election_actual_partition_ENTIRE_color_mass_product (subtypeListing vertices selected.val)
    (equivariantPartitionRestriction partition selected)
    ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).fst
  have rightProduct := election_actual_partition_ENTIRE_color_mass_product (subtypeListing vertices (fun v => ¬ selected.val v))
    (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
    ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd
  rw [parentProduct,leftProduct,rightProduct]
  let lefts := equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected)
  let rights := equivariantPartitionBlockOrbitListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
  let orbits := equivariantPartitionBlockOrbitListing vertices partition
  let split := electionPartitionOrbitRestrictionSplitLabels partition selected saturated
  have transported := weighted_product_relabel_integer (sumListing lefts rights) orbits split
    (fun orbit => electionActualSourceOrbitMass vertices partition (split.forward orbit) (colors (split.forward orbit)))
    (fun orbit => electionActualSourceOrbitMass vertices partition orbit (colors orbit)) (fun _ => rfl)
  refine transported.symm.trans ?_
  simp only [sumListing,List.map_append,List.prod_append,List.map_map,Function.comp_def]
  have left : (lefts.elements.map (fun orbit => electionActualSourceOrbitMass vertices partition (split.forward (Sum.inl orbit))
      (colors (split.forward (Sum.inl orbit))))).prod =
      (lefts.elements.map (fun orbit => electionActualSourceOrbitMass (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected) orbit
        (((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).fst orbit))).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    change electionActualSourceOrbitMass vertices partition
      ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val _ = _
    rw [election_partition_color_restriction_ENTIRE_left_coordinate]
    exact election_restricted_partition_ENTIRE_actual_color_mass vertices partition selected saturated orbit _
  have right : (rights.elements.map (fun orbit => electionActualSourceOrbitMass vertices partition (split.forward (Sum.inr orbit))
      (colors (split.forward (Sum.inr orbit))))).prod =
      (rights.elements.map (fun orbit => electionActualSourceOrbitMass (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) orbit
        (((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd orbit))).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    change electionActualSourceOrbitMass vertices partition
      ((electionRestrictedPartitionOrbitLabels partition (complementInvariantPredicate permutation selected)
        (complementPartitionSaturated partition.val selected.val saturated)).forward orbit).val _ = _
    rw [election_partition_color_restriction_ENTIRE_right_coordinate]
    exact election_restricted_partition_ENTIRE_actual_color_mass vertices partition (complementInvariantPredicate permutation selected)
      (complementPartitionSaturated partition.val selected.val saturated) orbit _
  exact (congrArg (fun n : Int => n *
    (rights.elements.map (fun orbit => electionActualSourceOrbitMass vertices partition (split.forward (Sum.inr orbit))
      (colors (split.forward (Sum.inr orbit))))).prod) left).trans
    (congrArg (fun n : Int =>
      (lefts.elements.map (fun orbit => electionActualSourceOrbitMass (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected) orbit
        (((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).fst orbit))).prod * n) right)

theorem election_orbit_color_key_ENTIRE_relabel {I : Type u} {J : Type w}
    (source : FiniteListing I) (target : FiniteListing J) (labels : LabelIso I J)
    (sourcePeriod : I → Nat) (targetPeriod : J → Nat) (periods : ∀ i,sourcePeriod i=targetPeriod (labels.forward i))
    (colors : J → Bool) :
    electionOrbitColorKey source sourcePeriod (fun i => colors (labels.forward i)) = electionOrbitColorKey target targetPeriod colors := by
  funext length
  apply weighted_sum_relabel source target labels
  intro i
  rw [periods i]

/-- The complete actual parent key is EXACTLY the sum of its two
physical restricted unmarked keys, for EVERY original color allocation. -/
theorem election_partition_ENTIRE_variable_color_inventory_restriction (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (colors : StrongSetBlockOrbit partition → Bool) :
    electionMixedSourceUnmarkedInventory vertices partition colors =
      addOrbitInventories
        (electionMixedSourceUnmarkedInventory (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected)
          ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).fst)
        (electionMixedSourceUnmarkedInventory (subtypeListing vertices (fun v => ¬ selected.val v))
          (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
          ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd) := by
  let lefts := equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected)
  let rights := equivariantPartitionBlockOrbitListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
  let split := electionPartitionOrbitRestrictionSplitLabels partition selected saturated
  let period := Sum.elim (StrongSetBlockCyclePeriod (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected))
    (StrongSetBlockCyclePeriod (subtypeListing vertices (fun v => ¬ selected.val v))
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))
  have periods : ∀ orbit,period orbit=StrongSetBlockCyclePeriod vertices partition (split.forward orbit) := by
    intro orbit
    cases orbit with
    | inl orbit => exact election_restricted_partition_orbit_ENTIRE_actual_period vertices partition selected saturated orbit
    | inr orbit =>
      exact election_restricted_partition_orbit_ENTIRE_actual_period vertices partition
        (complementInvariantPredicate permutation selected) (complementPartitionSaturated partition.val selected.val saturated) orbit
  have transported := election_orbit_color_key_ENTIRE_relabel (sumListing lefts rights)
    (equivariantPartitionBlockOrbitListing vertices partition) split period (StrongSetBlockCyclePeriod vertices partition) periods colors
  refine transported.symm.trans ?_
  funext length
  simp only [electionOrbitColorKey,sumListing,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  rfl


/-- The actual restricted component color agrees with the original
whole-orbit color at EVERY physical block, including noncanonical bases. -/
theorem election_restricted_partition_ENTIRE_block_color_value {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (colors : StrongSetBlockOrbit partition → Bool)
    (block : Quotient (equivariantPartitionRestriction partition selected).val) :
    (electionWholeOrbitBlockMarks (equivariantPartitionRestriction partition selected)
      (fun orbit => colors ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward orbit).val=true)).val block ↔
    (electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true)).val
      (restrictedPartitionBlockEmbedding partition.val selected.val block) := by
  change colors ((electionRestrictedPartitionOrbitLabels partition selected saturated).forward
    (permutationOrbitOf (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected)) block)).val=true ↔
      colors (permutationOrbitOf (equivariantPartitionBlockPermutation partition)
        (restrictedPartitionBlockEmbedding partition.val selected.val block))=true
  rw [election_restricted_partition_orbit_ENTIRE_original_map]
  rfl

/-- Markedness of EVERY complementary physical block agrees through
both actual head labels and complete orbit-color restriction. -/
theorem election_partition_ENTIRE_complement_block_color_value {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (colors : StrongSetBlockOrbit partition → Bool)
    (block : Quotient (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)).val) :
    (electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true)).val
      ((complementRestrictedPartitionBlockLabels partition selected saturated).forward block).val ↔
    (electionWholeOrbitBlockMarks (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
      (fun orbit => ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd orbit=true)).val block := by
  have original := election_restricted_partition_ENTIRE_block_color_value partition
    (complementInvariantPredicate permutation selected) (complementPartitionSaturated partition.val selected.val saturated) colors block
  have same : (fun orbit => ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd orbit=true) =
      fun orbit => colors ((electionRestrictedPartitionOrbitLabels partition (complementInvariantPredicate permutation selected)
        (complementPartitionSaturated partition.val selected.val saturated)).forward orbit).val=true := by
    funext orbit
    exact congrArg (fun color : Bool => color=true)
      (election_partition_color_restriction_ENTIRE_right_coordinate partition selected saturated colors orbit)
  rw [←same] at original
  exact original.symm

/-- The actual marked right core in source peeling is EXACTLY the
header-graph population of the physical complementary partition, with
its transported original colors and BOTH independent label maps. -/
theorem election_partition_ENTIRE_remaining_colored_header_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (colors : StrongSetBlockOrbit partition → Bool) :
    let blockSelection := equivariantPartitionBlockSelection partition selected saturated
    let tailSelection := ownerPullbackInvariantPredicate (Quotient.mk partition.val) permutation
      (equivariantPartitionBlockPermutation partition) (fun _ => rfl) blockSelection
    let marked := electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true)
    let rightMarks := invariantPredicateRestriction (equivariantPartitionBlockPermutation partition)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) blockSelection) marked
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing
      (subtypeListing vertices (fun v => ¬ blockSelection.val (Quotient.mk partition.val v)))
      (subtypeListing (quotientListing vertices partition.val) (fun head => ¬ blockSelection.val head))
      (complementHeaderOwner (Quotient.mk partition.val) blockSelection.val) rightMarks.val
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation tailSelection))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) blockSelection))⟩ =
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)).val)
      (Quotient.mk (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)).val)
      (electionWholeOrbitBlockMarks (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
        (fun orbit => ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd orbit=true)).val
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))⟩ := by
  let complement := complementInvariantPredicate permutation selected
  let blockSelection := equivariantPartitionBlockSelection partition selected saturated
  let parentMarked := electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true)
  let rightMarks := invariantPredicateRestriction (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) blockSelection) parentMarked
  let restricted := equivariantPartitionRestriction partition complement
  let rightColors := ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd
  let actualMarked := electionWholeOrbitBlockMarks restricted (fun orbit => rightColors orbit=true)
  let tails := LabelIso.identity {v // ¬ selected.val v}
  let heads := complementRestrictedPartitionBlockLabels partition selected saturated
  have marks (block : Quotient restricted.val) : rightMarks.val (heads.forward block) ↔ actualMarked.val block := by
    change parentMarked.val ((heads.forward block).val) ↔
      (electionWholeOrbitBlockMarks restricted (fun orbit => rightColors orbit=true)).val block
    exact election_partition_ENTIRE_complement_block_color_value partition selected saturated colors block
  exact (equivariant_marked_source_header_count_relabel
    (subtypeListing vertices (fun v => ¬ selected.val v))
    (subtypeListing vertices (fun v => ¬ blockSelection.val (Quotient.mk partition.val v)))
    (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v)) restricted.val)
    (subtypeListing (quotientListing vertices partition.val) (fun head => ¬ blockSelection.val head))
    tails heads (Quotient.mk restricted.val) (complementHeaderOwner (Quotient.mk partition.val) blockSelection.val)
    (fun _ => Subtype.ext rfl) actualMarked.val rightMarks.val marks
    (invariantSubsetPermutation permutation complement)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation
      (ownerPullbackInvariantPredicate (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
        (fun _ => rfl) blockSelection)))
    (equivariantPartitionBlockPermutation restricted)
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) blockSelection))
    (fun _ => rfl) (complement_restricted_partition_block_labels_commutes partition selected saturated)).symm

/-- Every selected physical orbit retains its whole original period;
this gives the COMPLETE restricted inventory, without a prefix bound. -/
theorem election_invariant_subset_ENTIRE_orbit_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) =
      fun length => ((permutationOrbitListing vertices permutation).elements.map (fun orbit =>
        if (invariantPredicateOrbitLabels permutation).forward selected orbit then
          if PermutationOrbitLength vertices permutation orbit=length then 1 else 0 else 0)).sum := by
  let subset := subtypeListing vertices selected.val
  let action := invariantSubsetPermutation permutation selected
  let orbits := permutationOrbitListing vertices permutation
  let picked := (invariantPredicateOrbitLabels permutation).forward selected
  let labels := invariantSubsetOrbitLabels permutation selected
  have periods (orbit : PermutationOrbit action) : PermutationOrbitLength subset action orbit=
      PermutationOrbitLength vertices permutation (labels.forward orbit).val :=
    equivariant_orbit_length_preserved subset vertices action permutation Subtype.val
      (fun {_ _} same => Subtype.ext same) (fun _ => rfl) orbit
  funext length
  have transported := weighted_sum_relabel (permutationOrbitListing subset action) (subtypeListing orbits picked) labels
    (fun orbit => if PermutationOrbitLength subset action orbit=length then 1 else 0)
    (fun orbit => if PermutationOrbitLength vertices permutation orbit.val=length then 1 else 0)
    (fun orbit => by rw [periods orbit])
  exact transported.trans (weighted_subtype_sum orbits picked
    (fun orbit => if PermutationOrbitLength vertices permutation orbit=length then 1 else 0))

/-- The free-head inventory is EXACTLY the complete unmarked key of
this physical colored partition, on all actual header periods. -/
theorem election_partition_ENTIRE_unmarked_header_inventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (colors : StrongSetBlockOrbit partition → Bool) :
    let marked := electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true)
    PermutationOrbitInventory (subtypeListing (quotientListing vertices partition.val) (fun head => ¬ marked.val head))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) marked)) =
      electionMixedSourceUnmarkedInventory vertices partition colors := by
  let marked := electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true)
  have actual := election_invariant_subset_ENTIRE_orbit_inventory (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) marked)
  refine actual.trans ?_
  have predicates : (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) marked) =
        fun orbit => ¬ colors orbit=true := by
    rw [election_orbit_predicate_ENTIRE_complement]
    change (fun orbit => ¬ (invariantPredicateOrbitLabels _).forward
      ((invariantPredicateOrbitLabels _).backward (fun orbit => colors orbit=true)) orbit) = _
    rw [(invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).right_inverse]
  rw [predicates]
  funext length
  apply congrArg List.sum
  apply List.map_congr_left
  intro orbit _
  rw [finite_orbit_length_eq_period]
  dsimp only [StrongSetBlockCyclePeriod]
  by_cases colored : colors orbit=true
  · rw [ite_eq_right (fun absent => absent colored),ite_eq_left colored]
  · rw [ite_eq_left colored,ite_eq_right colored]


/-- Join the ACTUAL marked-remainder source factor to the physical
complementary colored header stock and its COMPLETE unmarked inventory.
Both head/graph maps and both free-head orbit inventories are retained. -/
theorem election_partition_ENTIRE_colored_source_remainder_factor (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (colors : StrongSetBlockOrbit partition → Bool) :
    electionMarkedSourceRemainderFactor vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl)
      (electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true))
      (equivariantPartitionBlockSelection partition selected saturated) =
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)).val)
      (Quotient.mk (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)).val)
      (electionWholeOrbitBlockMarks (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
        (fun orbit => ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd orbit=true)).val
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))⟩ *
    2 ^ OrbitInventoryEdgeKernel (subtypeListing vertices selected.val).elements.length
      (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
      (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (electionMixedSourceUnmarkedInventory (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
        ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd) := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let complement := complementInvariantPredicate permutation selected
  let rightPartition := equivariantPartitionRestriction partition complement
  let rightHeads := quotientListing rightVertices rightPartition.val
  let rightColors := ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd
  let actualMarked := electionWholeOrbitBlockMarks rightPartition (fun orbit => rightColors orbit=true)
  let actualAction := equivariantPartitionBlockPermutation rightPartition
  let actualUnmarked := complementInvariantPredicate actualAction actualMarked
  let actualFree := subtypeListing rightHeads actualUnmarked.val
  let actualFreeAction := invariantSubsetPermutation actualAction actualUnmarked
  let blockSelection := equivariantPartitionBlockSelection partition selected saturated
  let parentMarked := electionWholeOrbitBlockMarks partition (fun orbit => colors orbit=true)
  let oldHeads := subtypeListing (quotientListing vertices partition.val) (fun head => ¬ blockSelection.val head)
  let oldAction := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) blockSelection)
  let oldMarked := invariantPredicateRestriction (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) blockSelection) parentMarked
  let oldUnmarked := complementInvariantPredicate oldAction oldMarked
  let oldFree := subtypeListing oldHeads oldUnmarked.val
  let oldFreeAction := invariantSubsetPermutation oldAction oldUnmarked
  let heads := complementRestrictedPartitionBlockLabels partition selected saturated
  have marks (block : Quotient rightPartition.val) : oldMarked.val (heads.forward block) ↔ actualMarked.val block :=
    election_partition_ENTIRE_complement_block_color_value partition selected saturated colors block
  have allowed (block : Quotient rightPartition.val) : actualUnmarked.val block ↔ oldUnmarked.val (heads.forward block) :=
    ⟨fun absent hit => absent ((marks block).mp hit),fun absent hit => absent ((marks block).mpr hit)⟩
  let freeLabels := restrictedLabelIso heads actualUnmarked.val oldUnmarked.val allowed
  have freeCommutes := restricted_equivariant_selection_labels_commute heads actualAction oldAction
    (complement_restricted_partition_block_labels_commutes partition selected saturated) actualUnmarked oldUnmarked allowed
  have inventories := permutation_orbit_inventory_relabel actualFree oldFree freeLabels actualFreeAction oldFreeAction freeCommutes
  have actualInventory := election_partition_ENTIRE_unmarked_header_inventory rightVertices rightPartition rightColors
  have oldInventory : PermutationOrbitInventory oldFree oldFreeAction=
      electionMixedSourceUnmarkedInventory rightVertices rightPartition rightColors := inventories.symm.trans actualInventory
  have freeSize := bijection_listing_length actualFree oldFree freeLabels.forward freeLabels.backward
    freeLabels.left_inverse freeLabels.right_inverse
  have subsetSize : actualFree.elements.length≤rightHeads.elements.length := by
    have injected := cardinality_injection ⟨actualFree⟩ ⟨rightHeads⟩ Subtype.val
      (fun _ _ same => Subtype.ext same)
    rw [cardinality_from_listing _ actualFree,cardinality_from_listing _ rightHeads] at injected
    exact injected
  have blockSize := set_partition_block_listing_bound rightVertices rightPartition.val
  have oldSize : oldFree.elements.length≤rightVertices.elements.length :=
    Nat.le_trans (Nat.le_of_eq freeSize.symm) (Nat.le_trans subsetSize blockSize)
  have oldCross := finite_invariant_cross_edge_inventory_kernel leftVertices oldFree leftPermutation oldFreeAction
    leftVertices.elements.length oldFree.elements.length
    (finite_permutation_orbit_length_bounded _ _) (finite_permutation_orbit_length_bounded _ _)
  have completeCross := finite_invariant_cross_edge_inventory_kernel leftVertices oldFree leftPermutation oldFreeAction
    leftVertices.elements.length rightVertices.elements.length (finite_permutation_orbit_length_bounded _ _)
    (fun orbit => Nat.le_trans (finite_permutation_orbit_length_bounded oldFree oldFreeAction orbit) oldSize)
  have powers :
      2 ^ OrbitInventoryEdgeKernel leftVertices.elements.length oldFree.elements.length
        (PermutationOrbitInventory leftVertices leftPermutation) (PermutationOrbitInventory oldFree oldFreeAction) =
      2 ^ OrbitInventoryEdgeKernel leftVertices.elements.length rightVertices.elements.length
        (PermutationOrbitInventory leftVertices leftPermutation)
        (electionMixedSourceUnmarkedInventory rightVertices rightPartition rightColors) :=
    oldCross.symm.trans (completeCross.trans (congrArg (fun key : Nat → Nat =>
      2 ^ OrbitInventoryEdgeKernel leftVertices.elements.length rightVertices.elements.length
        (PermutationOrbitInventory leftVertices leftPermutation) key) oldInventory))
  have cores := election_partition_ENTIRE_remaining_colored_header_count vertices partition selected saturated colors
  unfold electionMarkedSourceRemainderFactor
  dsimp only
  rw [cores]
  apply congrArg (fun n : Nat =>
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing rightVertices rightHeads (Quotient.mk rightPartition.val)
      actualMarked.val (invariantSubsetPermutation permutation complement) actualAction⟩ * n)
  exact powers


/-- Complete original source term on EACH physical split joins the
left return/color mass, right ORIGINAL assembly population, actual
source-orbit sign and full unmarked-key cross factor. -/
theorem election_partition_ENTIRE_colored_source_term_restriction (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (colors : StrongSetBlockOrbit partition → Bool) :
    electionMixedAssemblySourceTerm vertices ⟨partition,colors⟩
      ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
        (equivariantPartitionBlockSelection partition selected saturated)) =
    nonemptySourceSign (equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected)).elements.length *
    electionActualReturnOrbitContentProduct (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected)
      (fun orbit => ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).fst orbit=true) *
    electionMixedAssemblyDataWeight (subtypeListing vertices (fun v => ¬ selected.val v))
      ⟨equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected),
        ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd⟩ *
    electionSourceCrossInventoryFactor vertices permutation selected
      (electionMixedSourceUnmarkedInventory (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
        ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd) := by
  let blockSelection := equivariantPartitionBlockSelection partition selected saturated
  have selection : sourceOrbitSelectionPredicate (equivariantPartitionBlockPermutation partition)
      ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward blockSelection) = blockSelection :=
    (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).left_inverse blockSelection
  have signs := restricted_partition_selected_orbit_count vertices partition selected saturated
  have mass := election_partition_ENTIRE_variable_color_content_restriction vertices partition selected saturated colors
  have remainder := election_partition_ENTIRE_colored_source_remainder_factor vertices partition selected saturated colors
  unfold electionMixedAssemblySourceTerm
  dsimp only
  rw [selection,signs,mass,remainder]
  unfold nonemptySourceSign electionMixedAssemblyDataWeight electionSourceCrossInventoryFactor
  simp only [Int.natCast_mul]
  ac_rfl

/-- Whole original signed source weight on independent physical
partition/color data, before the complete inventory is extracted. -/
noncomputable def electionMixedSourceDataWeight (vertices : FiniteListing V) {permutation : LabelIso V V}
    (data : ElectionMixedAssemblyData permutation) : Int :=
  -AlternatingSign (equivariantPartitionBlockOrbitListing vertices data.fst).elements.length *
    electionActualReturnOrbitContentProduct vertices data.fst (fun orbit => data.snd orbit=true)

/-- Full independent physical source data has EXACTLY the already
proved source stock as EVERY complete unmarked-inventory fiber. -/
theorem election_mixed_source_ENTIRE_actual_data_inventory_fiber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    ((electionMixedAssemblyDataListing vertices permutation).elements.map (fun data =>
      if electionMixedAssemblyDataInventory vertices data=inventory then electionMixedSourceDataWeight vertices data else 0)).sum =
        electionMixedSignedSourceContent vertices permutation inventory := by
  have rows := weighted_sigma_sum_integer (equivariantSetPartitionListing vertices permutation)
    (electionSourceOrbitColorListing vertices) (fun data : ElectionMixedAssemblyData permutation =>
      if electionMixedAssemblyDataInventory vertices data=inventory then electionMixedSourceDataWeight vertices data else 0)
  refine rows.trans ?_
  unfold electionMixedSignedSourceContent
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have terms : ((electionSourceOrbitColorListing vertices partition).elements.map (fun colors =>
      if electionMixedAssemblyDataInventory vertices ⟨partition,colors⟩=inventory then
        electionMixedSourceDataWeight vertices ⟨partition,colors⟩ else 0)).sum =
    ((electionSourceOrbitColorListing vertices partition).elements.map (fun colors =>
      -AlternatingSign (equivariantPartitionBlockOrbitListing vertices partition).elements.length *
      (if electionMixedSourceUnmarkedInventory vertices partition colors=inventory then
        electionActualReturnOrbitContentProduct vertices partition (fun orbit => colors orbit=true) else 0))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro colors _
    by_cases same : electionMixedSourceUnmarkedInventory vertices partition colors=inventory
    · simp only [electionMixedAssemblyDataInventory,electionMixedSourceDataWeight,same,ite_true]
    · simp only [electionMixedAssemblyDataInventory,electionMixedSourceDataWeight,same,ite_false,Int.mul_zero]
  exact terms.trans (sum_map_mul_left_integer _ _ _)

/-- Exact full-data tag fiber, with every zero/negative original source
coefficient retained under the genuine finite physical inventory image. -/
theorem election_mixed_source_ENTIRE_actual_tag_inventory_fiber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : FiniteTagImage (electionMixedAssemblyDataInventory vertices (permutation := permutation))) :
    ((electionMixedAssemblyDataListing vertices permutation).elements.map (fun data =>
      @ite Int (finiteTagImageTag (electionMixedAssemblyDataInventory vertices) data=inventory) (Classical.propDecidable _) (electionMixedSourceDataWeight vertices data) 0)).sum =
        electionMixedSignedSourceContent vertices permutation inventory.val := by
  have fiber := election_mixed_source_ENTIRE_actual_data_inventory_fiber vertices permutation inventory.val
  refine Eq.trans ?_ fiber
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  by_cases same : electionMixedAssemblyDataInventory vertices data=inventory.val
  · rw [ite_eq_left same,ite_eq_left (show finiteTagImageTag (electionMixedAssemblyDataInventory vertices) data=inventory from Subtype.ext same)]
  · rw [ite_eq_right same,ite_eq_right (fun full : finiteTagImageTag (electionMixedAssemblyDataInventory vertices) data=inventory =>
      same (congrArg Subtype.val full))]

theorem election_mixed_assembly_ENTIRE_actual_tag_inventory_fiber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : FiniteTagImage (electionMixedAssemblyDataInventory vertices (permutation := permutation))) :
    ((electionMixedAssemblyDataListing vertices permutation).elements.map (fun data =>
      @ite Int (finiteTagImageTag (electionMixedAssemblyDataInventory vertices) data=inventory) (Classical.propDecidable _) (electionMixedAssemblyDataWeight vertices data) 0)).sum =
        electionMixedAssemblyStock vertices permutation inventory.val := by
  unfold electionMixedAssemblyStock
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  by_cases same : electionMixedAssemblyDataInventory vertices data=inventory.val
  · rw [ite_eq_left same,ite_eq_left (show finiteTagImageTag (electionMixedAssemblyDataInventory vertices) data=inventory from Subtype.ext same)]
  · rw [ite_eq_right same,ite_eq_right (fun full : finiteTagImageTag (electionMixedAssemblyDataInventory vertices) data=inventory =>
      same (congrArg Subtype.val full))]

/-- Signed grouping uses BOTH independently defined physical stocks and
EVERY complete inventory fiber of each population. -/
theorem election_mixed_source_assembly_ENTIRE_stock_tag_grouping {W : Type w}
    (leftVertices : FiniteListing V) (leftAction : LabelIso V V)
    (rightVertices : FiniteListing W) (rightAction : LabelIso W W)
    (kernel : (Nat → Nat) → (Nat → Nat) → Int) :
    ((productListing (electionMixedAssemblyDataListing leftVertices leftAction)
      (electionMixedAssemblyDataListing rightVertices rightAction)).elements.map (fun data =>
        electionMixedSourceDataWeight leftVertices data.fst * electionMixedAssemblyDataWeight rightVertices data.snd *
          kernel (electionMixedAssemblyDataInventory leftVertices data.fst)
            (electionMixedAssemblyDataInventory rightVertices data.snd))).sum =
    ((finiteTagImageListing (electionMixedAssemblyDataListing leftVertices leftAction)
      (electionMixedAssemblyDataInventory leftVertices)).elements.map (fun leftInventory =>
      ((finiteTagImageListing (electionMixedAssemblyDataListing rightVertices rightAction)
        (electionMixedAssemblyDataInventory rightVertices)).elements.map (fun rightInventory =>
          electionMixedSignedSourceContent leftVertices leftAction leftInventory.val *
            electionMixedAssemblyStock rightVertices rightAction rightInventory.val *
              kernel leftInventory.val rightInventory.val)).sum)).sum := by
  let leftData := electionMixedAssemblyDataListing leftVertices leftAction
  let rightData := electionMixedAssemblyDataListing rightVertices rightAction
  let leftTags := finiteTagImageListing leftData (electionMixedAssemblyDataInventory leftVertices)
  let rightTags := finiteTagImageListing rightData (electionMixedAssemblyDataInventory rightVertices)
  have grouped := weighted_product_tag_grouping_integer leftData rightData leftTags rightTags
    (finiteTagImageTag (electionMixedAssemblyDataInventory leftVertices)) (finiteTagImageTag (electionMixedAssemblyDataInventory rightVertices))
    (electionMixedSourceDataWeight leftVertices) (electionMixedAssemblyDataWeight rightVertices)
    (fun leftInventory rightInventory => kernel leftInventory.val rightInventory.val)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftInventory _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightInventory _
  have left := election_mixed_source_ENTIRE_actual_tag_inventory_fiber leftVertices leftAction leftInventory
  have right := election_mixed_assembly_ENTIRE_actual_tag_inventory_fiber rightVertices rightAction rightInventory
  dsimp only [leftData,rightData]
  rw [left,right]

/-- ENTIRE independent original physical source/assembly data, with
complete key union and cross kernel, groups to the TWO TRUE stocks.
The support is the full finite image; no profile prefix is substituted. -/
theorem election_ENTIRE_original_source_assembly_inventory_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    ((productListing
      (electionMixedAssemblyDataListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (electionMixedAssemblyDataListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map (fun data =>
      electionMixedSourceDataWeight (subtypeListing vertices selected.val) data.fst *
      electionMixedAssemblyDataWeight (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd *
      (if addOrbitInventories (electionMixedAssemblyDataInventory (subtypeListing vertices selected.val) data.fst)
          (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd)=inventory then
        electionSourceCrossInventoryFactor vertices permutation selected
          (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd) else 0))).sum =
    ((finiteTagImageListing
      (electionMixedAssemblyDataListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (electionMixedAssemblyDataInventory (subtypeListing vertices selected.val))).elements.map (fun leftInventory =>
      ((finiteTagImageListing
        (electionMixedAssemblyDataListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
        (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)))).elements.map (fun rightInventory =>
          electionMixedSignedSourceContent (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) leftInventory.val *
          electionMixedAssemblyStock (subtypeListing vertices (fun v => ¬ selected.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val *
          (if addOrbitInventories leftInventory.val rightInventory.val=inventory then
            electionSourceCrossInventoryFactor vertices permutation selected rightInventory.val else 0))).sum)).sum := by
  exact election_mixed_source_assembly_ENTIRE_stock_tag_grouping
    (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected)
    (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (fun leftInventory rightInventory => if addOrbitInventories leftInventory rightInventory=inventory then
      electionSourceCrossInventoryFactor vertices permutation selected rightInventory else 0)


/-- Actual source-sign/return factor on each independent selected
physical partition, including the zero empty-source contribution. -/
noncomputable def electionNonemptySourceDataWeight (vertices : FiniteListing V) {permutation : LabelIso V V}
    (data : ElectionMixedAssemblyData permutation) : Int :=
  nonemptySourceSign (equivariantPartitionBlockOrbitListing vertices data.fst).elements.length *
    electionActualReturnOrbitContentProduct vertices data.fst (fun orbit => data.snd orbit=true)

noncomputable def electionMixedAssemblyRestrictedPairWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (data : ElectionMixedAssemblyData (invariantSubsetPermutation permutation selected) ×
      ElectionMixedAssemblyData (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) : Int :=
  if addOrbitInventories (electionMixedAssemblyDataInventory (subtypeListing vertices selected.val) data.fst)
      (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd)=inventory then
    electionNonemptySourceDataWeight (subtypeListing vertices selected.val) data.fst *
      electionMixedAssemblyDataWeight (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd *
        electionSourceCrossInventoryFactor vertices permutation selected
          (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd)
  else 0

noncomputable def electionMixedAssemblySplitSourceWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (data : EquivariantMarkedPartitionSplit permutation) : Int :=
  ((productListing (electionSourceOrbitColorListing (subtypeListing vertices data.fst.val) data.snd.fst)
    (electionSourceOrbitColorListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd)).elements.map
      (fun colors => electionMixedAssemblyRestrictedPairWeight vertices permutation data.fst inventory
        (⟨data.snd.fst,colors.fst⟩,⟨data.snd.snd,colors.snd⟩))).sum

noncomputable def electionMixedAssemblyBlockSourceWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (data : EquivariantBlockMarkedPartition permutation) : Int :=
  ((electionSourceOrbitColorListing vertices data.fst).elements.map (fun colors =>
    if electionMixedAssemblyDataInventory vertices ⟨data.fst,colors⟩=inventory then
      electionMixedAssemblySourceTerm vertices ⟨data.fst,colors⟩
        ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation data.fst)).forward data.snd) else 0)).sum

/-- BOTH full color maps join EVERY physical source term and its full
inventory guard to the independent left/right colored populations. -/
theorem election_partition_ENTIRE_source_color_sum_restriction (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (inventory : Nat → Nat) :
    electionMixedAssemblyBlockSourceWeight vertices permutation inventory
      ⟨partition,equivariantPartitionBlockSelection partition selected saturated⟩ =
    electionMixedAssemblySplitSourceWeight vertices permutation inventory
      ⟨selected,equivariantPartitionRestriction partition selected,
        equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)⟩ := by
  apply weighted_sum_relabel_integer (electionSourceOrbitColorListing vertices partition)
    (productListing
      (electionSourceOrbitColorListing (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected))
      (electionSourceOrbitColorListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))))
    (electionPartitionColorRestrictionLabels partition selected saturated)
  intro colors
  have mass := election_partition_ENTIRE_colored_source_term_restriction vertices partition selected saturated colors
  have key := election_partition_ENTIRE_variable_color_inventory_restriction vertices partition selected saturated colors
  unfold electionMixedAssemblyRestrictedPairWeight electionNonemptySourceDataWeight electionMixedAssemblyDataInventory
  dsimp only
  rw [key]
  by_cases same : addOrbitInventories
      (electionMixedSourceUnmarkedInventory (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected)
        ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).fst)
      (electionMixedSourceUnmarkedInventory (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
        ((electionPartitionColorRestrictionLabels partition selected saturated).forward colors).snd)=inventory
  · rw [ite_eq_left same,ite_eq_left same]
    exact mass
  · rw [ite_eq_right same,ite_eq_right same]

/-- The original source-support/partition inverse pair reconstructs
EVERY term, including both actual color populations and complete keys. -/
theorem election_mixed_assembly_ENTIRE_joined_source_color_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) (data : EquivariantMarkedPartitionSplit permutation) :
    electionMixedAssemblyBlockSourceWeight vertices permutation inventory
      ((equivariantBlockMarkedPartitionSplitLabels permutation).backward data) =
        electionMixedAssemblySplitSourceWeight vertices permutation inventory data := by
  let partition := joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd
  let saturated := joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd
  have restricted := election_partition_ENTIRE_source_color_sum_restriction vertices partition data.fst saturated inventory
  change electionMixedAssemblyBlockSourceWeight vertices permutation inventory
    ⟨partition,equivariantPartitionBlockSelection partition data.fst saturated⟩ = _
  refine restricted.trans ?_
  have left := restrict_join_equivariant_partition_left permutation data.fst data.snd.fst data.snd.snd
  have right := restrict_join_equivariant_partition_right permutation data.fst data.snd.fst data.snd.snd
  exact congrArg (fun parts => electionMixedAssemblySplitSourceWeight vertices permutation inventory ⟨data.fst,parts⟩)
    (Prod.ext left right)

theorem election_guard_ENTIRE_integer_sum {A : Type u} (labels : List A) (condition : Prop) (weight : A → Int) :
    (if condition then (labels.map weight).sum else 0) =
      (labels.map (fun a => if condition then weight a else 0)).sum := by
  by_cases holds : condition
  · simp only [holds,ite_true]
  · simp only [holds,ite_false,sum_map_zero_integer]

/-- The complete original mixed assembly stock is reindexed through
actual invariant source-block selections, with no assumed grammar. -/
theorem election_mixed_assembly_stock_ENTIRE_original_block_source_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) (nonempty : Nonempty V) :
    electionMixedAssemblyStock vertices permutation inventory =
      ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map
        (electionMixedAssemblyBlockSourceWeight vertices permutation inventory)).sum := by
  have colors := weighted_sigma_sum_integer (equivariantSetPartitionListing vertices permutation)
    (electionSourceOrbitColorListing vertices) (fun data : ElectionMixedAssemblyData permutation =>
      if electionMixedAssemblyDataInventory vertices data=inventory then
        ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices data.fst).elements).map
          (electionMixedAssemblySourceTerm vertices data)).sum else 0)
  have blocks := weighted_sigma_sum_integer (equivariantSetPartitionListing vertices permutation)
    (fun partition => invariantPredicateListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition))
    (electionMixedAssemblyBlockSourceWeight vertices permutation inventory)
  refine (election_mixed_assembly_stock_ENTIRE_original_source_gcd_recurrence vertices permutation inventory nonempty).trans
    (colors.trans (Eq.trans ?_ blocks.symm))
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  let orbits := equivariantPartitionBlockOrbitListing vertices partition
  let colorListing := electionSourceOrbitColorListing vertices partition
  let weight := fun (colors : StrongSetBlockOrbit partition → Bool) (selected : StrongSetBlockOrbit partition → Prop) =>
    if electionMixedAssemblyDataInventory vertices ⟨partition,colors⟩=inventory then
      electionMixedAssemblySourceTerm vertices ⟨partition,colors⟩ selected else 0
  have guard : (colorListing.elements.map (fun colors =>
      if electionMixedAssemblyDataInventory vertices ⟨partition,colors⟩=inventory then
        ((predicateCandidates orbits.elements).map (electionMixedAssemblySourceTerm vertices ⟨partition,colors⟩)).sum else 0)).sum =
    (colorListing.elements.map (fun colors => ((predicateCandidates orbits.elements).map (weight colors)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro colors _
    exact election_guard_ENTIRE_integer_sum _ _ _
  refine guard.trans ((sum_map_exchange_integer colorListing.elements (predicateCandidates orbits.elements) weight).trans ?_)
  have listed : (predicateListing orbits.elements orbits.complete).elements=predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  rw [←listed]
  apply weighted_sum_relabel_integer (predicateListing orbits.elements orbits.complete)
    (invariantPredicateListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition))
    (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).symm
  intro selected
  unfold electionMixedAssemblyBlockSourceWeight
  dsimp only [LabelIso.symm]
  rw [(invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).right_inverse]

/-- ENTIRE original mixed stock, through BOTH actual source-support
and partition/color inverse maps, on independent physical split data. -/
theorem election_mixed_assembly_stock_ENTIRE_original_split_source_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) (nonempty : Nonempty V) :
    electionMixedAssemblyStock vertices permutation inventory =
      ((equivariantMarkedPartitionSplitListing vertices permutation).elements.map
        (electionMixedAssemblySplitSourceWeight vertices permutation inventory)).sum := by
  refine (election_mixed_assembly_stock_ENTIRE_original_block_source_sum vertices permutation inventory nonempty).trans
    ((equivariant_block_marked_split_integer_sum vertices permutation
      (electionMixedAssemblyBlockSourceWeight vertices permutation inventory)).trans ?_)
  exact congrArg List.sum (List.map_congr_left (fun data _ =>
    election_mixed_assembly_ENTIRE_joined_source_color_weight vertices permutation inventory data))


/-- The physical source sign is the TRUE mixed source stock sign on
EVERY nonempty original domain, and vanishes on the empty domain. -/
theorem election_nonempty_source_data_ENTIRE_actual_stock_sign (vertices : FiniteListing V)
    {permutation : LabelIso V V} (data : ElectionMixedAssemblyData permutation) :
    electionNonemptySourceDataWeight vertices data =
      if Nonempty V then electionMixedSourceDataWeight vertices data else 0 := by
  by_cases filled : Nonempty V
  · obtain ⟨v⟩ := filled
    have filled : Nonempty V := ⟨v⟩
    let orbit := permutationOrbitOf (equivariantPartitionBlockPermutation data.fst) (Quotient.mk data.fst.val v)
    have positive : (equivariantPartitionBlockOrbitListing vertices data.fst).elements.length≠0 := by
      intro zero
      have member := (equivariantPartitionBlockOrbitListing vertices data.fst).complete orbit
      rw [List.length_eq_zero_iff.mp zero] at member
      exact List.not_mem_nil member
    simp only [electionNonemptySourceDataWeight,electionMixedSourceDataWeight,nonemptySourceSign,positive,
      ite_false,filled,ite_true,alternating_sign_succ]
  · have empty : (equivariantPartitionBlockOrbitListing vertices data.fst).elements=[] := by
      cases same : (equivariantPartitionBlockOrbitListing vertices data.fst).elements with
      | nil => rfl
      | cons orbit tail =>
        exact False.elim (filled ⟨setPartitionBlockRepresentative data.fst.val (strongSetOrbitBase data.fst orbit)⟩)
    simp only [electionNonemptySourceDataWeight,empty,List.length_nil,nonemptySourceSign,ite_true,Int.zero_mul,
      filled,ite_false]

/-- Empty selected vertex support contributes ZERO, while every
nonempty support has exactly the genuine source/assembly product. -/
theorem election_mixed_assembly_ENTIRE_restricted_pair_true_stock_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (data : ElectionMixedAssemblyData (invariantSubsetPermutation permutation selected) ×
      ElectionMixedAssemblyData (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    electionMixedAssemblyRestrictedPairWeight vertices permutation selected inventory data =
      if Nonempty {v // selected.val v} then
        electionMixedSourceDataWeight (subtypeListing vertices selected.val) data.fst *
          electionMixedAssemblyDataWeight (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd *
          (if addOrbitInventories (electionMixedAssemblyDataInventory (subtypeListing vertices selected.val) data.fst)
              (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd)=inventory then
            electionSourceCrossInventoryFactor vertices permutation selected
              (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd) else 0)
      else 0 := by
  unfold electionMixedAssemblyRestrictedPairWeight
  rw [election_nonempty_source_data_ENTIRE_actual_stock_sign]
  by_cases filled : Nonempty {v // selected.val v}
  · simp only [filled,ite_true]
    by_cases same : addOrbitInventories (electionMixedAssemblyDataInventory (subtypeListing vertices selected.val) data.fst)
        (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd)=inventory
    · rw [ite_eq_left same,ite_eq_left same]
    · rw [ite_eq_right same,ite_eq_right same,Int.mul_zero]
  · simp only [filled,ite_false,Int.zero_mul,ite_self]

/-- ALL independent partition/color data replaces the split colored
partition sum by a genuine product of full physical populations. -/
theorem election_mixed_assembly_ENTIRE_selected_full_data_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    ((productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (fun parts => electionMixedAssemblySplitSourceWeight vertices permutation inventory ⟨selected,parts⟩)).sum =
    ((productListing
      (electionMixedAssemblyDataListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (electionMixedAssemblyDataListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (electionMixedAssemblyRestrictedPairWeight vertices permutation selected inventory)).sum := by
  exact (weighted_product_sigma_pair_integer_sum
    (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (electionSourceOrbitColorListing (subtypeListing vertices selected.val))
    (electionSourceOrbitColorListing (subtypeListing vertices (fun v => ¬ selected.val v)))
    (electionMixedAssemblyRestrictedPairWeight vertices permutation selected inventory)).symm


/-- Full genuine source/assembly stock convolution on one actual
invariant physical support. Empty selected support is skipped exactly. -/
noncomputable def electionMixedAssemblySourceStockConvolution (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  if Nonempty {v // selected.val v} then
    ((finiteTagImageListing
      (electionMixedAssemblyDataListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (electionMixedAssemblyDataInventory (subtypeListing vertices selected.val))).elements.map (fun leftInventory =>
      ((finiteTagImageListing
        (electionMixedAssemblyDataListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
        (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)))).elements.map (fun rightInventory =>
          electionMixedSignedSourceContent (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) leftInventory.val *
          electionMixedAssemblyStock (subtypeListing vertices (fun v => ¬ selected.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val *
          (if addOrbitInventories leftInventory.val rightInventory.val=inventory then
            electionSourceCrossInventoryFactor vertices permutation selected rightInventory.val else 0))).sum)).sum
  else 0

/-- BOTH original split populations group to the TRUE original source
stock and remaining assembly stock, with EVERY full key and gcd factor. -/
theorem election_mixed_assembly_ENTIRE_selected_stock_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    ((productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (fun parts => electionMixedAssemblySplitSourceWeight vertices permutation inventory ⟨selected,parts⟩)).sum =
    electionMixedAssemblySourceStockConvolution vertices permutation selected inventory := by
  refine (election_mixed_assembly_ENTIRE_selected_full_data_sum vertices permutation selected inventory).trans ?_
  let choices := productListing
    (electionMixedAssemblyDataListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (electionMixedAssemblyDataListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
  let weight := fun data : ElectionMixedAssemblyData (invariantSubsetPermutation permutation selected) ×
      ElectionMixedAssemblyData (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) =>
    electionMixedSourceDataWeight (subtypeListing vertices selected.val) data.fst *
      electionMixedAssemblyDataWeight (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd *
      (if addOrbitInventories (electionMixedAssemblyDataInventory (subtypeListing vertices selected.val) data.fst)
          (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd)=inventory then
        electionSourceCrossInventoryFactor vertices permutation selected
          (electionMixedAssemblyDataInventory (subtypeListing vertices (fun v => ¬ selected.val v)) data.snd) else 0)
  have terms : (choices.elements.map (electionMixedAssemblyRestrictedPairWeight vertices permutation selected inventory)).sum =
    (choices.elements.map (fun data => if Nonempty {v // selected.val v} then weight data else 0)).sum :=
      congrArg List.sum (List.map_congr_left (fun data _ =>
        election_mixed_assembly_ENTIRE_restricted_pair_true_stock_weight vertices permutation selected inventory data))
  refine terms.trans ((election_guard_ENTIRE_integer_sum choices.elements (Nonempty {v // selected.val v}) weight).symm.trans ?_)
  unfold electionMixedAssemblySourceStockConvolution
  by_cases filled : Nonempty {v // selected.val v}
  · rw [ite_eq_left filled,ite_eq_left filled]
    exact election_ENTIRE_original_source_assembly_inventory_convolution vertices permutation selected inventory
  · rw [ite_eq_right filled,ite_eq_right filled]

/-- ENTIRE original assembly stock satisfies the genuine source/assembly
convolution on ALL invariant physical supports, full mixed inventories,
original return graphs and the complete unmarked-header gcd kernel.
This is derived from original graph/source inverses, not a grammar premise. -/
theorem election_mixed_assembly_stock_ENTIRE_original_source_stock_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) (nonempty : Nonempty V) :
    electionMixedAssemblyStock vertices permutation inventory =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        electionMixedAssemblySourceStockConvolution vertices permutation selected inventory)).sum := by
  have supports := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))
    (electionMixedAssemblySplitSourceWeight vertices permutation inventory)
  refine (election_mixed_assembly_stock_ENTIRE_original_split_source_sum vertices permutation inventory nonempty).trans
    (supports.trans ?_)
  exact congrArg List.sum (List.map_congr_left (fun selected _ =>
    election_mixed_assembly_ENTIRE_selected_stock_convolution vertices permutation selected inventory))

/-- The WHOLE original fixed every-election graph count is the full
mixed source/assembly stock convolution, summed over its COMPLETE actual
inventory image and ALL invariant physical source supports. -/
theorem election_mixed_assembly_ENTIRE_original_fixed_graph_source_stock_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (nonempty : Nonempty V) :
    (finiteCardinality ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) =
      ((finiteTagImageListing (electionMixedAssemblyDataListing vertices permutation)
        (electionMixedAssemblyDataInventory vertices)).elements.map (fun inventory =>
          ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
            electionMixedAssemblySourceStockConvolution vertices permutation selected inventory.val)).sum)).sum := by
  refine (election_mixed_assembly_ENTIRE_original_fixed_graph_inventory_sum vertices permutation).trans ?_
  exact congrArg List.sum (List.map_congr_left (fun inventory _ =>
    election_mixed_assembly_stock_ENTIRE_original_source_stock_convolution vertices permutation inventory.val nonempty))

end ReducibleFlow.Formal


-- FR740: ENTIRE original mixed assembly numeric/positive-word multiset recurrence and complete literal key/gcd cell.
set_option autoImplicit false
namespace ReducibleFlow.Formal
universe u w
variable {V W : Type u}
open Classical

/-- BOTH full physical partition/color maps under an original vertex
conjugacy, with all original component-orbit colors retained. -/
noncomputable def electionMixedAssemblyDataRelabelLabels (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    LabelIso (ElectionMixedAssemblyData first) (ElectionMixedAssemblyData second) :=
  (sigmaFiberwiseLabels (fun partition : EquivariantSetPartition first => StrongSetBlockOrbit partition → Bool)
    (fun partition => StrongSetBlockOrbit (relabelEquivariantSetPartition labels first second commutes partition) → Bool)
    (fun partition => (dependentPiReindexLabels (electionRelabeledPartitionOrbitLabels labels first second commutes partition)
      (fun _ => Bool)).symm)).trans
    (dependentSigmaReindexLabels (equivariantPartitionRelabelLabels labels first second commutes)
      (fun partition => StrongSetBlockOrbit partition → Bool))

/-- EVERY complete unmarked key survives physical conjugacy. -/
theorem election_relabeled_partition_ENTIRE_full_color_key (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first)
    (colors : StrongSetBlockOrbit (relabelEquivariantSetPartition labels first second commutes partition) → Bool) :
    electionMixedSourceUnmarkedInventory source partition
      ((dependentPiReindexLabels (electionRelabeledPartitionOrbitLabels labels first second commutes partition) (fun _ => Bool)).forward colors) =
    electionMixedSourceUnmarkedInventory target (relabelEquivariantSetPartition labels first second commutes partition) colors :=
  election_orbit_color_key_ENTIRE_relabel (equivariantPartitionBlockOrbitListing source partition)
    (equivariantPartitionBlockOrbitListing target (relabelEquivariantSetPartition labels first second commutes partition))
    (electionRelabeledPartitionOrbitLabels labels first second commutes partition)
    (StrongSetBlockCyclePeriod source partition)
    (StrongSetBlockCyclePeriod target (relabelEquivariantSetPartition labels first second commutes partition))
    (election_relabeled_partition_orbit_ENTIRE_period source target labels first second commutes partition) colors

/-- Every actual full-return graph mass survives, for every original
color allocation, including signed marked corrections and derangements. -/
theorem election_relabeled_partition_ENTIRE_full_color_return_mass (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first)
    (colors : StrongSetBlockOrbit (relabelEquivariantSetPartition labels first second commutes partition) → Bool) :
    electionActualReturnOrbitContentProduct source partition
      (fun orbit => (dependentPiReindexLabels (electionRelabeledPartitionOrbitLabels labels first second commutes partition)
        (fun _ => Bool)).forward colors orbit=true) =
    electionActualReturnOrbitContentProduct target (relabelEquivariantSetPartition labels first second commutes partition)
      (fun orbit => colors orbit=true) := by
  rw [election_actual_partition_ENTIRE_color_mass_product,election_actual_partition_ENTIRE_color_mass_product]
  apply weighted_product_relabel_integer (equivariantPartitionBlockOrbitListing source partition)
    (equivariantPartitionBlockOrbitListing target (relabelEquivariantSetPartition labels first second commutes partition))
    (electionRelabeledPartitionOrbitLabels labels first second commutes partition)
  intro orbit
  have masses := election_relabeled_partition_return_ENTIRE_original_masses source target labels first second commutes partition orbit
  unfold electionActualSourceOrbitMass
  dsimp only [dependentPiReindexLabels,dependentPiPullback]
  by_cases marked : colors ((electionRelabeledPartitionOrbitLabels labels first second commutes partition).forward orbit)=true
  · simp only [marked,ite_true]
    rw [masses.1,masses.2]
  · simp only [marked]
    exact congrArg Int.ofNat masses.2

/-- Conjugacy preserves the ACTUAL original marked-source acyclic
header graph population, with its owner and every old marked block. -/
theorem election_relabeled_partition_ENTIRE_full_color_header_count (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first)
    (colors : StrongSetBlockOrbit (relabelEquivariantSetPartition labels first second commutes partition) → Bool) :
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing source (quotientListing source partition.val)
      (Quotient.mk partition.val)
      (electionWholeOrbitBlockMarks partition (fun orbit =>
        (dependentPiReindexLabels (electionRelabeledPartitionOrbitLabels labels first second commutes partition)
          (fun _ => Bool)).forward colors orbit=true)).val first (equivariantPartitionBlockPermutation partition)⟩ =
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing target
      (quotientListing target (relabelEquivariantSetPartition labels first second commutes partition).val)
      (Quotient.mk (relabelEquivariantSetPartition labels first second commutes partition).val)
      (electionWholeOrbitBlockMarks (relabelEquivariantSetPartition labels first second commutes partition)
        (fun orbit => colors orbit=true)).val second
      (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))⟩ := by
  apply equivariant_marked_source_header_count_relabel source target
    (quotientListing source partition.val)
    (quotientListing target (relabelEquivariantSetPartition labels first second commutes partition).val)
    labels (unrootedQuotientLabels labels partition.val)
    (Quotient.mk partition.val) (Quotient.mk (relabelEquivariantSetPartition labels first second commutes partition).val)
    (fun _ => rfl) _ _ _ first second _ _ commutes
    (relabeled_partition_blocks_commute labels first second commutes partition)
  intro block
  rfl

theorem election_relabeled_partition_ENTIRE_full_color_assembly_weight (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (partition : EquivariantSetPartition first)
    (colors : StrongSetBlockOrbit (relabelEquivariantSetPartition labels first second commutes partition) → Bool) :
    electionMixedAssemblyDataWeight source ⟨partition,
      (dependentPiReindexLabels (electionRelabeledPartitionOrbitLabels labels first second commutes partition) (fun _ => Bool)).forward colors⟩ =
    electionMixedAssemblyDataWeight target ⟨relabelEquivariantSetPartition labels first second commutes partition,colors⟩ := by
  unfold electionMixedAssemblyDataWeight
  dsimp only
  rw [election_relabeled_partition_ENTIRE_full_color_return_mass source target labels first second commutes partition colors,
    election_relabeled_partition_ENTIRE_full_color_header_count source target labels first second commutes partition colors]

/-- Complete inventory and ORIGINAL full graph/header weight are
preserved by BOTH global independent partition/color maps. -/
theorem election_mixed_assembly_data_ENTIRE_original_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v))
    (data : ElectionMixedAssemblyData first) :
    electionMixedAssemblyDataInventory source data =
      electionMixedAssemblyDataInventory target ((electionMixedAssemblyDataRelabelLabels labels first second commutes).forward data) ∧
    electionMixedAssemblyDataWeight source data =
      electionMixedAssemblyDataWeight target ((electionMixedAssemblyDataRelabelLabels labels first second commutes).forward data) := by
  let colorLabels := dependentPiReindexLabels (electionRelabeledPartitionOrbitLabels labels first second commutes data.fst) (fun _ => Bool)
  let colors := colorLabels.backward data.snd
  have keys := election_relabeled_partition_ENTIRE_full_color_key source target labels first second commutes data.fst colors
  have weights := election_relabeled_partition_ENTIRE_full_color_assembly_weight source target labels first second commutes data.fst colors
  have round : colorLabels.forward colors=data.snd := colorLabels.right_inverse data.snd
  change electionMixedSourceUnmarkedInventory source data.fst (colorLabels.forward colors) = _ at keys
  change electionMixedAssemblyDataWeight source ⟨data.fst,colorLabels.forward colors⟩ = _ at weights
  rw [round] at keys weights
  exact ⟨keys,weights⟩

/-- The TRUE assembly stock is constant on conjugate original actions
for EVERY complete inventory, with zero and negative fibers retained. -/
theorem election_mixed_assembly_stock_ENTIRE_original_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) (inventory : Nat → Nat) :
    electionMixedAssemblyStock source first inventory=electionMixedAssemblyStock target second inventory := by
  apply weighted_sum_relabel_integer (electionMixedAssemblyDataListing source first)
    (electionMixedAssemblyDataListing target second) (electionMixedAssemblyDataRelabelLabels labels first second commutes)
  intro data
  have preserved := election_mixed_assembly_data_ENTIRE_original_relabel source target labels first second commutes data
  rw [preserved.1,preserved.2]

/-- BOTH full-image maps preserve every actual mixed inventory value;
this support includes ALL physical partitions and ALL orbit colors. -/
noncomputable def electionMixedAssemblyInventoryRelabelLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    LabelIso (FiniteTagImage (electionMixedAssemblyDataInventory source (permutation := first)))
      (FiniteTagImage (electionMixedAssemblyDataInventory target (permutation := second))) :=
  finiteTagImageRelabelLabels (electionMixedAssemblyDataRelabelLabels labels first second commutes)
    (electionMixedAssemblyDataInventory source) (electionMixedAssemblyDataInventory target)
    (fun data => (election_mixed_assembly_data_ENTIRE_original_relabel source target labels first second commutes data).1)

noncomputable def electionNumericMixedAssemblyStock (profile : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  electionMixedAssemblyStock (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory

/-- Numeric profile normalization preserves the ENTIRE original mixed
assembly stock; no desired counting grammar is a hypothesis. -/
theorem election_mixed_assembly_stock_ENTIRE_numeric_profile_model {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (inventory : Nat → Nat) :
    electionMixedAssemblyStock vertices permutation inventory=electionNumericMixedAssemblyStock profile inventory :=
  election_mixed_assembly_stock_ENTIRE_original_relabel vertices (numericCycleProfileVertexListing profile)
    (numericCycleProfileSourceLabels vertices permutation profile same) permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same) inventory

theorem election_numeric_mixed_assembly_stock_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) (inventory : Nat → Nat) :
    electionNumericMixedAssemblyStock first inventory=electionNumericMixedAssemblyStock second inventory :=
  election_mixed_assembly_stock_ENTIRE_numeric_profile_model (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same) inventory


/-- Complete mixed inventory image, from ALL original physical
partitions and ALL colors; no support prefix or positivity filter. -/
noncomputable def electionMixedInventorySum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : (Nat → Nat) → Int) : Int :=
  ((finiteTagImageListing (electionMixedAssemblyDataListing vertices permutation)
    (electionMixedAssemblyDataInventory vertices)).elements.map (fun inventory => weight inventory.val)).sum

noncomputable def electionNumericMixedInventorySum (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int) : Int :=
  electionMixedInventorySum (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) weight

theorem election_mixed_inventory_sum_ENTIRE_original_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) (weight : (Nat → Nat) → Int) :
    electionMixedInventorySum source first weight=electionMixedInventorySum target second weight :=
  weighted_sum_relabel_integer
    (finiteTagImageListing (electionMixedAssemblyDataListing source first) (electionMixedAssemblyDataInventory source))
    (finiteTagImageListing (electionMixedAssemblyDataListing target second) (electionMixedAssemblyDataInventory target))
    (electionMixedAssemblyInventoryRelabelLabels source target labels first second commutes)
    (fun inventory => weight inventory.val) (fun inventory => weight inventory.val) (fun _ => rfl)

theorem election_mixed_inventory_sum_ENTIRE_numeric_profile_model {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (weight : (Nat → Nat) → Int) :
    electionMixedInventorySum vertices permutation weight=electionNumericMixedInventorySum profile weight :=
  election_mixed_inventory_sum_ENTIRE_original_relabel vertices (numericCycleProfileVertexListing profile)
    (numericCycleProfileSourceLabels vertices permutation profile same) permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same) weight

theorem election_numeric_mixed_inventory_sum_ENTIRE_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) (weight : (Nat → Nat) → Int) :
    electionNumericMixedInventorySum first weight=electionNumericMixedInventorySum second weight :=
  election_mixed_inventory_sum_ENTIRE_numeric_profile_model (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same) weight

theorem election_mixed_inventory_sum_ENTIRE_weight_congr (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second : (Nat → Nat) → Int) (same : ∀ inventory,first inventory=second inventory) :
    electionMixedInventorySum vertices permutation first=electionMixedInventorySum vertices permutation second :=
  congrArg List.sum (List.map_congr_left (fun inventory _ => same inventory.val))

theorem election_numeric_mixed_inventory_sum_ENTIRE_weight_congr (profile : NumericCycleProfile)
    (first second : (Nat → Nat) → Int) (same : ∀ inventory,first inventory=second inventory) :
    electionNumericMixedInventorySum profile first=electionNumericMixedInventorySum profile second :=
  election_mixed_inventory_sum_ENTIRE_weight_congr (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) first second same

noncomputable def electionNumericMixedAssemblyCrossCoefficient (selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if addOrbitInventories leftInventory rightInventory=inventory then
    (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
      selected.multiplicity rightInventory : Nat) else 0

noncomputable def electionNumericMixedAssemblySourceConvolution (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  if 0<numericCycleProfileWeight selected then
    electionNumericMixedInventorySum selected (fun leftInventory => electionNumericMixedInventorySum remainder (fun rightInventory =>
      electionNumericMixedSourceStock selected leftInventory * electionNumericMixedAssemblyStock remainder rightInventory *
        electionNumericMixedAssemblyCrossCoefficient selected remainder inventory leftInventory rightInventory))
  else 0

theorem election_mixed_source_cross_ENTIRE_actual_numeric_profiles {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory leftInventory rightInventory : Nat → Nat) :
    (if addOrbitInventories leftInventory rightInventory=inventory then
      electionSourceCrossInventoryFactor vertices permutation selected rightInventory else 0) =
    electionNumericMixedAssemblyCrossCoefficient (actualMarkedNumericProfile vertices permutation selected)
      (actualUnmarkedNumericProfile vertices permutation selected) inventory leftInventory rightInventory := by
  unfold electionNumericMixedAssemblyCrossCoefficient electionSourceCrossInventoryFactor
    actualMarkedNumericProfile actualUnmarkedNumericProfile
  simp only [actual_permutation_numeric_profile_weight,actual_permutation_numeric_profile_inventory]
  have rightSize := actual_permutation_numeric_profile_weight
    (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  rw [rightSize]

/-- Actual physical nonemptiness equals the numeric support guard,
including the empty original carrier. -/
theorem election_finite_listing_ENTIRE_nonempty_positive (vertices : FiniteListing V) :
    Nonempty V ↔ 0<vertices.elements.length := by
  constructor
  · intro filled
    obtain ⟨v⟩ := filled
    exact finite_listing_positive vertices v
  · intro positive
    cases same : vertices.elements with
    | nil => simp only [same,List.length_nil,Nat.lt_irrefl] at positive
    | cons v _ => exact ⟨v⟩

/-- ENTIRE physical source/assembly convolution is normalized onto its
TWO actual numeric profiles, retaining their COMPLETE mixed key images. -/
theorem election_mixed_assembly_source_convolution_ENTIRE_actual_numeric_profiles {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    electionMixedAssemblySourceStockConvolution vertices permutation selected inventory =
      electionNumericMixedAssemblySourceConvolution (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftAction := invariantSubsetPermutation permutation selected
  let rightAction := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let left := actualMarkedNumericProfile vertices permutation selected
  let right := actualUnmarkedNumericProfile vertices permutation selected
  have guard : Nonempty {v // selected.val v} ↔ 0<numericCycleProfileWeight left := by
    change Nonempty {v // selected.val v} ↔ 0<numericCycleProfileWeight (actualPermutationNumericProfile leftVertices leftAction)
    rw [actual_permutation_numeric_profile_weight]
    exact election_finite_listing_ENTIRE_nonempty_positive leftVertices
  unfold electionMixedAssemblySourceStockConvolution electionNumericMixedAssemblySourceConvolution
  by_cases filled : Nonempty {v // selected.val v}
  · rw [ite_eq_left filled,ite_eq_left (guard.mp filled)]
    change electionMixedInventorySum leftVertices leftAction (fun leftInventory =>
      electionMixedInventorySum rightVertices rightAction (fun rightInventory =>
        electionMixedSignedSourceContent leftVertices leftAction leftInventory *
          electionMixedAssemblyStock rightVertices rightAction rightInventory *
          (if addOrbitInventories leftInventory rightInventory=inventory then
            electionSourceCrossInventoryFactor vertices permutation selected rightInventory else 0))) = _
    refine (election_mixed_inventory_sum_ENTIRE_weight_congr leftVertices leftAction _ _ ?_).trans
      (election_mixed_inventory_sum_ENTIRE_numeric_profile_model leftVertices leftAction left rfl (fun leftInventory =>
        electionNumericMixedInventorySum right (fun rightInventory =>
          electionNumericMixedSourceStock left leftInventory * electionNumericMixedAssemblyStock right rightInventory *
            electionNumericMixedAssemblyCrossCoefficient left right inventory leftInventory rightInventory)))
    intro leftInventory
    refine (election_mixed_inventory_sum_ENTIRE_weight_congr rightVertices rightAction _ _ ?_).trans
      (election_mixed_inventory_sum_ENTIRE_numeric_profile_model rightVertices rightAction right rfl (fun rightInventory =>
        electionNumericMixedSourceStock left leftInventory * electionNumericMixedAssemblyStock right rightInventory *
          electionNumericMixedAssemblyCrossCoefficient left right inventory leftInventory rightInventory))
    intro rightInventory
    have l := election_mixed_source_ENTIRE_numeric_profile_model leftVertices leftAction left rfl leftInventory
    have r := election_mixed_assembly_stock_ENTIRE_numeric_profile_model rightVertices rightAction right rfl rightInventory
    have cross := election_mixed_source_cross_ENTIRE_actual_numeric_profiles vertices permutation selected inventory leftInventory rightInventory
    rw [l,r,cross]
  · rw [ite_eq_right filled,ite_eq_right (fun positive => filled (guard.mpr positive))]

theorem election_numeric_mixed_cross_ENTIRE_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity=secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity=secondRemainder.multiplicity)
    (inventory leftInventory rightInventory : Nat → Nat) :
    electionNumericMixedAssemblyCrossCoefficient firstSelected firstRemainder inventory leftInventory rightInventory =
      electionNumericMixedAssemblyCrossCoefficient secondSelected secondRemainder inventory leftInventory rightInventory := by
  unfold electionNumericMixedAssemblyCrossCoefficient
  rw [numeric_cycle_profile_weight_invariant firstSelected secondSelected sameSelected,
    numeric_cycle_profile_weight_invariant firstRemainder secondRemainder sameRemainder,sameSelected]

theorem election_numeric_mixed_assembly_convolution_ENTIRE_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity=secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity=secondRemainder.multiplicity) (inventory : Nat → Nat) :
    electionNumericMixedAssemblySourceConvolution firstSelected firstRemainder inventory =
      electionNumericMixedAssemblySourceConvolution secondSelected secondRemainder inventory := by
  unfold electionNumericMixedAssemblySourceConvolution
  rw [numeric_cycle_profile_weight_invariant firstSelected secondSelected sameSelected]
  by_cases filled : 0<numericCycleProfileWeight secondSelected
  · rw [ite_eq_left filled,ite_eq_left filled]
    refine (election_numeric_mixed_inventory_sum_ENTIRE_weight_congr firstSelected _ _ ?_).trans
      (election_numeric_mixed_inventory_sum_ENTIRE_profile_invariant firstSelected secondSelected sameSelected _)
    intro leftInventory
    refine (election_numeric_mixed_inventory_sum_ENTIRE_weight_congr firstRemainder _ _ ?_).trans
      (election_numeric_mixed_inventory_sum_ENTIRE_profile_invariant firstRemainder secondRemainder sameRemainder _)
    intro rightInventory
    rw [election_numeric_mixed_stock_ENTIRE_profile_invariant firstSelected secondSelected sameSelected,
      election_numeric_mixed_assembly_stock_ENTIRE_profile_invariant firstRemainder secondRemainder sameRemainder,
      election_numeric_mixed_cross_ENTIRE_profile_invariant firstSelected secondSelected firstRemainder secondRemainder
        sameSelected sameRemainder]
  · rw [ite_eq_right filled,ite_eq_right filled]

/-- ENTIRE original assembly stock on ALL cycle-selection vectors,
with EXACT repeated-cycle binomials and full source/assembly keys. -/
theorem election_numeric_mixed_assembly_stock_ENTIRE_vector_recursion (profile : NumericCycleProfile)
    (inventory : Nat → Nat) (nonempty : Nonempty (NumericCycleProfileVertex profile)) :
    electionNumericMixedAssemblyStock profile inventory =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector *
          electionNumericMixedAssemblySourceConvolution (numericCycleSelectedProfile profile vector)
            (numericCycleRemainderProfile profile vector) inventory)).sum := by
  have actual := election_mixed_assembly_stock_ENTIRE_original_source_stock_convolution
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory nonempty
  refine actual.trans ((congrArg List.sum (List.map_congr_left (fun selected _ =>
    election_mixed_assembly_source_convolution_ENTIRE_actual_numeric_profiles
      (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected inventory))).trans ?_)
  apply numeric_invariant_profile_vector_sum profile (fun selected remainder =>
    electionNumericMixedAssemblySourceConvolution selected remainder inventory)
  intro firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder
  exact election_numeric_mixed_assembly_convolution_ENTIRE_profile_invariant
    firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder inventory


/-- Literal tuple adapter to the independently defined whole original
mixed assembly stock, with EVERY complete target inventory retained. -/
noncomputable def electionMixedAssemblyWordStock (word : List Nat) (inventory : Nat → Nat) : Int :=
  if positive : ∀ length,length ∈ word → 0<length then
    electionNumericMixedAssemblyStock (standaloneUnlabeledWordProfile word positive) inventory else 0

noncomputable def electionMixedAssemblyWordConvolution (selected remainder : List Nat) (inventory : Nat → Nat) : Int :=
  if selectedPositive : ∀ length,length ∈ selected → 0<length then
    if remainderPositive : ∀ length,length ∈ remainder → 0<length then
      electionNumericMixedAssemblySourceConvolution (standaloneUnlabeledWordProfile selected selectedPositive)
        (standaloneUnlabeledWordProfile remainder remainderPositive) inventory else 0
  else 0

theorem election_mixed_assembly_word_ENTIRE_numeric_profile (profile : NumericCycleProfile) (inventory : Nat → Nat) :
    electionMixedAssemblyWordStock (unrestrictedCycleProfileWord profile) inventory=electionNumericMixedAssemblyStock profile inventory := by
  unfold electionMixedAssemblyWordStock
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  exact election_numeric_mixed_assembly_stock_ENTIRE_profile_invariant _ profile
    (funext (unrestricted_profile_word_multiplicity profile)) inventory

theorem election_mixed_assembly_word_convolution_ENTIRE_numeric_profiles (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) :
    electionMixedAssemblyWordConvolution (unrestrictedCycleProfileWord selected) (unrestrictedCycleProfileWord remainder) inventory =
      electionNumericMixedAssemblySourceConvolution selected remainder inventory := by
  unfold electionMixedAssemblyWordConvolution
  rw [dite_eq_left (unrestricted_profile_word_positive selected),dite_eq_left (unrestricted_profile_word_positive remainder)]
  exact election_numeric_mixed_assembly_convolution_ENTIRE_profile_invariant _ selected _ remainder
    (funext (unrestricted_profile_word_multiplicity selected)) (funext (unrestricted_profile_word_multiplicity remainder)) inventory

/-- The source's empty-support skip is derived from the actual original
zero-domain source sign, not imposed by a chosen assembly grammar. -/
theorem election_mixed_assembly_word_convolution_ENTIRE_empty_selected (remainder : List Nat) (inventory : Nat → Nat) :
    electionMixedAssemblyWordConvolution [] remainder inventory=0 := by
  unfold electionMixedAssemblyWordConvolution
  rw [dite_eq_left (by simp)]
  by_cases positive : ∀ length,length ∈ remainder → 0<length
  · rw [dite_eq_left positive]
    unfold electionNumericMixedAssemblySourceConvolution
    rw [standalone_unlabeled_word_profile_mass]
    simp only [List.sum_nil,Nat.lt_irrefl,ite_false]
  · rw [dite_eq_right positive]

end ReducibleFlow.Formal
