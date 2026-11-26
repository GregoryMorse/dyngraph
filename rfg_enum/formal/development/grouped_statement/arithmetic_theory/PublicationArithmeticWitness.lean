module
public import PublicationArithmeticModels

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
universe u v w z
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem nativeArithmeticElectionProducer : UnifiedElectionProducerSpecification :=
  unified_election_producer_specification_iff.mpr
    ⟨compiled_some_election_package, bare_every_election_package⟩

def nativePublicationArithmeticData1 : PublicationArithmeticData1 where
  ComponentEntryAt {V : Type} (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) := ⟨@ReducibleFlow.Formal.ComponentEntryAt V E C h, rfl⟩
  ExactlyOnePredecessor {V : Type} (E : V → V → Prop) (v : V) := ⟨@ReducibleFlow.Formal.ExactlyOnePredecessor V E v, rfl⟩
  ExactlyTwoPredecessors {V : Type} (E : V → V → Prop) (v : V) := ⟨@ReducibleFlow.Formal.ExactlyTwoPredecessors V E v, rfl⟩
  electionAVBlockPhi (n : Nat) := ⟨@ReducibleFlow.Formal.electionAVBlockPhi n, rfl⟩
  electionT2ActualExcludedWord {N : Type} (vertices : FiniteListing N) (excluded : N→ Prop) := ⟨@ReducibleFlow.Formal.electionT2ActualExcludedWord N vertices excluded, rfl⟩
  electionT2ActualRetainedNonrootWord {N : Type} (vertices : FiniteListing N) (root : N) (excluded : N→ Prop) := ⟨@ReducibleFlow.Formal.electionT2ActualRetainedNonrootWord N vertices root excluded, rfl⟩
  electionT2EqSourceTreeTupleNodes (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) := ⟨@ReducibleFlow.Formal.electionT2EqSourceTreeTupleNodes root retained excluded, rfl⟩
  electionT2PhysicalChoiceRetainedWord {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) := ⟨@ReducibleFlow.Formal.electionT2PhysicalChoiceRetainedWord N vertices nodes data, rfl⟩
  expandMassHistogram {C : Type} (labels : List C) (mass : C → Nat) (counts : C → Nat) := ⟨@ReducibleFlow.Formal.expandMassHistogram C labels mass counts, rfl⟩
  numericCycleCentralizerFactor (profile : NumericCycleProfile) := ⟨@ReducibleFlow.Formal.numericCycleCentralizerFactor profile, rfl⟩
  numericCycleProfileWeight (profile : NumericCycleProfile) := ⟨@ReducibleFlow.Formal.numericCycleProfileWeight profile, rfl⟩
  sortedMassList (weights : List Nat) := ⟨@ReducibleFlow.Formal.sortedMassList weights, rfl⟩
  standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) := ⟨@ReducibleFlow.Formal.standaloneUnlabeledDivisibleWord period word, rfl⟩
  standaloneUnlabeledMsChoice (word selected : List Nat) := ⟨@ReducibleFlow.Formal.standaloneUnlabeledMsChoice word selected, rfl⟩
  unrestrictedCycleCross (left right : List Nat) := ⟨@ReducibleFlow.Formal.unrestrictedCycleCross left right, rfl⟩
  unrestrictedCycleProfileWord (profile : NumericCycleProfile) := ⟨@ReducibleFlow.Formal.unrestrictedCycleProfileWord profile, rfl⟩
  GammaWordValid (word : List GammaNode) := ⟨@ReducibleFlow.Statement.GammaWordValid word, rfl⟩
  electionOrdinaryPrimitive (period : Nat) (word : List Nat) := ⟨@ReducibleFlow.Statement.electionOrdinaryPrimitive period word, by
    classical
    unfold ReducibleFlow.Statement.electionOrdinaryPrimitive
    split_ifs <;> rfl⟩

def nativePublicationArithmeticData2 : PublicationArithmeticData2 where
  arithmeticPrefix := nativePublicationArithmeticData1
  electionPhysicalOrbitNumber (mode : ElectionMode) (loops : Bool) (n : Nat) := ⟨@ReducibleFlow.Statement.electionPhysicalOrbitNumber mode loops n, rfl⟩
  electionStrongPhysical {V : Type} (mode : ElectionMode) (action : LabelIso V V) := ⟨@ReducibleFlow.Statement.electionStrongPhysical V mode action, rfl⟩
  everywhere (n : Nat) := ⟨@ReducibleFlow.Statement.everywhere n, rfl⟩
  fanEndpoint {V : Type} [fieldInstance1 : Finite V] (root : V) (fallback : Nat) (observe : V → Nat) := ⟨@ReducibleFlow.Statement.fanEndpoint V fieldInstance1 root fallback observe, rfl⟩
  gammaCrossingFactor {V : Type} (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) (graph : GammaFixedGraph action) (orbit : PermutationOrbit (action.product action)) := ⟨@ReducibleFlow.Statement.gammaCrossingFactor V action gamma graph orbit, rfl⟩
  gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) := ⟨@ReducibleFlow.Statement.gammaExcluded V choice v, rfl⟩
  gammaParentWeight (parent : GammaNode) (childPeriod : Nat) := ⟨@ReducibleFlow.Statement.gammaParentWeight parent childPeriod, rfl⟩
  headers {n : Nat} (E : Fin n → Fin n → Prop) := ⟨@ReducibleFlow.Statement.headers n E, rfl⟩
  massWeight {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (E : V → V → Prop) := ⟨@ReducibleFlow.Statement.massWeight V fieldInstance1 capacity E, rfl⟩
  moment (n s : Nat) := ⟨@ReducibleFlow.Statement.moment n s, rfl⟩
  partitionSign {V : Type} (partition : Setoid V) := ⟨@ReducibleFlow.Statement.partitionSign V partition, rfl⟩
  retainedMass {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) := ⟨@ReducibleFlow.Statement.retainedMass V fieldInstance1 weight allowed, rfl⟩
  somewhere (n : Nat) := ⟨@ReducibleFlow.Statement.somewhere n, rfl⟩
  standardGammaDeterminant {V : Type} [fieldInstance1 : Finite V] (matrix : V → V → Int) := ⟨@ReducibleFlow.Statement.standardGammaDeterminant V fieldInstance1 matrix, rfl⟩
  strongRoot := ⟨@ReducibleFlow.Statement.strongRoot, rfl⟩
  twoHeaderMassCoordinates (first second : Nat) (weights : List Nat) := ⟨@ReducibleFlow.Statement.twoHeaderMassCoordinates first second weights, rfl⟩
  NonSourceElectionRegions {V : Type} (E : V → V → Prop) := ⟨@ReducibleFlow.Formal.NonSourceElectionRegions V E, rfl⟩
  arithmeticCycleClassWeight (profile : NumericCycleProfile) := ⟨@ReducibleFlow.Formal.arithmeticCycleClassWeight profile, rfl⟩

def nativePublicationArithmeticData3 : PublicationArithmeticData3 where
  arithmeticPrefix := nativePublicationArithmeticData2
  electionT2EqInitial (word : List Nat) := ⟨@ReducibleFlow.Formal.electionT2EqInitial word, rfl⟩
  electionT2EqSourceBlockReturnedOrbit (root : Nat×List Nat) (retained : List (Nat×List Nat)) := ⟨@ReducibleFlow.Formal.electionT2EqSourceBlockReturnedOrbit root retained, rfl⟩
  sortedMassValues (weights : List Nat) := ⟨@ReducibleFlow.Formal.sortedMassValues weights, rfl⟩
  standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) := ⟨@ReducibleFlow.Formal.standaloneUnlabeledGamma period largest selected, rfl⟩
  cOrdinaryPrimitive := ⟨@ReducibleFlow.Statement.cOrdinaryPrimitive, ReducibleFlow.Statement.ordinary_component_port_native⟩
  distribution (n j : Nat) := ⟨@ReducibleFlow.Statement.distribution n j, rfl⟩
  electionStrong (mode : ElectionMode) := ⟨@ReducibleFlow.Statement.electionStrong mode, rfl⟩
  electionValidPrimitive (mode : ElectionMode) (word : List Nat) := ⟨@ReducibleFlow.Statement.electionValidPrimitive mode word, rfl⟩
  fixedRootFactor {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) (root : V) := ⟨@ReducibleFlow.Statement.fixedRootFactor V fieldInstance1 weight allowed root, rfl⟩
  flatFanMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) (different : b≠a) (observe : V → Nat) := ⟨@ReducibleFlow.Statement.flatFanMass V fieldInstance1 capacity a b different observe, rfl⟩
  gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))) (row column : Fin n) := ⟨@ReducibleFlow.Statement.gammaMinor n nodes parents row column, rfl⟩
  gammaPhysicalCensus {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) := ⟨@ReducibleFlow.Statement.gammaPhysicalCensus V fieldInstance1 action gamma, rfl⟩
  gammaPhysicalCycle {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (base : V) (gamma : PermutationOrbit action → List Nat) := ⟨@ReducibleFlow.Statement.gammaPhysicalCycle V fieldInstance1 action base gamma, by
    classical
    unfold ReducibleFlow.Statement.gammaPhysicalCycle
    split_ifs <;> rfl⟩
  gammaTreeWeight {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (parent : V → V) := ⟨@ReducibleFlow.Statement.gammaTreeWeight V fieldInstance1 nodes root parent, rfl⟩
  headerMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) := ⟨@ReducibleFlow.Statement.headerMass V fieldInstance1 capacity, rfl⟩
  ordinaryKernel (n : Nat) := ⟨@ReducibleFlow.Statement.ordinaryKernel n, rfl⟩
  partitionCapacity {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (block : Quotient partition) := ⟨@ReducibleFlow.Statement.partitionCapacity V fieldInstance1 partition weight allowed block, rfl⟩
  predecessorMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b p : V) := ⟨@ReducibleFlow.Statement.predecessorMass V fieldInstance1 capacity a b p, rfl⟩

def nativePublicationArithmeticData4 : PublicationArithmeticData4 where
  arithmeticPrefix := nativePublicationArithmeticData3
  terminalMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) := ⟨@ReducibleFlow.Statement.terminalMass V fieldInstance1 capacity a b, rfl⟩
  twoRootMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) := ⟨@ReducibleFlow.Statement.twoRootMass V fieldInstance1 capacity a b, rfl⟩
  unsignedBlock {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) := ⟨@ReducibleFlow.Statement.unsignedBlock V fieldInstance1 weight allowed, rfl⟩
  compactMassRemainder (weights selected : List Nat) := ⟨@ReducibleFlow.Formal.compactMassRemainder weights selected, rfl⟩
  electionT2PhysicalChoiceReturnedKey {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) := ⟨@ReducibleFlow.Formal.electionT2PhysicalChoiceReturnedKey N vertices nodes data, rfl⟩
  massCounterRows (weights : List Nat) := ⟨@ReducibleFlow.Formal.massCounterRows weights, rfl⟩
  bareEveryWordFraction := ⟨@ReducibleFlow.Statement.bareEveryWordFraction, ReducibleFlow.Statement.every_root_fraction_port_native⟩
  closedFanTotal := ⟨@ReducibleFlow.Statement.closedFanTotal, ReducibleFlow.Statement.fan_total_output_native⟩
  closedTwoHeaderMass := ⟨@ReducibleFlow.Statement.closedTwoHeaderMass, ReducibleFlow.Statement.two_root_mass_output_native⟩
  correctionKernel (mode : ElectionMode) (n : Nat) := ⟨@ReducibleFlow.Statement.correctionKernel mode n, rfl⟩
  fanBlockMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) {a b : V} (block : AnchoredBlock V a b) (observe : V → Nat) := ⟨@ReducibleFlow.Statement.fanBlockMass V fieldInstance1 capacity a b block observe, rfl⟩
  gammaNumericCensus (word : List GammaNode) := ⟨@ReducibleFlow.Statement.gammaNumericCensus word, rfl⟩
  gammaTreeSum {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (allowed : V → Prop) := ⟨@ReducibleFlow.Statement.gammaTreeSum V fieldInstance1 nodes root allowed, rfl⟩
  groupedHeaderMass := ⟨@ReducibleFlow.Statement.groupedHeaderMass, ReducibleFlow.Statement.header_mass_output_native⟩
  partitionFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) := ⟨@ReducibleFlow.Statement.partitionFactor V fieldInstance1 partition weight allowed, rfl⟩
  protectedBlockFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) (block : Quotient partition) := ⟨@ReducibleFlow.Statement.protectedBlockFactor V fieldInstance1 partition weight allowed a b block, rfl⟩
  retainedSubsetKernel (weights : List Nat) (total : Nat) := ⟨@ReducibleFlow.Statement.retainedSubsetKernel weights total, rfl⟩
  standaloneUnlabeledMsSub (word selected : List Nat) := ⟨@ReducibleFlow.Formal.standaloneUnlabeledMsSub word selected, rfl⟩

def nativePublicationArithmeticData5 : PublicationArithmeticData5 where
  arithmeticPrefix := nativePublicationArithmeticData4
  standaloneUnlabeledMsSubs (word : List Nat) := ⟨@ReducibleFlow.Formal.standaloneUnlabeledMsSubs word, rfl⟩
  bareEveryWordCount (word : List Nat) := ⟨@ReducibleFlow.Statement.bareEveryWordCount word, rfl⟩
  closedCanonicalTwoHeaderMass (first second : Nat) (weights : List Nat) := ⟨@ReducibleFlow.Statement.closedCanonicalTwoHeaderMass first second weights, rfl⟩
  gammaBlockCoefficient {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (choice : GammaChoice V) := ⟨@ReducibleFlow.Statement.gammaBlockCoefficient V fieldInstance1 vertices nodes choice, rfl⟩
  gammaPartitionWord {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I) (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) := ⟨@ReducibleFlow.Statement.gammaPartitionWord I cycles nodes partition choices, rfl⟩
  groupedMassKernel := ⟨@ReducibleFlow.Statement.groupedMassKernel, ReducibleFlow.Statement.retained_kernel_output_native⟩
  protectedFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) := ⟨@ReducibleFlow.Statement.protectedFactor V fieldInstance1 partition weight allowed a b, rfl⟩
  electionAssemblyStep (blocks children : ElectionStock) (word : List Nat) (observe : KeyObservation) := ⟨@ReducibleFlow.Statement.electionAssemblyStep blocks children word observe, rfl⟩
  electionSourceStep (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (children : ElectionStock) (word : List Nat) (observe : KeyObservation) := ⟨@ReducibleFlow.Statement.electionSourceStep ordinary valid children word observe, rfl⟩
  gammaPartitionCensus {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (partition : Setoid V) (observe : List GammaNode → Int) := ⟨@ReducibleFlow.Statement.gammaPartitionCensus V fieldInstance1 vertices nodes partition observe, rfl⟩
  gammaInverseSum {I : Type} [fieldInstance1 : Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode) (lookup : List GammaNode → Int) := ⟨@ReducibleFlow.Statement.gammaInverseSum I fieldInstance1 cycles nodes lookup, rfl⟩
  sccPrograms := ⟨electionSCCPrograms, scc_program_equations_native⟩
  electionFixedFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (word : List Nat) := ⟨@ReducibleFlow.Statement.electionFixedFunctional ordinary valid word, rfl⟩
  gammaCompilerStep (word : List GammaNode) (previous : GammaEarlier word) := ⟨@ReducibleFlow.Statement.gammaCompilerStep word previous, rfl⟩
  gammaCompiler := ⟨gammaCompiler, gamma_program_equation_native⟩
  compiledSomePrimitive (word : List Nat) := ⟨@ReducibleFlow.Statement.compiledSomePrimitive word, rfl⟩
  electionPrimitiveCompiler := ⟨@ReducibleFlow.Statement.electionPrimitiveCompiler, rfl⟩
  electionModeFixed (mode : ElectionMode) (word : List Nat) := ⟨@ReducibleFlow.Statement.electionModeFixed mode word, rfl⟩

def nativePublicationArithmeticData6 : PublicationArithmeticData6 where
  arithmeticPrefix := nativePublicationArithmeticData5
  electionModeNumerator (mode : ElectionMode) (loops : Bool) (n : Nat) := ⟨@ReducibleFlow.Statement.electionModeNumerator mode loops n, rfl⟩

def publicationArithmetic : PublicationArithmetic where
  arithmeticPrefix := nativePublicationArithmeticData6
  claim_someComponents := geometry_package.someElection
  claim_everyComponents := geometry_package.everyElection
  claim_moments_binomial := moment_package.binomial
  claim_moments_inversion := moment_package.inversion
  claim_moments_noSingleHeader := moment_package.noSingleHeader
  claim_moments_singletonClassEmpty := moment_package.singletonClassEmpty
  claim_moments_somewhereCount := moment_package.somewhereCount
  claim_moments_oneRoot := moment_package.oneRoot
  claim_moments_allRoots := moment_package.allRoots
  claim_moments_everywhereClass := moment_package.everywhereClass
  claim_moments_total := moment_package.total
  claim_labeledElections := by
    intro mode
    obtain ⟨B, D, h⟩ := election_package mode
    exact ⟨B, D, h.blockEmpty, h.blockAbove, h.blockZero, h.blockStep, h.dagEmpty, h.dagAbove, h.dagZero, h.dagStep, h.graphCount⟩
  claim_massRecurrence_recurrence := mass_package.recurrence
  claim_massRecurrence_decreases := mass_package.decreases
  claim_massRecurrence_singleton := mass_package.singleton
  claim_massRecurrence_unit := mass_package.unit
  claim_gamma_recurrence := gamma_physical_package.recurrence
  claim_gamma_decreases := gamma_physical_package.decreases
  claim_determinant := unified_gamma_determinant_package
  claim_producers_gamma := nativeArithmeticElectionProducer.gamma
  claim_producers_primitive := nativeArithmeticElectionProducer.primitive
  claim_producers_fixed := nativeArithmeticElectionProducer.fixed
  claim_producers_classes := nativeArithmeticElectionProducer.classes
  claim_massKernel_above := grouped_mass_kernel_package.above
  claim_massKernel_singleton := grouped_mass_kernel_package.singleton
  claim_massUnit := grouped_mass_evaluation_package.unit
  claim_terminalStructure_structureTheorem := terminal_package.structureTheorem
  claim_terminalStructure_count := terminal_package.count
  claim_terminalFans_recurrence := fan_package.recurrence
  claim_terminalFans_decreases := fan_package.decreases
  claim_terminalFans_total := fan_package.total
  claim_twoAllLabels := closed_two_header_package.allLabels
  claim_twoSecondMoment := closed_two_header_package.secondMoment
  claim_twoRootRecurrence_recurrence := protected_package.recurrence
  claim_standard_gamma_block_determinant := @ReducibleFlow.Statement.standard_gamma_block_determinant
  claim_gamma_partition_word_length := @ReducibleFlow.Statement.gamma_partition_word_length
  claim_gamma_partition_word_strictly_shorter := @ReducibleFlow.Statement.gamma_partition_word_strictly_shorter
  claim_gamma_unit_census := @ReducibleFlow.Statement.gamma_unit_census
  claim_gamma_empty_census := @ReducibleFlow.Statement.gamma_empty_census
  claim_gamma_singleton_census := @ReducibleFlow.Statement.gamma_singleton_census

#print axioms publicationArithmetic
end ReducibleFlow.Statement
