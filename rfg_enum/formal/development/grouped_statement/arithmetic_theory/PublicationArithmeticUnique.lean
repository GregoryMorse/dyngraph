module
public import PublicationArithmeticWitness

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem arithmetic_data_1_unique (candidate : PublicationArithmeticData1) :
    candidate = nativePublicationArithmeticData1 := by
  rcases candidate with ⟨data_ComponentEntryAt, data_ExactlyOnePredecessor, data_ExactlyTwoPredecessors, data_electionAVBlockPhi, data_electionT2ActualExcludedWord, data_electionT2ActualRetainedNonrootWord, data_electionT2EqSourceTreeTupleNodes, data_electionT2PhysicalChoiceRetainedWord, data_expandMassHistogram, data_numericCycleCentralizerFactor, data_numericCycleProfileWeight, data_sortedMassList, data_standaloneUnlabeledDivisibleWord, data_standaloneUnlabeledMsChoice, data_unrestrictedCycleCross, data_unrestrictedCycleProfileWord, data_GammaWordValid, data_electionOrdinaryPrimitive⟩
  have fix_ComponentEntryAt : @data_ComponentEntryAt = (fun {V : Type} (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) => ⟨@ReducibleFlow.Formal.ComponentEntryAt V E C h, rfl⟩) := by
    funext V E C h
    apply Subtype.ext
    exact (@data_ComponentEntryAt V E C h).property
  cases fix_ComponentEntryAt
  have fix_ExactlyOnePredecessor : @data_ExactlyOnePredecessor = (fun {V : Type} (E : V → V → Prop) (v : V) => ⟨@ReducibleFlow.Formal.ExactlyOnePredecessor V E v, rfl⟩) := by
    funext V E v
    apply Subtype.ext
    exact (@data_ExactlyOnePredecessor V E v).property
  cases fix_ExactlyOnePredecessor
  have fix_ExactlyTwoPredecessors : @data_ExactlyTwoPredecessors = (fun {V : Type} (E : V → V → Prop) (v : V) => ⟨@ReducibleFlow.Formal.ExactlyTwoPredecessors V E v, rfl⟩) := by
    funext V E v
    apply Subtype.ext
    exact (@data_ExactlyTwoPredecessors V E v).property
  cases fix_ExactlyTwoPredecessors
  have fix_electionAVBlockPhi : @data_electionAVBlockPhi = (fun (n : Nat) => ⟨@ReducibleFlow.Formal.electionAVBlockPhi n, rfl⟩) := by
    funext n
    apply Subtype.ext
    exact (@data_electionAVBlockPhi n).property
  cases fix_electionAVBlockPhi
  have fix_electionT2ActualExcludedWord : @data_electionT2ActualExcludedWord = (fun {N : Type} (vertices : FiniteListing N) (excluded : N→ Prop) => ⟨@ReducibleFlow.Formal.electionT2ActualExcludedWord N vertices excluded, rfl⟩) := by
    funext N vertices excluded
    apply Subtype.ext
    exact (@data_electionT2ActualExcludedWord N vertices excluded).property
  cases fix_electionT2ActualExcludedWord
  have fix_electionT2ActualRetainedNonrootWord : @data_electionT2ActualRetainedNonrootWord = (fun {N : Type} (vertices : FiniteListing N) (root : N) (excluded : N→ Prop) => ⟨@ReducibleFlow.Formal.electionT2ActualRetainedNonrootWord N vertices root excluded, rfl⟩) := by
    funext N vertices root excluded
    apply Subtype.ext
    exact (@data_electionT2ActualRetainedNonrootWord N vertices root excluded).property
  cases fix_electionT2ActualRetainedNonrootWord
  have fix_electionT2EqSourceTreeTupleNodes : @data_electionT2EqSourceTreeTupleNodes = (fun (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) => ⟨@ReducibleFlow.Formal.electionT2EqSourceTreeTupleNodes root retained excluded, rfl⟩) := by
    funext root retained excluded
    apply Subtype.ext
    exact (@data_electionT2EqSourceTreeTupleNodes root retained excluded).property
  cases fix_electionT2EqSourceTreeTupleNodes
  have fix_electionT2PhysicalChoiceRetainedWord : @data_electionT2PhysicalChoiceRetainedWord = (fun {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) => ⟨@ReducibleFlow.Formal.electionT2PhysicalChoiceRetainedWord N vertices nodes data, rfl⟩) := by
    funext N vertices nodes data
    apply Subtype.ext
    exact (@data_electionT2PhysicalChoiceRetainedWord N vertices nodes data).property
  cases fix_electionT2PhysicalChoiceRetainedWord
  have fix_expandMassHistogram : @data_expandMassHistogram = (fun {C : Type} (labels : List C) (mass : C → Nat) (counts : C → Nat) => ⟨@ReducibleFlow.Formal.expandMassHistogram C labels mass counts, rfl⟩) := by
    funext C labels mass counts
    apply Subtype.ext
    exact (@data_expandMassHistogram C labels mass counts).property
  cases fix_expandMassHistogram
  have fix_numericCycleCentralizerFactor : @data_numericCycleCentralizerFactor = (fun (profile : NumericCycleProfile) => ⟨@ReducibleFlow.Formal.numericCycleCentralizerFactor profile, rfl⟩) := by
    funext profile
    apply Subtype.ext
    exact (@data_numericCycleCentralizerFactor profile).property
  cases fix_numericCycleCentralizerFactor
  have fix_numericCycleProfileWeight : @data_numericCycleProfileWeight = (fun (profile : NumericCycleProfile) => ⟨@ReducibleFlow.Formal.numericCycleProfileWeight profile, rfl⟩) := by
    funext profile
    apply Subtype.ext
    exact (@data_numericCycleProfileWeight profile).property
  cases fix_numericCycleProfileWeight
  have fix_sortedMassList : @data_sortedMassList = (fun (weights : List Nat) => ⟨@ReducibleFlow.Formal.sortedMassList weights, rfl⟩) := by
    funext weights
    apply Subtype.ext
    exact (@data_sortedMassList weights).property
  cases fix_sortedMassList
  have fix_standaloneUnlabeledDivisibleWord : @data_standaloneUnlabeledDivisibleWord = (fun (period : Nat) (word : List Nat) => ⟨@ReducibleFlow.Formal.standaloneUnlabeledDivisibleWord period word, rfl⟩) := by
    funext period word
    apply Subtype.ext
    exact (@data_standaloneUnlabeledDivisibleWord period word).property
  cases fix_standaloneUnlabeledDivisibleWord
  have fix_standaloneUnlabeledMsChoice : @data_standaloneUnlabeledMsChoice = (fun (word selected : List Nat) => ⟨@ReducibleFlow.Formal.standaloneUnlabeledMsChoice word selected, rfl⟩) := by
    funext word selected
    apply Subtype.ext
    exact (@data_standaloneUnlabeledMsChoice word selected).property
  cases fix_standaloneUnlabeledMsChoice
  have fix_unrestrictedCycleCross : @data_unrestrictedCycleCross = (fun (left right : List Nat) => ⟨@ReducibleFlow.Formal.unrestrictedCycleCross left right, rfl⟩) := by
    funext left right
    apply Subtype.ext
    exact (@data_unrestrictedCycleCross left right).property
  cases fix_unrestrictedCycleCross
  have fix_unrestrictedCycleProfileWord : @data_unrestrictedCycleProfileWord = (fun (profile : NumericCycleProfile) => ⟨@ReducibleFlow.Formal.unrestrictedCycleProfileWord profile, rfl⟩) := by
    funext profile
    apply Subtype.ext
    exact (@data_unrestrictedCycleProfileWord profile).property
  cases fix_unrestrictedCycleProfileWord
  have fix_GammaWordValid : @data_GammaWordValid = (fun (word : List GammaNode) => ⟨@ReducibleFlow.Statement.GammaWordValid word, rfl⟩) := by
    funext word
    apply Subtype.ext
    exact (@data_GammaWordValid word).property
  cases fix_GammaWordValid
  have fix_electionOrdinaryPrimitive : @data_electionOrdinaryPrimitive = (fun (period : Nat) (word : List Nat) => ⟨@ReducibleFlow.Statement.electionOrdinaryPrimitive period word, by
    classical
    unfold ReducibleFlow.Statement.electionOrdinaryPrimitive
    split_ifs <;> rfl⟩) := by
    funext period word
    apply Subtype.ext
    exact (@data_electionOrdinaryPrimitive period word).property.trans (show @ReducibleFlow.Statement.electionOrdinaryPrimitive period word = _ from by
        classical
        unfold ReducibleFlow.Statement.electionOrdinaryPrimitive
        split_ifs <;> rfl).symm
  cases fix_electionOrdinaryPrimitive
  rfl

theorem arithmetic_data_2_unique (candidate : PublicationArithmeticData2) :
    candidate = nativePublicationArithmeticData2 := by
  rcases candidate with ⟨previous, data_electionPhysicalOrbitNumber, data_electionStrongPhysical, data_everywhere, data_fanEndpoint, data_gammaCrossingFactor, data_gammaExcluded, data_gammaParentWeight, data_headers, data_massWeight, data_moment, data_partitionSign, data_retainedMass, data_somewhere, data_standardGammaDeterminant, data_strongRoot, data_twoHeaderMassCoordinates, data_NonSourceElectionRegions, data_arithmeticCycleClassWeight⟩
  cases arithmetic_data_1_unique previous
  have fix_electionPhysicalOrbitNumber : @data_electionPhysicalOrbitNumber = (fun (mode : ElectionMode) (loops : Bool) (n : Nat) => ⟨@ReducibleFlow.Statement.electionPhysicalOrbitNumber mode loops n, rfl⟩) := by
    funext mode loops n
    apply Subtype.ext
    exact (@data_electionPhysicalOrbitNumber mode loops n).property
  cases fix_electionPhysicalOrbitNumber
  have fix_electionStrongPhysical : @data_electionStrongPhysical = (fun {V : Type} (mode : ElectionMode) (action : LabelIso V V) => ⟨@ReducibleFlow.Statement.electionStrongPhysical V mode action, rfl⟩) := by
    funext V mode action
    apply Subtype.ext
    exact (@data_electionStrongPhysical V mode action).property
  cases fix_electionStrongPhysical
  have fix_everywhere : @data_everywhere = (fun (n : Nat) => ⟨@ReducibleFlow.Statement.everywhere n, rfl⟩) := by
    funext n
    apply Subtype.ext
    exact (@data_everywhere n).property
  cases fix_everywhere
  have fix_fanEndpoint : @data_fanEndpoint = (fun {V : Type} [fieldInstance1 : Finite V] (root : V) (fallback : Nat) (observe : V → Nat) => ⟨@ReducibleFlow.Statement.fanEndpoint V fieldInstance1 root fallback observe, rfl⟩) := by
    funext V fieldInstance1 root fallback observe
    apply Subtype.ext
    exact (@data_fanEndpoint V fieldInstance1 root fallback observe).property
  cases fix_fanEndpoint
  have fix_gammaCrossingFactor : @data_gammaCrossingFactor = (fun {V : Type} (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) (graph : GammaFixedGraph action) (orbit : PermutationOrbit (action.product action)) => ⟨@ReducibleFlow.Statement.gammaCrossingFactor V action gamma graph orbit, rfl⟩) := by
    funext V action gamma graph orbit
    apply Subtype.ext
    exact (@data_gammaCrossingFactor V action gamma graph orbit).property
  cases fix_gammaCrossingFactor
  have fix_gammaExcluded : @data_gammaExcluded = (fun {V : Type} (choice : GammaChoice V) (v : V) => ⟨@ReducibleFlow.Statement.gammaExcluded V choice v, rfl⟩) := by
    funext V choice v
    apply Subtype.ext
    exact (@data_gammaExcluded V choice v).property
  cases fix_gammaExcluded
  have fix_gammaParentWeight : @data_gammaParentWeight = (fun (parent : GammaNode) (childPeriod : Nat) => ⟨@ReducibleFlow.Statement.gammaParentWeight parent childPeriod, rfl⟩) := by
    funext parent childPeriod
    apply Subtype.ext
    exact (@data_gammaParentWeight parent childPeriod).property
  cases fix_gammaParentWeight
  have fix_headers : @data_headers = (fun {n : Nat} (E : Fin n → Fin n → Prop) => ⟨@ReducibleFlow.Statement.headers n E, rfl⟩) := by
    funext n E
    apply Subtype.ext
    exact (@data_headers n E).property
  cases fix_headers
  have fix_massWeight : @data_massWeight = (fun {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (E : V → V → Prop) => ⟨@ReducibleFlow.Statement.massWeight V fieldInstance1 capacity E, rfl⟩) := by
    funext V fieldInstance1 capacity E
    apply Subtype.ext
    exact (@data_massWeight V fieldInstance1 capacity E).property
  cases fix_massWeight
  have fix_moment : @data_moment = (fun (n s : Nat) => ⟨@ReducibleFlow.Statement.moment n s, rfl⟩) := by
    funext n s
    apply Subtype.ext
    exact (@data_moment n s).property
  cases fix_moment
  have fix_partitionSign : @data_partitionSign = (fun {V : Type} (partition : Setoid V) => ⟨@ReducibleFlow.Statement.partitionSign V partition, rfl⟩) := by
    funext V partition
    apply Subtype.ext
    exact (@data_partitionSign V partition).property
  cases fix_partitionSign
  have fix_retainedMass : @data_retainedMass = (fun {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) => ⟨@ReducibleFlow.Statement.retainedMass V fieldInstance1 weight allowed, rfl⟩) := by
    funext V fieldInstance1 weight allowed
    apply Subtype.ext
    exact (@data_retainedMass V fieldInstance1 weight allowed).property
  cases fix_retainedMass
  have fix_somewhere : @data_somewhere = (fun (n : Nat) => ⟨@ReducibleFlow.Statement.somewhere n, rfl⟩) := by
    funext n
    apply Subtype.ext
    exact (@data_somewhere n).property
  cases fix_somewhere
  have fix_standardGammaDeterminant : @data_standardGammaDeterminant = (fun {V : Type} [fieldInstance1 : Finite V] (matrix : V → V → Int) => ⟨@ReducibleFlow.Statement.standardGammaDeterminant V fieldInstance1 matrix, rfl⟩) := by
    funext V fieldInstance1 matrix
    apply Subtype.ext
    exact (@data_standardGammaDeterminant V fieldInstance1 matrix).property
  cases fix_standardGammaDeterminant
  have fix_strongRoot : @data_strongRoot = ⟨@ReducibleFlow.Statement.strongRoot, rfl⟩ := by
    apply Subtype.ext
    exact (@data_strongRoot).property
  cases fix_strongRoot
  have fix_twoHeaderMassCoordinates : @data_twoHeaderMassCoordinates = (fun (first second : Nat) (weights : List Nat) => ⟨@ReducibleFlow.Statement.twoHeaderMassCoordinates first second weights, rfl⟩) := by
    funext first second weights
    apply Subtype.ext
    exact (@data_twoHeaderMassCoordinates first second weights).property
  cases fix_twoHeaderMassCoordinates
  have fix_NonSourceElectionRegions : @data_NonSourceElectionRegions = (fun {V : Type} (E : V → V → Prop) => ⟨@ReducibleFlow.Formal.NonSourceElectionRegions V E, rfl⟩) := by
    funext V E
    apply Subtype.ext
    exact (@data_NonSourceElectionRegions V E).property
  cases fix_NonSourceElectionRegions
  have fix_arithmeticCycleClassWeight : @data_arithmeticCycleClassWeight = (fun (profile : NumericCycleProfile) => ⟨@ReducibleFlow.Formal.arithmeticCycleClassWeight profile, rfl⟩) := by
    funext profile
    apply Subtype.ext
    exact (@data_arithmeticCycleClassWeight profile).property
  cases fix_arithmeticCycleClassWeight
  rfl

theorem arithmetic_data_3_unique (candidate : PublicationArithmeticData3) :
    candidate = nativePublicationArithmeticData3 := by
  rcases candidate with ⟨previous, data_electionT2EqInitial, data_electionT2EqSourceBlockReturnedOrbit, data_sortedMassValues, data_standaloneUnlabeledGamma, data_cOrdinaryPrimitive, data_distribution, data_electionStrong, data_electionValidPrimitive, data_fixedRootFactor, data_flatFanMass, data_gammaMinor, data_gammaPhysicalCensus, data_gammaPhysicalCycle, data_gammaTreeWeight, data_headerMass, data_ordinaryKernel, data_partitionCapacity, data_predecessorMass⟩
  cases arithmetic_data_2_unique previous
  have fix_electionT2EqInitial : @data_electionT2EqInitial = (fun (word : List Nat) => ⟨@ReducibleFlow.Formal.electionT2EqInitial word, rfl⟩) := by
    funext word
    apply Subtype.ext
    exact (@data_electionT2EqInitial word).property
  cases fix_electionT2EqInitial
  have fix_electionT2EqSourceBlockReturnedOrbit : @data_electionT2EqSourceBlockReturnedOrbit = (fun (root : Nat×List Nat) (retained : List (Nat×List Nat)) => ⟨@ReducibleFlow.Formal.electionT2EqSourceBlockReturnedOrbit root retained, rfl⟩) := by
    funext root retained
    apply Subtype.ext
    exact (@data_electionT2EqSourceBlockReturnedOrbit root retained).property
  cases fix_electionT2EqSourceBlockReturnedOrbit
  have fix_sortedMassValues : @data_sortedMassValues = (fun (weights : List Nat) => ⟨@ReducibleFlow.Formal.sortedMassValues weights, rfl⟩) := by
    funext weights
    apply Subtype.ext
    exact (@data_sortedMassValues weights).property
  cases fix_sortedMassValues
  have fix_standaloneUnlabeledGamma : @data_standaloneUnlabeledGamma = (fun (period largest : Nat) (selected : List Nat) => ⟨@ReducibleFlow.Formal.standaloneUnlabeledGamma period largest selected, rfl⟩) := by
    funext period largest selected
    apply Subtype.ext
    exact (@data_standaloneUnlabeledGamma period largest selected).property
  cases fix_standaloneUnlabeledGamma
  have fix_cOrdinaryPrimitive : data_cOrdinaryPrimitive = ⟨@ReducibleFlow.Statement.cOrdinaryPrimitive, ReducibleFlow.Statement.ordinary_component_port_native⟩ := by
    apply Subtype.ext
    exact ReducibleFlow.Statement.ordinary_component_port_unique data_cOrdinaryPrimitive.val data_cOrdinaryPrimitive.property
  cases fix_cOrdinaryPrimitive
  have fix_distribution : @data_distribution = (fun (n j : Nat) => ⟨@ReducibleFlow.Statement.distribution n j, rfl⟩) := by
    funext n j
    apply Subtype.ext
    exact (@data_distribution n j).property
  cases fix_distribution
  have fix_electionStrong : @data_electionStrong = (fun (mode : ElectionMode) => ⟨@ReducibleFlow.Statement.electionStrong mode, rfl⟩) := by
    funext mode
    apply Subtype.ext
    exact (@data_electionStrong mode).property
  cases fix_electionStrong
  have fix_electionValidPrimitive : @data_electionValidPrimitive = (fun (mode : ElectionMode) (word : List Nat) => ⟨@ReducibleFlow.Statement.electionValidPrimitive mode word, rfl⟩) := by
    funext mode word
    apply Subtype.ext
    exact (@data_electionValidPrimitive mode word).property
  cases fix_electionValidPrimitive
  have fix_fixedRootFactor : @data_fixedRootFactor = (fun {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) (root : V) => ⟨@ReducibleFlow.Statement.fixedRootFactor V fieldInstance1 weight allowed root, rfl⟩) := by
    funext V fieldInstance1 weight allowed root
    apply Subtype.ext
    exact (@data_fixedRootFactor V fieldInstance1 weight allowed root).property
  cases fix_fixedRootFactor
  have fix_flatFanMass : @data_flatFanMass = (fun {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) (different : b≠a) (observe : V → Nat) => ⟨@ReducibleFlow.Statement.flatFanMass V fieldInstance1 capacity a b different observe, rfl⟩) := by
    funext V fieldInstance1 capacity a b different observe
    apply Subtype.ext
    exact (@data_flatFanMass V fieldInstance1 capacity a b different observe).property
  cases fix_flatFanMass
  have fix_gammaMinor : @data_gammaMinor = (fun {n : Nat} (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))) (row column : Fin n) => ⟨@ReducibleFlow.Statement.gammaMinor n nodes parents row column, rfl⟩) := by
    funext n nodes parents row column
    apply Subtype.ext
    exact (@data_gammaMinor n nodes parents row column).property
  cases fix_gammaMinor
  have fix_gammaPhysicalCensus : @data_gammaPhysicalCensus = (fun {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) => ⟨@ReducibleFlow.Statement.gammaPhysicalCensus V fieldInstance1 action gamma, rfl⟩) := by
    funext V fieldInstance1 action gamma
    apply Subtype.ext
    exact (@data_gammaPhysicalCensus V fieldInstance1 action gamma).property
  cases fix_gammaPhysicalCensus
  have fix_gammaPhysicalCycle : @data_gammaPhysicalCycle = (fun {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (base : V) (gamma : PermutationOrbit action → List Nat) => ⟨@ReducibleFlow.Statement.gammaPhysicalCycle V fieldInstance1 action base gamma, by
    classical
    unfold ReducibleFlow.Statement.gammaPhysicalCycle
    split_ifs <;> rfl⟩) := by
    funext V fieldInstance1 action base gamma
    apply Subtype.ext
    exact (@data_gammaPhysicalCycle V fieldInstance1 action base gamma).property.trans (show @ReducibleFlow.Statement.gammaPhysicalCycle V fieldInstance1 action base gamma = _ from by
        classical
        unfold ReducibleFlow.Statement.gammaPhysicalCycle
        split_ifs <;> rfl).symm
  cases fix_gammaPhysicalCycle
  have fix_gammaTreeWeight : @data_gammaTreeWeight = (fun {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (parent : V → V) => ⟨@ReducibleFlow.Statement.gammaTreeWeight V fieldInstance1 nodes root parent, rfl⟩) := by
    funext V fieldInstance1 nodes root parent
    apply Subtype.ext
    exact (@data_gammaTreeWeight V fieldInstance1 nodes root parent).property
  cases fix_gammaTreeWeight
  have fix_headerMass : @data_headerMass = (fun {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) => ⟨@ReducibleFlow.Statement.headerMass V fieldInstance1 capacity, rfl⟩) := by
    funext V fieldInstance1 capacity
    apply Subtype.ext
    exact (@data_headerMass V fieldInstance1 capacity).property
  cases fix_headerMass
  have fix_ordinaryKernel : @data_ordinaryKernel = (fun (n : Nat) => ⟨@ReducibleFlow.Statement.ordinaryKernel n, rfl⟩) := by
    funext n
    apply Subtype.ext
    exact (@data_ordinaryKernel n).property
  cases fix_ordinaryKernel
  have fix_partitionCapacity : @data_partitionCapacity = (fun {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (block : Quotient partition) => ⟨@ReducibleFlow.Statement.partitionCapacity V fieldInstance1 partition weight allowed block, rfl⟩) := by
    funext V fieldInstance1 partition weight allowed block
    apply Subtype.ext
    exact (@data_partitionCapacity V fieldInstance1 partition weight allowed block).property
  cases fix_partitionCapacity
  have fix_predecessorMass : @data_predecessorMass = (fun {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b p : V) => ⟨@ReducibleFlow.Statement.predecessorMass V fieldInstance1 capacity a b p, rfl⟩) := by
    funext V fieldInstance1 capacity a b p
    apply Subtype.ext
    exact (@data_predecessorMass V fieldInstance1 capacity a b p).property
  cases fix_predecessorMass
  rfl

theorem arithmetic_data_4_unique (candidate : PublicationArithmeticData4) :
    candidate = nativePublicationArithmeticData4 := by
  rcases candidate with ⟨previous, data_terminalMass, data_twoRootMass, data_unsignedBlock, data_compactMassRemainder, data_electionT2PhysicalChoiceReturnedKey, data_massCounterRows, data_bareEveryWordFraction, data_closedFanTotal, data_closedTwoHeaderMass, data_correctionKernel, data_fanBlockMass, data_gammaNumericCensus, data_gammaTreeSum, data_groupedHeaderMass, data_partitionFactor, data_protectedBlockFactor, data_retainedSubsetKernel, data_standaloneUnlabeledMsSub⟩
  cases arithmetic_data_3_unique previous
  have fix_terminalMass : @data_terminalMass = (fun {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) => ⟨@ReducibleFlow.Statement.terminalMass V fieldInstance1 capacity a b, rfl⟩) := by
    funext V fieldInstance1 capacity a b
    apply Subtype.ext
    exact (@data_terminalMass V fieldInstance1 capacity a b).property
  cases fix_terminalMass
  have fix_twoRootMass : @data_twoRootMass = (fun {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) => ⟨@ReducibleFlow.Statement.twoRootMass V fieldInstance1 capacity a b, rfl⟩) := by
    funext V fieldInstance1 capacity a b
    apply Subtype.ext
    exact (@data_twoRootMass V fieldInstance1 capacity a b).property
  cases fix_twoRootMass
  have fix_unsignedBlock : @data_unsignedBlock = (fun {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) => ⟨@ReducibleFlow.Statement.unsignedBlock V fieldInstance1 weight allowed, rfl⟩) := by
    funext V fieldInstance1 weight allowed
    apply Subtype.ext
    exact (@data_unsignedBlock V fieldInstance1 weight allowed).property
  cases fix_unsignedBlock
  have fix_compactMassRemainder : @data_compactMassRemainder = (fun (weights selected : List Nat) => ⟨@ReducibleFlow.Formal.compactMassRemainder weights selected, rfl⟩) := by
    funext weights selected
    apply Subtype.ext
    exact (@data_compactMassRemainder weights selected).property
  cases fix_compactMassRemainder
  have fix_electionT2PhysicalChoiceReturnedKey : @data_electionT2PhysicalChoiceReturnedKey = (fun {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) => ⟨@ReducibleFlow.Formal.electionT2PhysicalChoiceReturnedKey N vertices nodes data, rfl⟩) := by
    funext N vertices nodes data
    apply Subtype.ext
    exact (@data_electionT2PhysicalChoiceReturnedKey N vertices nodes data).property
  cases fix_electionT2PhysicalChoiceReturnedKey
  have fix_massCounterRows : @data_massCounterRows = (fun (weights : List Nat) => ⟨@ReducibleFlow.Formal.massCounterRows weights, rfl⟩) := by
    funext weights
    apply Subtype.ext
    exact (@data_massCounterRows weights).property
  cases fix_massCounterRows
  have fix_bareEveryWordFraction : data_bareEveryWordFraction = ⟨@ReducibleFlow.Statement.bareEveryWordFraction, ReducibleFlow.Statement.every_root_fraction_port_native⟩ := by
    apply Subtype.ext
    exact ReducibleFlow.Statement.every_root_fraction_port_unique data_bareEveryWordFraction.val data_bareEveryWordFraction.property
  cases fix_bareEveryWordFraction
  have fix_closedFanTotal : data_closedFanTotal = ⟨@ReducibleFlow.Statement.closedFanTotal, ReducibleFlow.Statement.fan_total_output_native⟩ := by
    apply Subtype.ext
    exact ReducibleFlow.Statement.fan_total_output_unique data_closedFanTotal.val data_closedFanTotal.property
  cases fix_closedFanTotal
  have fix_closedTwoHeaderMass : data_closedTwoHeaderMass = ⟨@ReducibleFlow.Statement.closedTwoHeaderMass, ReducibleFlow.Statement.two_root_mass_output_native⟩ := by
    apply Subtype.ext
    exact ReducibleFlow.Statement.two_root_mass_output_unique data_closedTwoHeaderMass.val data_closedTwoHeaderMass.property
  cases fix_closedTwoHeaderMass
  have fix_correctionKernel : @data_correctionKernel = (fun (mode : ElectionMode) (n : Nat) => ⟨@ReducibleFlow.Statement.correctionKernel mode n, rfl⟩) := by
    funext mode n
    apply Subtype.ext
    exact (@data_correctionKernel mode n).property
  cases fix_correctionKernel
  have fix_fanBlockMass : @data_fanBlockMass = (fun {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) {a b : V} (block : AnchoredBlock V a b) (observe : V → Nat) => ⟨@ReducibleFlow.Statement.fanBlockMass V fieldInstance1 capacity a b block observe, rfl⟩) := by
    funext V fieldInstance1 capacity a b block observe
    apply Subtype.ext
    exact (@data_fanBlockMass V fieldInstance1 capacity a b block observe).property
  cases fix_fanBlockMass
  have fix_gammaNumericCensus : @data_gammaNumericCensus = (fun (word : List GammaNode) => ⟨@ReducibleFlow.Statement.gammaNumericCensus word, rfl⟩) := by
    funext word
    apply Subtype.ext
    exact (@data_gammaNumericCensus word).property
  cases fix_gammaNumericCensus
  have fix_gammaTreeSum : @data_gammaTreeSum = (fun {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (allowed : V → Prop) => ⟨@ReducibleFlow.Statement.gammaTreeSum V fieldInstance1 nodes root allowed, rfl⟩) := by
    funext V fieldInstance1 nodes root allowed
    apply Subtype.ext
    exact (@data_gammaTreeSum V fieldInstance1 nodes root allowed).property
  cases fix_gammaTreeSum
  have fix_groupedHeaderMass : data_groupedHeaderMass = ⟨@ReducibleFlow.Statement.groupedHeaderMass, ReducibleFlow.Statement.header_mass_output_native⟩ := by
    apply Subtype.ext
    exact ReducibleFlow.Statement.header_mass_output_unique data_groupedHeaderMass.val data_groupedHeaderMass.property
  cases fix_groupedHeaderMass
  have fix_partitionFactor : @data_partitionFactor = (fun {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) => ⟨@ReducibleFlow.Statement.partitionFactor V fieldInstance1 partition weight allowed, rfl⟩) := by
    funext V fieldInstance1 partition weight allowed
    apply Subtype.ext
    exact (@data_partitionFactor V fieldInstance1 partition weight allowed).property
  cases fix_partitionFactor
  have fix_protectedBlockFactor : @data_protectedBlockFactor = (fun {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) (block : Quotient partition) => ⟨@ReducibleFlow.Statement.protectedBlockFactor V fieldInstance1 partition weight allowed a b block, rfl⟩) := by
    funext V fieldInstance1 partition weight allowed a b block
    apply Subtype.ext
    exact (@data_protectedBlockFactor V fieldInstance1 partition weight allowed a b block).property
  cases fix_protectedBlockFactor
  have fix_retainedSubsetKernel : @data_retainedSubsetKernel = (fun (weights : List Nat) (total : Nat) => ⟨@ReducibleFlow.Statement.retainedSubsetKernel weights total, rfl⟩) := by
    funext weights total
    apply Subtype.ext
    exact (@data_retainedSubsetKernel weights total).property
  cases fix_retainedSubsetKernel
  have fix_standaloneUnlabeledMsSub : @data_standaloneUnlabeledMsSub = (fun (word selected : List Nat) => ⟨@ReducibleFlow.Formal.standaloneUnlabeledMsSub word selected, rfl⟩) := by
    funext word selected
    apply Subtype.ext
    exact (@data_standaloneUnlabeledMsSub word selected).property
  cases fix_standaloneUnlabeledMsSub
  rfl

theorem arithmetic_data_5_unique (candidate : PublicationArithmeticData5) :
    candidate = nativePublicationArithmeticData5 := by
  rcases candidate with ⟨previous, data_standaloneUnlabeledMsSubs, data_bareEveryWordCount, data_closedCanonicalTwoHeaderMass, data_gammaBlockCoefficient, data_gammaPartitionWord, data_groupedMassKernel, data_protectedFactor, data_electionAssemblyStep, data_electionSourceStep, data_gammaPartitionCensus, data_gammaInverseSum, data_sccPrograms, data_electionFixedFunctional, data_gammaCompilerStep, data_gammaCompiler, data_compiledSomePrimitive, data_electionPrimitiveCompiler, data_electionModeFixed⟩
  cases arithmetic_data_4_unique previous
  have fix_standaloneUnlabeledMsSubs : @data_standaloneUnlabeledMsSubs = (fun (word : List Nat) => ⟨@ReducibleFlow.Formal.standaloneUnlabeledMsSubs word, rfl⟩) := by
    funext word
    apply Subtype.ext
    exact (@data_standaloneUnlabeledMsSubs word).property
  cases fix_standaloneUnlabeledMsSubs
  have fix_bareEveryWordCount : @data_bareEveryWordCount = (fun (word : List Nat) => ⟨@ReducibleFlow.Statement.bareEveryWordCount word, rfl⟩) := by
    funext word
    apply Subtype.ext
    exact (@data_bareEveryWordCount word).property
  cases fix_bareEveryWordCount
  have fix_closedCanonicalTwoHeaderMass : @data_closedCanonicalTwoHeaderMass = (fun (first second : Nat) (weights : List Nat) => ⟨@ReducibleFlow.Statement.closedCanonicalTwoHeaderMass first second weights, rfl⟩) := by
    funext first second weights
    apply Subtype.ext
    exact (@data_closedCanonicalTwoHeaderMass first second weights).property
  cases fix_closedCanonicalTwoHeaderMass
  have fix_gammaBlockCoefficient : @data_gammaBlockCoefficient = (fun {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (choice : GammaChoice V) => ⟨@ReducibleFlow.Statement.gammaBlockCoefficient V fieldInstance1 vertices nodes choice, rfl⟩) := by
    funext V fieldInstance1 vertices nodes choice
    apply Subtype.ext
    exact (@data_gammaBlockCoefficient V fieldInstance1 vertices nodes choice).property
  cases fix_gammaBlockCoefficient
  have fix_gammaPartitionWord : @data_gammaPartitionWord = (fun {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I) (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) => ⟨@ReducibleFlow.Statement.gammaPartitionWord I cycles nodes partition choices, rfl⟩) := by
    funext I cycles nodes partition choices
    apply Subtype.ext
    exact (@data_gammaPartitionWord I cycles nodes partition choices).property
  cases fix_gammaPartitionWord
  have fix_groupedMassKernel : data_groupedMassKernel = ⟨@ReducibleFlow.Statement.groupedMassKernel, ReducibleFlow.Statement.retained_kernel_output_native⟩ := by
    apply Subtype.ext
    exact ReducibleFlow.Statement.retained_kernel_output_unique data_groupedMassKernel.val data_groupedMassKernel.property
  cases fix_groupedMassKernel
  have fix_protectedFactor : @data_protectedFactor = (fun {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) => ⟨@ReducibleFlow.Statement.protectedFactor V fieldInstance1 partition weight allowed a b, rfl⟩) := by
    funext V fieldInstance1 partition weight allowed a b
    apply Subtype.ext
    exact (@data_protectedFactor V fieldInstance1 partition weight allowed a b).property
  cases fix_protectedFactor
  have fix_electionAssemblyStep : @data_electionAssemblyStep = (fun (blocks children : ElectionStock) (word : List Nat) (observe : KeyObservation) => ⟨@ReducibleFlow.Statement.electionAssemblyStep blocks children word observe, rfl⟩) := by
    funext blocks children word observe
    apply Subtype.ext
    exact (@data_electionAssemblyStep blocks children word observe).property
  cases fix_electionAssemblyStep
  have fix_electionSourceStep : @data_electionSourceStep = (fun (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (children : ElectionStock) (word : List Nat) (observe : KeyObservation) => ⟨@ReducibleFlow.Statement.electionSourceStep ordinary valid children word observe, rfl⟩) := by
    funext ordinary valid children word observe
    apply Subtype.ext
    exact (@data_electionSourceStep ordinary valid children word observe).property
  cases fix_electionSourceStep
  have fix_gammaPartitionCensus : @data_gammaPartitionCensus = (fun {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (partition : Setoid V) (observe : List GammaNode → Int) => ⟨@ReducibleFlow.Statement.gammaPartitionCensus V fieldInstance1 vertices nodes partition observe, rfl⟩) := by
    funext V fieldInstance1 vertices nodes partition observe
    apply Subtype.ext
    exact (@data_gammaPartitionCensus V fieldInstance1 vertices nodes partition observe).property
  cases fix_gammaPartitionCensus
  have fix_gammaInverseSum : @data_gammaInverseSum = (fun {I : Type} [fieldInstance1 : Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode) (lookup : List GammaNode → Int) => ⟨@ReducibleFlow.Statement.gammaInverseSum I fieldInstance1 cycles nodes lookup, rfl⟩) := by
    funext I fieldInstance1 cycles nodes lookup
    apply Subtype.ext
    exact (@data_gammaInverseSum I fieldInstance1 cycles nodes lookup).property
  cases fix_gammaInverseSum
  have fix_sccPrograms : data_sccPrograms = ⟨electionSCCPrograms, scc_program_equations_native⟩ := by
    apply Subtype.ext
    exact scc_program_equations_unique data_sccPrograms.val data_sccPrograms.property
  cases fix_sccPrograms
  have fix_electionFixedFunctional : @data_electionFixedFunctional = (fun (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (word : List Nat) => ⟨@ReducibleFlow.Statement.electionFixedFunctional ordinary valid word, rfl⟩) := by
    funext ordinary valid word
    apply Subtype.ext
    exact (@data_electionFixedFunctional ordinary valid word).property
  cases fix_electionFixedFunctional
  have fix_gammaCompilerStep : @data_gammaCompilerStep = (fun (word : List GammaNode) (previous : GammaEarlier word) => ⟨@ReducibleFlow.Statement.gammaCompilerStep word previous, rfl⟩) := by
    funext word previous
    apply Subtype.ext
    exact (@data_gammaCompilerStep word previous).property
  cases fix_gammaCompilerStep
  have fix_gammaCompiler : data_gammaCompiler = ⟨gammaCompiler, gamma_program_equation_native⟩ := by
    apply Subtype.ext
    exact gamma_program_equation_unique data_gammaCompiler.val data_gammaCompiler.property
  cases fix_gammaCompiler
  have fix_compiledSomePrimitive : @data_compiledSomePrimitive = (fun (word : List Nat) => ⟨@ReducibleFlow.Statement.compiledSomePrimitive word, rfl⟩) := by
    funext word
    apply Subtype.ext
    exact (@data_compiledSomePrimitive word).property
  cases fix_compiledSomePrimitive
  have fix_electionPrimitiveCompiler : @data_electionPrimitiveCompiler = ⟨@ReducibleFlow.Statement.electionPrimitiveCompiler, rfl⟩ := by
    apply Subtype.ext
    exact (@data_electionPrimitiveCompiler).property
  cases fix_electionPrimitiveCompiler
  have fix_electionModeFixed : @data_electionModeFixed = (fun (mode : ElectionMode) (word : List Nat) => ⟨@ReducibleFlow.Statement.electionModeFixed mode word, rfl⟩) := by
    funext mode word
    apply Subtype.ext
    exact (@data_electionModeFixed mode word).property
  cases fix_electionModeFixed
  rfl

theorem arithmetic_data_6_unique (candidate : PublicationArithmeticData6) :
    candidate = nativePublicationArithmeticData6 := by
  rcases candidate with ⟨previous, data_electionModeNumerator⟩
  cases arithmetic_data_5_unique previous
  have fix_electionModeNumerator : @data_electionModeNumerator = (fun (mode : ElectionMode) (loops : Bool) (n : Nat) => ⟨@ReducibleFlow.Statement.electionModeNumerator mode loops n, rfl⟩) := by
    funext mode loops n
    apply Subtype.ext
    exact (@data_electionModeNumerator mode loops n).property
  cases fix_electionModeNumerator
  rfl

theorem publication_arithmetic_unique (candidate : PublicationArithmetic) :
    candidate = publicationArithmetic := by
  rcases candidate with ⟨previous, proof_someComponents, proof_everyComponents, proof_moments_binomial, proof_moments_inversion, proof_moments_noSingleHeader, proof_moments_singletonClassEmpty, proof_moments_somewhereCount, proof_moments_oneRoot, proof_moments_allRoots, proof_moments_everywhereClass, proof_moments_total, proof_labeledElections, proof_massRecurrence_recurrence, proof_massRecurrence_decreases, proof_massRecurrence_singleton, proof_massRecurrence_unit, proof_gamma_recurrence, proof_gamma_decreases, proof_determinant, proof_producers_gamma, proof_producers_primitive, proof_producers_fixed, proof_producers_classes, proof_massKernel_above, proof_massKernel_singleton, proof_massUnit, proof_terminalStructure_structureTheorem, proof_terminalStructure_count, proof_terminalFans_recurrence, proof_terminalFans_decreases, proof_terminalFans_total, proof_twoAllLabels, proof_twoSecondMoment, proof_twoRootRecurrence_recurrence, proof_standard_gamma_block_determinant, proof_gamma_partition_word_length, proof_gamma_partition_word_strictly_shorter, proof_gamma_unit_census, proof_gamma_empty_census, proof_gamma_singleton_census⟩
  cases arithmetic_data_6_unique previous
  rfl

theorem publication_arithmetic_exists : Nonempty PublicationArithmetic :=
  ⟨publicationArithmetic⟩

#print axioms publication_arithmetic_unique
#print axioms publication_arithmetic_exists
end ReducibleFlow.Statement
