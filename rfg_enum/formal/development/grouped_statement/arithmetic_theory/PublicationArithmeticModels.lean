module
public import SelfcoreFamilyPackages
public import ElectionProgramPorts
public meta import Lean
import all Lean.Meta.Match.Match

@[expose] public section
noncomputable section
attribute [local instance 10] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
universe u v w z
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal Classical
open scoped BigOperators
attribute [local instance] cycle_partition_finite finiteTerminalGraphs
run_elab Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState env {}

theorem arithmetic_source_tuple_index_lt (root : Nat × List Nat)
    (retained excluded : List (Nat × List Nat)) (i : Fin (retained.length + excluded.length + 1)) :
    i.val < (root :: (retained ++ excluded)).length := by
  have bound := i.isLt
  simp only [List.length_cons, List.length_append]
  omega

theorem arithmetic_census_word_index_lt (word : List GammaNode) (i : Fin word.length) :
    i.val < word.length := i.isLt

theorem arithmetic_census_orbit_index_lt (word : List GammaNode)
    (positive : ∀ i : Fin word.length, 0 < (word[i.val]'(arithmetic_census_word_index_lt word i)).fst)
    (orbit : PermutationOrbit (cyclicAtlasPermutation
      (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive)) :
    ((cyclicAtlasOrbitIndexLabels
      (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive
      ).forward orbit).val < word.length :=
  ((cyclicAtlasOrbitIndexLabels
    (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive
    ).forward orbit).isLt

structure PublicationArithmeticData1 where
  ComponentEntryAt {V : Type} (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : {value : Prop //
    value = (∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val)}
  ExactlyOnePredecessor {V : Type} (E : V → V → Prop) (v : V) : {value : Prop //
    value = (∃ p, E p v ∧ ∀ q, E q v → q = p)}
  ExactlyTwoPredecessors {V : Type} (E : V → V → Prop) (v : V) : {value : Prop //
    value = (∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q)}
  electionAVBlockPhi (n : Nat) : {value : Nat //
    value = (((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum)}
  electionT2ActualExcludedWord {N : Type} (vertices : FiniteListing N) (excluded : N→ Prop) : {value : List N //
    value = (by
    classical
    exact vertices.elements.filter (fun v => decide (excluded v)))}
  electionT2ActualRetainedNonrootWord {N : Type} (vertices : FiniteListing N) (root : N) (excluded : N→ Prop) : {value : List N //
    value = (by
    classical
    exact vertices.elements.filter (fun v => decide (v≠root ∧ ¬excluded v)))}
  electionT2EqSourceTreeTupleNodes (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) : {value : Fin (retained.length+excluded.length+1)→ Nat×List Nat //
    value = (fun i => (root::(retained++excluded))[i.val]'(arithmetic_source_tuple_index_lt root retained excluded i))}
  electionT2PhysicalChoiceRetainedWord {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : {value : List (Nat×List Nat) //
    value = (((subtypeListing (remainingCycleListing vertices data.fst) data.snd).elements.map (fun v => nodes v.val.val)))}
  expandMassHistogram {C : Type} (labels : List C) (mass : C → Nat) (counts : C → Nat) : {value : List Nat //
    value = (labels.flatMap (fun c => List.replicate (counts c) (mass c)))}
  numericCycleCentralizerFactor (profile : NumericCycleProfile) : {value : Nat //
    value = (((List.finRange (profile.bound + 1)).map
      (fun length => Factorial (profile.multiplicity length.val))).prod *
    ((List.finRange (profile.bound + 1)).map
      (fun length => length.val ^ profile.multiplicity length.val)).prod)}
  numericCycleProfileWeight (profile : NumericCycleProfile) : {value : Nat //
    value = (((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum)}
  sortedMassList (weights : List Nat) : {value : List Nat //
    value = (weights.mergeSort (fun a b => decide (a ≤ b)))}
  standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) : {value : List Nat //
    value = (word.filter (fun length => decide (length % period = 0)))}
  standaloneUnlabeledMsChoice (word selected : List Nat) : {value : Nat //
    value = (((uniqueTermKeys selected).map (fun length =>
      Binomial (word.count length) (selected.count length))).prod)}
  unrestrictedCycleCross (left right : List Nat) : {value : Nat //
    value = ((left.map (fun a => (right.map (fun b => Nat.gcd a b)).sum)).sum)}
  unrestrictedCycleProfileWord (profile : NumericCycleProfile) : {value : List Nat //
    value = (((sigmaListing (finListing (profile.bound + 1))
      (fun length => finListing (profile.multiplicity length.val))).elements.map
        (numericCycleProfileIndexLength profile)))}
  GammaWordValid (word : List GammaNode) : {value : Prop //
    value = (∀ node ∈ word, 0 < node.fst ∧ node.snd ≠ [] ∧ ∀ d ∈ node.snd, 0 < d)}
  electionOrdinaryPrimitive (period : Nat) (word : List Nat) : {value : Int //
    value = (if positive : ∀ d ∈ word, 0 < d then
      ((period^(word.length-1) * Nat.card (PointedEquivariantRegion
        (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)))) : Nat)
    else 0)}

structure PublicationArithmeticData2 where
  arithmeticPrefix : PublicationArithmeticData1
  electionPhysicalOrbitNumber (mode : ElectionMode) (loops : Bool) (n : Nat) : {value : Nat //
    value = (if loops then Nat.card (ElectionModeOriginalUnlabeledLoopedGraphs mode (Fin n))
    else Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n)))}
  electionStrongPhysical {V : Type} (mode : ElectionMode) (action : LabelIso V V) : {value : Nat //
    value = (ElectionMode.casesOn (motive := fun _ => Nat) mode
      (Nat.card (GammaFixedGraph action))
      (Nat.card {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant action graph.val}))}
  everywhere (n : Nat) : {value : Nat //
    value = (Nat.card (RootSubsetGraph (Fin n) (fun _ => True)))}
  fanEndpoint {V : Type} [fieldInstance1 : Finite V] (root : V) (fallback : Nat) (observe : V → Nat) : {value : Nat //
    value = (if Nat.card {v : V // v≠root}=0 then fallback else
      (Nat.card {v : V // v≠root}-1).factorial *
        populationSum (fun v : {v : V // v≠root} => observe v.val))}
  gammaCrossingFactor {V : Type} (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) (graph : GammaFixedGraph action) (orbit : PermutationOrbit (action.product action)) : {value : Nat //
    value = (let pair := permutationOrbitRepresentative (action.product action) orbit
    let first := permutationOrbitOf action pair.fst
    if pair.fst = pair.snd then 1 else if graph.val.val.val pair.fst pair.snd then
      2 ^ ((gamma first).map (fun d => Nat.gcd d
        (gammaPeriod (action.product action) orbit / gammaPeriod action first))).sum - 1
    else 1)}
  gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) : {value : Prop //
    value = (∃ w : {v : V // v ≠ choice.fst}, w.val = v ∧ ¬ choice.snd w)}
  gammaParentWeight (parent : GammaNode) (childPeriod : Nat) : {value : Nat //
    value = (if childPeriod % parent.fst = 0 then
      parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
    else 0)}
  headers {n : Nat} (E : Fin n → Fin n → Prop) : {value : Nat //
    value = (Nat.card {h : Fin n // T1T2Collapse E h})}
  massWeight {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (E : V → V → Prop) : {value : Nat //
    value = (populationProduct (fun v => capacity v ^ Nat.card {w : V // E v w}))}
  moment (n s : Nat) : {value : Nat //
    value = (Nat.card (RootSubsetGraph (Fin n) (fun h => h.val < s)))}
  partitionSign {V : Type} (partition : Setoid V) : {value : Int //
    value = (if Nat.card (Quotient partition)=Nat.card V then 0 else
      (-1 : Int)^(Nat.card V-Nat.card (Quotient partition)+1))}
  retainedMass {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) : {value : Nat //
    value = (populationSum (fun v : {v : V // allowed v} => weight v.val))}
  somewhere (n : Nat) : {value : Nat //
    value = (Nat.card (SomewhereStrongGraph (Fin n)))}
  standardGammaDeterminant {V : Type} [fieldInstance1 : Finite V] (matrix : V → V → Int) : {value : Int //
    value = (by
    letI := Fintype.ofFinite V
    exact Matrix.det matrix)}
  strongRoot : {value : Nat → Nat //
    value = (fun
  | 0 => 0
    | n+1 => Nat.card (StrongRootedGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩))}
  twoHeaderMassCoordinates (first second : Nat) (weights : List Nat) : {value : Option (Option (Fin weights.length)) → Nat //
    value = (Option.rec first (fun rest => Option.rec second (fun i => weights[i.val]'i.isLt) rest))}
  NonSourceElectionRegions {V : Type} (E : V → V → Prop) : {value : Prop //
    value = (∀ C : Component E, ¬ Source (Condensation E) C →
      ∃ h : {v : V // componentOf E v = C}, (fun {V} E C h => (@arithmeticPrefix.ComponentEntryAt V E C h).val) E C h ∧ T1T2Collapse (componentRelation E C) h)}
  arithmeticCycleClassWeight (profile : NumericCycleProfile) : {value : Nat //
    value = (Factorial ((fun profile => (@arithmeticPrefix.numericCycleProfileWeight profile).val) profile) / (fun profile => (@arithmeticPrefix.numericCycleCentralizerFactor profile).val) profile)}

structure PublicationArithmeticData3 where
  arithmeticPrefix : PublicationArithmeticData2
  electionT2EqInitial (word : List Nat) : {value : ElectionT2EqOrbitWord //
    value = (((fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) word).map (fun length => (length,[1])))}
  electionT2EqSourceBlockReturnedOrbit (root : Nat×List Nat) (retained : List (Nat×List Nat)) : {value : Nat×List Nat //
    value = ((root.fst,(fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (electionT2EqSourceBlockPayloadLoop root.fst retained root.snd)))}
  sortedMassValues (weights : List Nat) : {value : List Nat //
    value = ((fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (uniqueMassValues weights))}
  standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) : {value : List Nat //
    value = ((fun weights => (@arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (largest / period :: selected.map (fun length => length / period)))}
  cOrdinaryPrimitive : {program : ∀ (period : Nat) (word : List Nat), Int //
    ∀ period word, program period word = (fun period word => (@arithmeticPrefix.arithmeticPrefix.electionOrdinaryPrimitive period word).val) period word}
  distribution (n j : Nat) : {value : Nat //
    value = (Nat.card {E : Fin n → Fin n → Prop // Strong E ∧ Loopless E ∧ (fun {n} E => (@arithmeticPrefix.headers n E).val) E = j})}
  electionStrong (mode : ElectionMode) : {value : Nat → Nat //
    value = (ElectionMode.casesOn (motive := fun _ => Nat → Nat) mode (fun n => (@arithmeticPrefix.somewhere n).val) (fun n => (@arithmeticPrefix.everywhere n).val))}
  electionValidPrimitive (mode : ElectionMode) (word : List Nat) : {value : Int //
    value = (if positive : ∀ d ∈ word, 0 < d then
      ((fun {V} mode action => (@arithmeticPrefix.electionStrongPhysical V mode action).val) mode
        (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)) : Int)
    else 0)}
  fixedRootFactor {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) (root : V) : {value : Nat //
    value = (if Nat.card V=1 then 1 else (2^weight root-1) *
      populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
        2^((fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) weight allowed-weight root))}
  flatFanMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) (different : b≠a) (observe : V → Nat) : {value : Nat //
    value = (capacity a^(Nat.card V-1) *
      populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
      (fun {V} [fieldInstance1 : Finite V] root fallback observe => (@arithmeticPrefix.fanEndpoint V fieldInstance1 root fallback observe).val) (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val))}
  gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))) (row column : Fin n) : {value : Int //
    value = ((parents.map (fun parent =>
      if parent.val = row.val+1 then 0 else
        (if column = row then ((fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes parent) (nodes row.succ).fst : Int) else 0) -
        (if column.val+1 = parent.val then ((fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes parent) (nodes row.succ).fst : Int) else 0))).sum)}
  gammaPhysicalCensus {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) : {value : Int //
    value = (populationSum (fun graph : GammaFixedGraph action =>
      ((populationProduct (fun orbit : PermutationOrbit (action.product action) =>
        (fun {V} action gamma graph orbit => (@arithmeticPrefix.gammaCrossingFactor V action gamma graph orbit).val) action gamma graph orbit) : Nat) : Int)))}
  gammaPhysicalCycle {V : Type} [fieldInstance1 : Finite V] (action : LabelIso V V) (base : V) (gamma : PermutationOrbit action → List Nat) : {value : Int //
    value = (if 2 ≤ Nat.card V ∧ (∀ orbit, gammaPeriod action orbit =
        gammaPeriod action (permutationOrbitOf action base)) then
      ((fun n => (@arithmeticPrefix.arithmeticPrefix.electionAVBlockPhi n).val) (gammaPeriod action (permutationOrbitOf action base)) *
        (Nat.card (PermutationOrbit action) - 1).factorial *
        (gammaPeriod action (permutationOrbitOf action base)) ^
          (Nat.card (PermutationOrbit action) - 1) *
        populationProduct (fun orbit : PermutationOrbit action => 2 ^ (gamma orbit).length - 1) : Nat)
    else 0)}
  gammaTreeWeight {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (parent : V → V) : {value : Nat //
    value = (populationProduct (fun child : {v : V // v ≠ root} =>
      (fun parent childPeriod => (@arithmeticPrefix.gammaParentWeight parent childPeriod).val) (nodes (parent child.val)) (nodes child.val).fst))}
  headerMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) : {value : Nat //
    value = (populationSum (fun graph : SomewhereStrongGraph V => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val.val))}
  ordinaryKernel (n : Nat) : {value : Int //
    value = (n * (arithmeticPrefix.strongRoot.val) n)}
  partitionCapacity {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (block : Quotient partition) : {value : Nat //
    value = (2^(fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)-1)}
  predecessorMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b p : V) : {value : Nat //
    value = (populationSum (fun graph : TwoRootTerminalGraph V a b =>
      if graph.val p a then (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val else 0))}

structure PublicationArithmeticData4 where
  arithmeticPrefix : PublicationArithmeticData3
  terminalMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) : {value : Nat //
    value = (populationSum (fun graph : {E : V → V → Prop // TwoRootTerminal E a b} => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val))}
  twoRootMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) (a b : V) : {value : Nat //
    value = (populationSum (fun graph : TwoHeaderStrongGraph V a b => (fun {V} [fieldInstance1 : Finite V] capacity E => (@arithmeticPrefix.arithmeticPrefix.massWeight V fieldInstance1 capacity E).val) capacity graph.val))}
  unsignedBlock {V : Type} [fieldInstance1 : Finite V] (weight : V → Nat) (allowed : V → Prop) : {value : Nat //
    value = (if Nat.card V=1 then Nat.card {v : V // allowed v} else
      populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
        populationSum (fun v : {v : V // allowed v} =>
          (2^weight v.val-1)*2^((fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) weight allowed-weight v.val)))}
  compactMassRemainder (weights selected : List Nat) : {value : List Nat //
    value = ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) ((fun {C} labels mass counts => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.expandMassHistogram C labels mass counts).val) ((fun weights => (@arithmeticPrefix.sortedMassValues weights).val) weights) id
      (fun w => weights.count w - selected.count w)))}
  electionT2PhysicalChoiceReturnedKey {N : Type} (vertices : FiniteListing N) (nodes : N→ Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : {value : Nat×List Nat //
    value = ((fun root retained => (@arithmeticPrefix.electionT2EqSourceBlockReturnedOrbit root retained).val) (nodes data.fst) ((fun {N} vertices nodes data => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2PhysicalChoiceRetainedWord N vertices nodes data).val) vertices nodes data))}
  massCounterRows (weights : List Nat) : {value : List (Nat × Nat) //
    value = (((fun weights => (@arithmeticPrefix.sortedMassValues weights).val) weights).map (fun w => (w, weights.count w)))}
  bareEveryWordFraction : {program : ∀ (word : List Nat), Rat //
    ∀ word, (program word).num = (fun mode word => (@arithmeticPrefix.electionValidPrimitive mode word).val) .every word ∧
        (program word).den = 1}
  closedFanTotal : {program : ∀ {V : Type} [Finite V] (capacity : V → Nat) (a b : V), Nat //
    ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
        program capacity a b = (fun {V} [fieldInstance1 : Finite V] capacity a b => (@terminalMass V fieldInstance1 capacity a b).val) capacity a b}
  closedTwoHeaderMass : {program : ∀ (first second : Nat) (weights : List Nat), Nat //
    ∀ first second weights, program first second weights =
        (fun {V} [fieldInstance1 : Finite V] capacity a b => (@twoRootMass V fieldInstance1 capacity a b).val) (fun v => 2^((fun first second weights => (@arithmeticPrefix.arithmeticPrefix.twoHeaderMassCoordinates first second weights).val) first second weights v)-1) none (some none)}
  correctionKernel (mode : ElectionMode) (n : Nat) : {value : Int //
    value = (((fun mode => (@arithmeticPrefix.electionStrong mode).val) mode n : Int) - (fun n => (@arithmeticPrefix.ordinaryKernel n).val) n)}
  fanBlockMass {V : Type} [fieldInstance1 : Finite V] (capacity : V → Nat) {a b : V} (block : AnchoredBlock V a b) (observe : V → Nat) : {value : Nat //
    value = (let outside := {v : V // ¬block.val v}
    let first : outside := ⟨a,block.property.1⟩
    capacity a^Nat.card outside *
      populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
      populationSum (fun entry : {v : V // block.val v} =>
        populationSum (fun p : {v : V // block.val v} =>
          (fun {V} [fieldInstance1 : Finite V] capacity a b p => (@arithmeticPrefix.predecessorMass V fieldInstance1 capacity a b p).val) (fun v : {v : V // block.val v} => capacity v.val)
            entry ⟨b,block.property.2⟩ p *
          (fun {V} [fieldInstance1 : Finite V] root fallback observe => (@arithmeticPrefix.arithmeticPrefix.fanEndpoint V fieldInstance1 root fallback observe).val) first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
            (fun v => (capacity entry.val+capacity p.val)*observe v.val))))}
  gammaNumericCensus (word : List GammaNode) : {value : Int //
    value = (if positive : ∀ i : Fin word.length, 0 < (word[i.val]'(arithmetic_census_word_index_lt word i)).fst then
      (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val)
        (cyclicAtlasPermutation (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive)
        (fun orbit => (word[((cyclicAtlasOrbitIndexLabels
          (fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst) positive).forward orbit).val]'(arithmetic_census_orbit_index_lt word positive orbit)).snd)
    else 0)}
  gammaTreeSum {V : Type} [fieldInstance1 : Finite V] (nodes : V → GammaNode) (root : V) (allowed : V → Prop) : {value : Nat //
    value = (populationSum (fun tree : GammaTree V root allowed => (fun {V} [fieldInstance1 : Finite V] nodes root parent => (@arithmeticPrefix.gammaTreeWeight V fieldInstance1 nodes root parent).val) nodes root tree.val))}
  groupedHeaderMass : {program : ∀ (weights : List Nat), Nat //
    ∀ weights, program weights =
        (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.headerMass V fieldInstance1 capacity).val) (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1)}
  partitionFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) : {value : Nat //
    value = (populationProduct (fun block : Quotient partition =>
      (fun {V} [fieldInstance1 : Finite V] weight allowed => (@unsignedBlock V fieldInstance1 weight allowed).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)) *
        (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.headerMass V fieldInstance1 capacity).val) ((fun {V} [fieldInstance1 : Finite V] partition weight allowed block => (@arithmeticPrefix.partitionCapacity V fieldInstance1 partition weight allowed block).val) partition weight allowed))}
  protectedBlockFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) (block : Quotient partition) : {value : Nat //
    value = (populationSum (fun root : ProtectedLocalRoot partition a b block (fun v => allowed v.val) =>
      (fun {V} [fieldInstance1 : Finite V] weight allowed root => (@arithmeticPrefix.fixedRootFactor V fieldInstance1 weight allowed root).val) (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val) root.val))}
  retainedSubsetKernel (weights : List Nat) (total : Nat) : {value : Int //
    value = (let mass := fun i : Fin weights.length => weights[i.val]'i.isLt
    populationSum (fun allowed : Fin weights.length → Prop =>
      if (fun {V} [fieldInstance1 : Finite V] weight allowed => (@arithmeticPrefix.arithmeticPrefix.retainedMass V fieldInstance1 weight allowed).val) mass allowed=total then
        (-1 : Int)^(weights.length-Nat.card {i : Fin weights.length // allowed i}) *
          ((fun {V} [fieldInstance1 : Finite V] weight allowed => (@unsignedBlock V fieldInstance1 weight allowed).val) mass allowed : Int) else 0))}
  standaloneUnlabeledMsSub (word selected : List Nat) : {value : List Nat //
    value = ((fun weights selected => (@compactMassRemainder weights selected).val) word selected)}

structure PublicationArithmeticData5 where
  arithmeticPrefix : PublicationArithmeticData4
  standaloneUnlabeledMsSubs (word : List Nat) : {value : List (List Nat) //
    value = ((standaloneUnlabeledCounterSubsets ((fun weights => (@arithmeticPrefix.massCounterRows weights).val) word)).map (fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val))}
  bareEveryWordCount (word : List Nat) : {value : Int //
    value = (((arithmeticPrefix.bareEveryWordFraction.val) word).num)}
  closedCanonicalTwoHeaderMass (first second : Nat) (weights : List Nat) : {value : Nat //
    value = (if first≤second then (arithmeticPrefix.closedTwoHeaderMass.val) first second ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) weights)
    else (arithmeticPrefix.closedTwoHeaderMass.val) second first ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) weights))}
  gammaBlockCoefficient {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (choice : GammaChoice V) : {value : Int //
    value = ((-1 : Int) ^ Nat.card {v : {v : V // v ≠ choice.fst} // ¬ choice.snd v} *
      ((fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@arithmeticPrefix.gammaTreeSum V fieldInstance1 nodes root allowed).val) nodes choice.fst (fun v => ¬ (fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice v) : Int) *
        (2 ^ (((fun {N} vertices nodes data => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2PhysicalChoiceRetainedWord N vertices nodes data).val) vertices nodes choice).map
          (fun node => node.snd.length)).sum : Nat))}
  gammaPartitionWord {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I) (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) : {value : List GammaNode //
    value = ((quotientListing cycles partition).elements.map (fun block =>
      (fun {N} vertices nodes data => (@arithmeticPrefix.electionT2PhysicalChoiceReturnedKey N vertices nodes data).val) (partitionBlockListing cycles partition block)
        (fun v => nodes v.val) (choices block)))}
  groupedMassKernel : {program : ∀ (weights : List Nat) (total : Nat), Int //
    ∀ weights total, program weights total = (fun weights total => (@arithmeticPrefix.retainedSubsetKernel weights total).val) weights total}
  protectedFactor {V : Type} [fieldInstance1 : Finite V] (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) : {value : Nat //
    value = (populationProduct ((fun {V} [fieldInstance1 : Finite V] partition weight allowed a b block => (@arithmeticPrefix.protectedBlockFactor V fieldInstance1 partition weight allowed a b block).val) partition weight allowed a b) *
      (fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.twoRootMass V fieldInstance1 capacity a b).val) ((fun {V} [fieldInstance1 : Finite V] partition weight allowed block => (@arithmeticPrefix.arithmeticPrefix.partitionCapacity V fieldInstance1 partition weight allowed block).val) partition weight allowed) (Quotient.mk partition a) (Quotient.mk partition b))}
  electionAssemblyStep (blocks children : ElectionStock) (word : List Nat) (observe : KeyObservation) : {value : Int //
    value = (if word = [] then observe [] else
      (((fun word => (@standaloneUnlabeledMsSubs word).val) word).map (fun selected => if selected = [] then 0 else
        ((fun word selected => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledMsChoice word selected).val) word selected : Int) *
          blocks selected (fun left => children ((fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) word selected) (fun right =>
            (2^(fun left right => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleCross left right).val) selected right : Nat) * observe ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (left++right)))))).sum)}
  electionSourceStep (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (children : ElectionStock) (word : List Nat) (observe : KeyObservation) : {value : Int //
    value = (if word = [] then -observe [] else
      let largest := word.getLast?.getD 0
      let previous := (fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) word [largest];
      -((List.range' 1 largest).map (fun period => if largest % period = 0 then
        (((fun word => (@standaloneUnlabeledMsSubs word).val) ((fun period word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledDivisibleWord period word).val) period previous)).map (fun selected =>
          let gamma := (fun period largest selected => (@arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledGamma period largest selected).val) period largest selected
          let unmarked := ordinary period gamma
          let marked := (period^(gamma.length-1) : Nat)*valid gamma-unmarked
          ((fun word selected => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standaloneUnlabeledMsChoice word selected).val) previous selected : Int) *
            (unmarked * children ((fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) previous selected)
              (fun child => observe ((fun weights => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.sortedMassList weights).val) (child++[period]))) +
            marked * children ((fun word selected => (@arithmeticPrefix.standaloneUnlabeledMsSub word selected).val) previous selected) observe))).sum else 0)).sum)}
  gammaPartitionCensus {V : Type} [fieldInstance1 : Finite V] (vertices : FiniteListing V) (nodes : V → GammaNode) (partition : Setoid V) (observe : List GammaNode → Int) : {value : Int //
    value = (populationSum (fun choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block) =>
      populationProduct (fun block : Quotient partition =>
        (fun {V} [fieldInstance1 : Finite V] vertices nodes choice => (@gammaBlockCoefficient V fieldInstance1 vertices nodes choice).val) (partitionBlockListing vertices partition block)
          (fun v => nodes v.val) (choices block)) *
        observe ((quotientListing vertices partition).elements.map (fun block =>
          (fun {N} vertices nodes data => (@arithmeticPrefix.electionT2PhysicalChoiceReturnedKey N vertices nodes data).val) (partitionBlockListing vertices partition block)
            (fun v => nodes v.val) (choices block)))))}
  gammaInverseSum {I : Type} [fieldInstance1 : Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode) (lookup : List GammaNode → Int) : {value : Int //
    value = (populationSum (fun partition : {P : Setoid I // P ≠ discretePartition I} =>
      (-1 : Int) ^ (Nat.card I - Nat.card (Quotient partition.val) + 1) *
        (fun {V} [fieldInstance1 : Finite V] vertices nodes partition observe => (@gammaPartitionCensus V fieldInstance1 vertices nodes partition observe).val) cycles nodes partition.val lookup))}
  sccPrograms : {program : ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) ×
    ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) //
    (∀ ordinary valid word observe, program.1 ordinary valid word observe =
      (fun ordinary valid children word observe => (@electionSourceStep ordinary valid children word observe).val) ordinary valid (fun child observation =>
        if child.sum < word.sum then program.1 ordinary valid child observation else 0) word observe) ∧
    (∀ ordinary valid word observe, program.2 ordinary valid word observe =
      (fun blocks children word observe => (@electionAssemblyStep blocks children word observe).val) (program.1 ordinary valid) (fun child observation =>
        if child.sum < word.sum then program.2 ordinary valid child observation else 0) word observe)}
  electionFixedFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int) (word : List Nat) : {value : Int //
    value = ((sccPrograms.val.2) ordinary valid word (fun _ => 1))}
  gammaCompilerStep (word : List GammaNode) (previous : GammaEarlier word) : {value : Int //
    value = (if positive : ∀ i : Fin word.length, 0 < (word[i.val]'(arithmetic_census_word_index_lt word i)).fst then
      let sizes := fun i : Fin word.length => (word[i.val]'(arithmetic_census_word_index_lt word i)).fst
      let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
      let action := cyclicAtlasPermutation sizes positive
      let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]'(arithmetic_census_orbit_index_lt word positive orbit)).snd
      match vertices.elements with
      | [] => 0
      | base :: rest => if rest = [] then 1 else
        (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * (fun {V} [fieldInstance1 : Finite V] action base gamma => (@arithmeticPrefix.arithmeticPrefix.gammaPhysicalCycle V fieldInstance1 action base gamma).val) action base payload +
          (fun {I} [fieldInstance1 : Finite I] cycles nodes lookup => (@gammaInverseSum I fieldInstance1 cycles nodes lookup).val) (permutationOrbitListing vertices action)
            (fun orbit => (gammaPeriod action orbit, payload orbit))
            (fun next => if smaller : next.length < word.length then previous next smaller else 0)
    else 0)}
  gammaCompiler : {program : List GammaNode → Int //
    ∀ word, program word = (fun word previous => (@gammaCompilerStep word previous).val) word (fun next smaller => program next)}
  compiledSomePrimitive (word : List Nat) : {value : Int //
    value = (if ∀ d ∈ word, 0 < d then (gammaCompiler.val) ((fun word => (@arithmeticPrefix.arithmeticPrefix.electionT2EqInitial word).val) word) else 0)}
  electionPrimitiveCompiler : {value : ElectionMode → List Nat → Int //
    value = (fun
  | .some => (fun word => (@compiledSomePrimitive word).val)
    | .every => (fun word => (@bareEveryWordCount word).val))}
  electionModeFixed (mode : ElectionMode) (word : List Nat) : {value : Int //
    value = ((fun ordinary valid word => (@electionFixedFunctional ordinary valid word).val) (arithmeticPrefix.arithmeticPrefix.cOrdinaryPrimitive.val) ((electionPrimitiveCompiler.val) mode) word)}

structure PublicationArithmeticData6 where
  arithmeticPrefix : PublicationArithmeticData5
  electionModeNumerator (mode : ElectionMode) (loops : Bool) (n : Nat) : {value : Int //
    value = (populationSum (fun parts : CyclePartition n =>
      let profile := cyclePartitionNumericProfile n parts
      (((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticCycleClassWeight profile).val) profile *
        2^(if loops then ((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleProfileWord profile).val) profile).length else 0) : Nat) : Int) *
        (fun mode word => (@arithmeticPrefix.electionModeFixed mode word).val) mode ((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleProfileWord profile).val) profile)))}

structure PublicationArithmetic where
  arithmeticPrefix : PublicationArithmeticData6
  claim_someComponents : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    (fun {V} E => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.NonSourceElectionRegions V E).val) E ∧
      ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h
  claim_everyComponents : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    (fun {V} E => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.NonSourceElectionRegions V E).val) E ∧
      ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h
  claim_moments_binomial : ∀ n s, s ≤ n → n.choose s * (fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n s =
    ∑ j ∈ Finset.range (n+1), j.choose s * (fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n j
  claim_moments_inversion : ∀ n j, j ≤ n → ((fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n j : Int) =
    ∑ t ∈ Finset.range (n-j+1), (-1 : Int)^t * ((j+t).choose j : Int) *
      (n.choose (j+t) : Int) * ((fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n (j+t) : Int)
  claim_moments_noSingleHeader : ∀ n, 2 ≤ n → ∀ E : Fin n → Fin n → Prop, Strong E → (fun {n} E => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.headers n E).val) E ≠ 1
  claim_moments_singletonClassEmpty : ∀ n, 2 ≤ n → (fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n 1 = 0
  claim_moments_somewhereCount : ∀ n, ((fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.somewhere n).val) n : Int) = ∑ t ∈ Finset.range n,
    (-1 : Int)^(t+2) * (n.choose (t+1) : Int) * ((fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n (t+1) : Int)
  claim_moments_oneRoot : ∀ n, 1 ≤ n → (fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n 1 = (arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.strongRoot.val) n
  claim_moments_allRoots : ∀ n, (fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n n = (fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.everywhere n).val) n
  claim_moments_everywhereClass : ∀ n, (fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.everywhere n).val) n = (fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n n
  claim_moments_total : ∀ n, (∑ j ∈ Finset.range (n+1), (fun n j => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.distribution n j).val) n j) = strong n
  claim_labeledElections : ∀ mode, ∃ B D : Nat → Nat → Nat → Int, (∀ ku km, B 0 ku km = if ku=0 ∧ km=0 then 1 else 0) ∧
(∀ n ku km, n < ku+km → B n ku km = 0) ∧
(∀ n, B (n+1) 0 0 = 0) ∧
(∀ n ku km, B (n+1) ku km = ∑ i ∈ Finset.range (n+1), (n.choose i : Int) *
    ((if 0 < ku then (fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.ordinaryKernel n).val) (i+1) * B (n-i) (ku-1) km else 0) +
     (if 0 < km then (fun mode n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.correctionKernel mode n).val) mode (i+1) * B (n-i) ku (km-1) else 0))) ∧
(∀ ku km, D 0 ku km = if ku=0 ∧ km=0 then 1 else 0) ∧
(∀ n ku km, n < ku+km → D n ku km = 0) ∧
(∀ n, D (n+1) 0 0 = 0) ∧
(∀ n ku km, ku ≤ n+1 → km ≤ n+1 → D (n+1) ku km =
    ∑ a ∈ Finset.range (ku+1), ∑ b ∈ Finset.range (km+1), ∑ i ∈ Finset.range (n+1),
      (if a+b=0 then 0 else (-1 : Int)^(a+b+1)) * ((n+1).choose (i+1) : Int) *
      B (i+1) a b * (2^((i+1)*(ku-a)) : Nat) * D (n-i) (ku-a) (km-b)) ∧
(∀ n, (election mode n : Int) =
    ∑ ku ∈ Finset.range (n+1), ∑ km ∈ Finset.range (n+1), D n ku km)
  claim_massRecurrence_recurrence : ∀ (V : Type) [Finite V] (_base : V) (weight : V → Nat), 2 ≤ Nat.card V →
    ((fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.headerMass V fieldInstance1 capacity).val) (fun v => 2^weight v-1) : Int) =
      (-1 : Int)^(Nat.card V+1) *
        ((Nat.card V-1).factorial * populationProduct (fun v => 2^weight v-1) : Nat) +
      populationSum (fun partition : Setoid V => (fun {V} partition => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.partitionSign V partition).val) partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          ((fun {V} [fieldInstance1 : Finite V] partition weight allowed => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.partitionFactor V fieldInstance1 partition weight allowed).val) partition weight allowed : Int)))
  claim_massRecurrence_decreases : ∀ (V : Type) [Finite V] (partition : Setoid V), (fun {V} partition => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.partitionSign V partition).val) partition≠0 →
    Nat.card (Quotient partition)<Nat.card V
  claim_massRecurrence_singleton : ∀ (V : Type) [Finite V], Nat.card V=1 → ∀ capacity : V → Nat, (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.headerMass V fieldInstance1 capacity).val) capacity=1
  claim_massRecurrence_unit : ∀ n, (fun {V} [fieldInstance1 : Finite V] capacity => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.headerMass V fieldInstance1 capacity).val) (fun _ : Fin n => 1)=(fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.somewhere n).val) n
  claim_gamma_recurrence : ∀ (V : Type) [Finite V] (vertices : FiniteListing V) (base : V)
    (action : LabelIso V V), 2 ≤ Nat.card V → ∀ gamma : PermutationOrbit action → List Nat,
    (∀ orbit d, d ∈ gamma orbit → 0 < d) →
    (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val) action gamma =
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * (fun {V} [fieldInstance1 : Finite V] action base gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCycle V fieldInstance1 action base gamma).val) action base gamma +
      (fun {I} [fieldInstance1 : Finite I] cycles nodes lookup => (@arithmeticPrefix.arithmeticPrefix.gammaInverseSum I fieldInstance1 cycles nodes lookup).val) (permutationOrbitListing vertices action)
        (fun orbit => (gammaPeriod action orbit, gamma orbit)) (fun word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaNumericCensus word).val)
  claim_gamma_decreases : ∀ (I : Type) [Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I), partition ≠ discretePartition I →
    ∀ choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block),
      ((fun {I} cycles nodes partition choices => (@arithmeticPrefix.arithmeticPrefix.gammaPartitionWord I cycles nodes partition choices).val) cycles nodes partition choices).length < Nat.card I
  claim_determinant : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    let determinant := (fun {V} [fieldInstance1 : Finite V] matrix => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standardGammaDeterminant V fieldInstance1 matrix).val) ((fun {n} nodes parents row column => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaMinor n nodes parents row column).val) nodes parents)
    determinant = ((fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaTreeSum V fieldInstance1 nodes root allowed).val) nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int) ∧
    0 ≤ determinant ∧
    ((∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) → determinant = 0)
  claim_producers_gamma : ∀ word, (fun word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.GammaWordValid word).val) word → (arithmeticPrefix.arithmeticPrefix.gammaCompiler.val) word = (fun word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaNumericCensus word).val) word
  claim_producers_primitive : ∀ mode word, (arithmeticPrefix.arithmeticPrefix.electionPrimitiveCompiler.val) mode word = (fun mode word => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionValidPrimitive mode word).val) mode word
  claim_producers_fixed : ∀ mode (V : Type) [Finite V] (action : LabelIso V V),
    (fun mode word => (@arithmeticPrefix.arithmeticPrefix.electionModeFixed mode word).val) mode ((fun profile => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.unrestrictedCycleProfileWord profile).val) (orbitProfile action)) =
      (Nat.card (FixedElectionGraph mode action) : Int)
  claim_producers_classes : ∀ mode n loops, (fun mode loops n => (@arithmeticPrefix.electionModeNumerator mode loops n).val) mode loops n =
    (((fun mode loops n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionPhysicalOrbitNumber mode loops n).val) mode loops n * n.factorial : Nat) : Int)
  claim_massKernel_above : ∀ weights total,weights.sum<total → (arithmeticPrefix.arithmeticPrefix.groupedMassKernel.val) weights total=0
  claim_massKernel_singleton : ∀ weight total,(arithmeticPrefix.arithmeticPrefix.groupedMassKernel.val) [weight] total=if total=weight then 1 else 0
  claim_massUnit : ∀ n, (arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.groupedHeaderMass.val) (List.replicate n 1) = (fun n => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.somewhere n).val) n
  claim_terminalStructure_structureTheorem : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    (fun {V} E v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.ExactlyOnePredecessor V E v).val) E a ∧ (fun {V} E v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.ExactlyOnePredecessor V E v).val) E b ∧
    (∀ v, v ≠ a → v ≠ b → (fun {V} E v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.ExactlyTwoPredecessors V E v).val) E v) ∧ (∀ root, T1T2Collapse E root)
  claim_terminalStructure_count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2)
  claim_terminalFans_recurrence : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b p : V) (different : b≠a),
    (fun {V} [fieldInstance1 : Finite V] capacity a b p => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.predecessorMass V fieldInstance1 capacity a b p).val) capacity a b p = (fun {V} [fieldInstance1 : Finite V] capacity a b different observe => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.flatFanMass V fieldInstance1 capacity a b different observe).val) capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        (fun {V} [fieldInstance1 : Finite V] capacity {a b} block observe => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.fanBlockMass V fieldInstance1 capacity a b block observe).val) capacity block (fun v => if v=p then 1 else 0))
  claim_terminalFans_decreases : ∀ (V : Type) [Finite V] (a b : V) (block : AnchoredBlock V a b),
    Nat.card {v : V // block.val v}<Nat.card V
  claim_terminalFans_total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    populationSum (fun p => (fun {V} [fieldInstance1 : Finite V] capacity a b p => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.predecessorMass V fieldInstance1 capacity a b p).val) capacity a b p)=(fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.terminalMass V fieldInstance1 capacity a b).val) capacity a b
  claim_twoAllLabels : ∀ (V : Type) [Finite V] (mass : V → Nat) (a b : V), a≠b →
    (fun first second weights => (@arithmeticPrefix.arithmeticPrefix.closedCanonicalTwoHeaderMass first second weights).val) (mass a) (mass b)
      ((ordinaryTwoMarkListing (ordinaryListing V) a b).elements.map (fun v => mass v.val)) =
      (fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.twoRootMass V fieldInstance1 capacity a b).val) (fun v => 2^(mass v)-1) a b
  claim_twoSecondMoment : ∀ n, 2≤n →
    (fun first second weights => (@arithmeticPrefix.arithmeticPrefix.closedCanonicalTwoHeaderMass first second weights).val) 1 1 (List.replicate (n-2) 1) = (fun n s => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.moment n s).val) n 2
  claim_twoRootRecurrence_recurrence : ∀ (V : Type) [Finite V] (weight : V → Nat) (a b : V), a≠b →
    ((fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.twoRootMass V fieldInstance1 capacity a b).val) (fun v => 2^weight v-1) a b : Int) =
      ((fun {V} [fieldInstance1 : Finite V] capacity a b => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.terminalMass V fieldInstance1 capacity a b).val) (fun v => 2^weight v-1) a b : Int) +
      populationSum (fun partition : Setoid V => (fun {V} partition => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.partitionSign V partition).val) partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          ((fun {V} [fieldInstance1 : Finite V] partition weight allowed a b => (@arithmeticPrefix.arithmeticPrefix.protectedFactor V fieldInstance1 partition weight allowed a b).val) partition weight allowed a b : Int)))
  claim_standard_gamma_block_determinant : ∀ {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d), let retained := ((fun {N} vertices root excluded => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2ActualRetainedNonrootWord N vertices root excluded).val) vertices choice.fst ((fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice)).map nodes
    let absent := ((fun {N} vertices excluded => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2ActualExcludedWord N vertices excluded).val) vertices ((fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice)).map nodes
    (fun {V} [fieldInstance1 : Finite V] matrix => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.standardGammaDeterminant V fieldInstance1 matrix).val)
      ((fun {n} nodes parents row column => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaMinor n nodes parents row column).val) ((fun root retained excluded => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.electionT2EqSourceTreeTupleNodes root retained excluded).val) (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1)))=
      ((fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaTreeSum V fieldInstance1 nodes root allowed).val) nodes choice.fst (fun v => ¬(fun {V} choice v => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaExcluded V choice v).val) choice v) : Int)
  claim_gamma_partition_word_length : ∀ {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)), ((fun {I} cycles nodes partition choices => (@arithmeticPrefix.arithmeticPrefix.gammaPartitionWord I cycles nodes partition choices).val) cycles nodes partition choices).length = Nat.card (Quotient partition)
  claim_gamma_partition_word_strictly_shorter : ∀ {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (different : partition ≠ discretePartition I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)), ((fun {I} cycles nodes partition choices => (@arithmeticPrefix.arithmeticPrefix.gammaPartitionWord I cycles nodes partition choices).val) cycles nodes partition choices).length < Nat.card I
  claim_gamma_unit_census : ∀ {V : Type} [Finite V] (action : LabelIso V V), (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val) action (fun _ => [1]) = (Nat.card (GammaFixedGraph action) : Int)
  claim_gamma_empty_census : ∀ (action : LabelIso (Fin 0) (Fin 0))
    (gamma : PermutationOrbit action → List Nat), (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val) action gamma = 0
  claim_gamma_singleton_census : ∀ {V : Type} [Finite V] [Subsingleton V] (base : V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat), (fun {V} [fieldInstance1 : Finite V] action gamma => (@arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.gammaPhysicalCensus V fieldInstance1 action gamma).val) action gamma = 1

end ReducibleFlow.Statement
