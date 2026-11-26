module
public import PublicationArithmeticCertificate
public import ArithmeticCarrierPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u
def arithmeticData : PublicationArithmeticData6 := nativePublicationArithmeticData6
theorem arithmetic_data_unique (candidate : PublicationArithmeticData6) :
    candidate = arithmeticData := arithmetic_data_6_unique candidate

theorem factorial_program : Factorial = Nat.factorial := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [Factorial, Nat.factorial_succ, ih]

def FactorialProgramOutput (candidate : Nat → Nat) : Prop := candidate = Nat.factorial

theorem factorial_program_output_native : FactorialProgramOutput Factorial := factorial_program

theorem factorial_program_output_unique (candidate : Nat → Nat)
    (specified : FactorialProgramOutput candidate) : candidate = Factorial :=
  specified.trans factorial_program.symm

theorem election_mode_program {V : Type u} (E : V → V → Prop) :
    ElectionModeValid .some E = SomeElectionReducible E ∧ ElectionModeValid .every E = EveryElectionReducible E := ⟨rfl, rfl⟩

def ModeSelectorOutput (candidate : {V : Type u} → ElectionMode → (V → V → Prop) → Prop) : Prop :=
  ∀ (V : Type u) (E : V → V → Prop),
    candidate .some E = SomeElectionReducible E ∧ candidate .every E = EveryElectionReducible E

theorem mode_selector_output_native : ModeSelectorOutput (@ElectionModeValid.{u}) := by
  intro V E
  exact ⟨rfl, rfl⟩

theorem mode_selector_output_unique
    (candidate : {V : Type u} → ElectionMode → (V → V → Prop) → Prop)
    (specified : ModeSelectorOutput @candidate) : @candidate = @ElectionModeValid.{u} := by
  funext V mode E
  cases mode with
  | some => exact (specified V E).1
  | every => exact (specified V E).2

theorem cyclic_permutation_program (size : Nat) [NeZero size] (positive : 0 < size) :
    (cyclicPermutation size positive).forward = (fun v => v + 1) ∧
    (cyclicPermutation size positive).backward = (fun v => v - 1) := ⟨rfl, rfl⟩

def CyclicPermutationOutput
    (candidate : (size : Nat) → 0 < size → LabelIso (Fin size) (Fin size)) : Prop :=
  ∀ (size : Nat) [NeZero size] (positive : 0 < size),
    (candidate size positive).forward = (fun v => v + 1) ∧
    (candidate size positive).backward = (fun v => v - 1)

theorem label_iso_fields_unique {V : Type u} {first second : LabelIso V V}
    (forward : first.forward = second.forward) (backward : first.backward = second.backward) : first = second := by
  cases first
  cases second
  cases forward
  cases backward
  rfl

theorem cyclic_permutation_output_native : CyclicPermutationOutput cyclicPermutation := cyclic_permutation_program

theorem cyclic_permutation_output_unique
    (candidate : (size : Nat) → 0 < size → LabelIso (Fin size) (Fin size))
    (specified : CyclicPermutationOutput candidate) : candidate = cyclicPermutation := by
  funext size positive
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  apply label_iso_fields_unique
  · exact (specified size positive).1.trans (cyclic_permutation_program size positive).1.symm
  · exact (specified size positive).2.trans (cyclic_permutation_program size positive).2.symm
local notation "Determined(" A "," expected ")" => {value : A // value = expected}

abbrev Values.data1 := arithmeticData.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix
abbrev Values.data2 := arithmeticData.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix
abbrev Values.data3 := arithmeticData.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix
abbrev Values.data4 := arithmeticData.arithmeticPrefix.arithmeticPrefix
abbrev Values.data5 := arithmeticData.arithmeticPrefix
abbrev Values.data6 := arithmeticData

abbrev Values.NonSourceElectionRegions := fun {V} E => (@Values.data2.NonSourceElectionRegions V E).val
abbrev Values.moment := fun n s => (@Values.data2.moment n s).val
abbrev Values.distribution := fun n j => (@Values.data3.distribution n j).val
abbrev Values.headers := fun {n} E => (@Values.data2.headers n E).val
abbrev Values.somewhere := fun n => (@Values.data2.somewhere n).val
abbrev Values.strongRoot := Values.data2.strongRoot.val
abbrev Values.everywhere := fun n => (@Values.data2.everywhere n).val
abbrev Values.ordinaryKernel := fun n => (@Values.data3.ordinaryKernel n).val
abbrev Values.correctionKernel := fun mode n => (@Values.data4.correctionKernel mode n).val
abbrev Values.headerMass := fun {V} [fieldInstance1 : Finite V] capacity => (@Values.data3.headerMass V fieldInstance1 capacity).val
abbrev Values.partitionSign := fun {V} partition => (@Values.data2.partitionSign V partition).val
abbrev Values.partitionFactor := fun {V} [fieldInstance1 : Finite V] partition weight allowed => (@Values.data4.partitionFactor V fieldInstance1 partition weight allowed).val
abbrev Values.gammaPhysicalCensus := fun {V} [fieldInstance1 : Finite V] action gamma => (@Values.data3.gammaPhysicalCensus V fieldInstance1 action gamma).val
abbrev Values.gammaPhysicalCycle := fun {V} [fieldInstance1 : Finite V] action base gamma => (@Values.data3.gammaPhysicalCycle V fieldInstance1 action base gamma).val
abbrev Values.gammaInverseSum := fun {I} [fieldInstance1 : Finite I] cycles nodes lookup => (@Values.data5.gammaInverseSum I fieldInstance1 cycles nodes lookup).val
abbrev Values.gammaNumericCensus := fun word => (@Values.data4.gammaNumericCensus word).val
abbrev Values.gammaPartitionWord := fun {I} cycles nodes partition choices => (@Values.data5.gammaPartitionWord I cycles nodes partition choices).val
abbrev Values.standardGammaDeterminant := fun {V} [fieldInstance1 : Finite V] matrix => (@Values.data2.standardGammaDeterminant V fieldInstance1 matrix).val
abbrev Values.gammaMinor := fun {n} nodes parents row column => (@Values.data3.gammaMinor n nodes parents row column).val
abbrev Values.gammaTreeSum := fun {V} [fieldInstance1 : Finite V] nodes root allowed => (@Values.data4.gammaTreeSum V fieldInstance1 nodes root allowed).val
abbrev Values.GammaWordValid := fun word => (@Values.data1.GammaWordValid word).val
abbrev Values.gammaCompiler := Values.data5.gammaCompiler.val
abbrev Values.electionValidPrimitive := fun mode word => (@Values.data3.electionValidPrimitive mode word).val
abbrev Values.electionPrimitiveCompiler := Values.data5.electionPrimitiveCompiler.val
abbrev Values.electionModeFixed := fun mode word => (@Values.data5.electionModeFixed mode word).val
abbrev Values.unrestrictedCycleProfileWord := fun profile => (@Values.data1.unrestrictedCycleProfileWord profile).val
abbrev Values.electionModeNumerator := fun mode loops n => (@Values.data6.electionModeNumerator mode loops n).val
abbrev Values.electionPhysicalOrbitNumber := fun mode loops n => (@Values.data2.electionPhysicalOrbitNumber mode loops n).val
abbrev Values.groupedMassKernel := Values.data5.groupedMassKernel.val
abbrev Values.groupedHeaderMass := Values.data4.groupedHeaderMass.val
abbrev Values.ExactlyOnePredecessor := fun {V} E v => (@Values.data1.ExactlyOnePredecessor V E v).val
abbrev Values.ExactlyTwoPredecessors := fun {V} E v => (@Values.data1.ExactlyTwoPredecessors V E v).val
abbrev Values.predecessorMass := fun {V} [fieldInstance1 : Finite V] capacity a b p => (@Values.data3.predecessorMass V fieldInstance1 capacity a b p).val
abbrev Values.flatFanMass := fun {V} [fieldInstance1 : Finite V] capacity a b different observe => (@Values.data3.flatFanMass V fieldInstance1 capacity a b different observe).val
abbrev Values.fanBlockMass := fun {V} [fieldInstance1 : Finite V] capacity {a b} block observe => (@Values.data4.fanBlockMass V fieldInstance1 capacity a b block observe).val
abbrev Values.terminalMass := fun {V} [fieldInstance1 : Finite V] capacity a b => (@Values.data4.terminalMass V fieldInstance1 capacity a b).val
abbrev Values.closedCanonicalTwoHeaderMass := fun first second weights => (@Values.data5.closedCanonicalTwoHeaderMass first second weights).val
abbrev Values.twoRootMass := fun {V} [fieldInstance1 : Finite V] capacity a b => (@Values.data4.twoRootMass V fieldInstance1 capacity a b).val
abbrev Values.protectedFactor := fun {V} [fieldInstance1 : Finite V] partition weight allowed a b => (@Values.data5.protectedFactor V fieldInstance1 partition weight allowed a b).val
abbrev Values.electionT2ActualRetainedNonrootWord := fun {N} vertices root excluded => (@Values.data1.electionT2ActualRetainedNonrootWord N vertices root excluded).val
abbrev Values.gammaExcluded := fun {V} choice v => (@Values.data2.gammaExcluded V choice v).val
abbrev Values.electionT2ActualExcludedWord := fun {N} vertices excluded => (@Values.data1.electionT2ActualExcludedWord N vertices excluded).val
abbrev Values.electionT2EqSourceTreeTupleNodes := fun root retained excluded => (@Values.data1.electionT2EqSourceTreeTupleNodes root retained excluded).val

theorem publication_some_components : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    Values.NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h := by
  exact publicationArithmetic.claim_someComponents

theorem publication_every_components : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    Values.NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h := by
  exact publicationArithmetic.claim_everyComponents

theorem publication_moments_binomial : ∀ n s, s ≤ n → n.choose s * Values.moment n s =
    ∑ j ∈ Finset.range (n+1), j.choose s * Values.distribution n j := by
  exact publicationArithmetic.claim_moments_binomial

theorem publication_moments_inversion : ∀ n j, j ≤ n → (Values.distribution n j : Int) =
    ∑ t ∈ Finset.range (n-j+1), (-1 : Int)^t * ((j+t).choose j : Int) *
      (n.choose (j+t) : Int) * (Values.moment n (j+t) : Int) := by
  exact publicationArithmetic.claim_moments_inversion

theorem publication_moments_no_single_header : ∀ n, 2 ≤ n → ∀ E : Fin n → Fin n → Prop, Strong E → Values.headers E ≠ 1 := by
  exact publicationArithmetic.claim_moments_noSingleHeader

theorem publication_moments_singleton_class_empty : ∀ n, 2 ≤ n → Values.distribution n 1 = 0 := by
  exact publicationArithmetic.claim_moments_singletonClassEmpty

theorem publication_moments_somewhere_count : ∀ n, (Values.somewhere n : Int) = ∑ t ∈ Finset.range n,
    (-1 : Int)^(t+2) * (n.choose (t+1) : Int) * (Values.moment n (t+1) : Int) := by
  exact publicationArithmetic.claim_moments_somewhereCount

theorem publication_moments_one_root : ∀ n, 1 ≤ n → Values.moment n 1 = Values.strongRoot n := by
  exact publicationArithmetic.claim_moments_oneRoot

theorem publication_moments_all_roots : ∀ n, Values.moment n n = Values.everywhere n := by
  exact publicationArithmetic.claim_moments_allRoots

theorem publication_moments_everywhere_class : ∀ n, Values.everywhere n = Values.distribution n n := by
  exact publicationArithmetic.claim_moments_everywhereClass

theorem publication_moments_total : ∀ n, (∑ j ∈ Finset.range (n+1), Values.distribution n j) = strong n := by
  exact publicationArithmetic.claim_moments_total

theorem publication_labeled_elections : ∀ mode, ∃ B D : Nat → Nat → Nat → Int, (∀ ku km, B 0 ku km = if ku=0 ∧ km=0 then 1 else 0) ∧
(∀ n ku km, n < ku+km → B n ku km = 0) ∧
(∀ n, B (n+1) 0 0 = 0) ∧
(∀ n ku km, B (n+1) ku km = ∑ i ∈ Finset.range (n+1), (n.choose i : Int) *
    ((if 0 < ku then Values.ordinaryKernel (i+1) * B (n-i) (ku-1) km else 0) +
     (if 0 < km then Values.correctionKernel mode (i+1) * B (n-i) ku (km-1) else 0))) ∧
(∀ ku km, D 0 ku km = if ku=0 ∧ km=0 then 1 else 0) ∧
(∀ n ku km, n < ku+km → D n ku km = 0) ∧
(∀ n, D (n+1) 0 0 = 0) ∧
(∀ n ku km, ku ≤ n+1 → km ≤ n+1 → D (n+1) ku km =
    ∑ a ∈ Finset.range (ku+1), ∑ b ∈ Finset.range (km+1), ∑ i ∈ Finset.range (n+1),
      (if a+b=0 then 0 else (-1 : Int)^(a+b+1)) * ((n+1).choose (i+1) : Int) *
      B (i+1) a b * (2^((i+1)*(ku-a)) : Nat) * D (n-i) (ku-a) (km-b)) ∧
(∀ n, (election mode n : Int) =
    ∑ ku ∈ Finset.range (n+1), ∑ km ∈ Finset.range (n+1), D n ku km) := by
  exact publicationArithmetic.claim_labeledElections

theorem publication_mass_recurrence : ∀ (V : Type) [Finite V] (_base : V) (weight : V → Nat), 2 ≤ Nat.card V →
    (Values.headerMass (fun v => 2^weight v-1) : Int) =
      (-1 : Int)^(Nat.card V+1) *
        ((Nat.card V-1).factorial * populationProduct (fun v => 2^weight v-1) : Nat) +
      populationSum (fun partition : Setoid V => Values.partitionSign partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          (Values.partitionFactor partition weight allowed : Int))) := by
  exact publicationArithmetic.claim_massRecurrence_recurrence

theorem publication_mass_recurrence_decreases : ∀ (V : Type) [Finite V] (partition : Setoid V), Values.partitionSign partition≠0 →
    Nat.card (Quotient partition)<Nat.card V := by
  exact publicationArithmetic.claim_massRecurrence_decreases

theorem publication_mass_recurrence_singleton : ∀ (V : Type) [Finite V], Nat.card V=1 → ∀ capacity : V → Nat, Values.headerMass capacity=1 := by
  exact publicationArithmetic.claim_massRecurrence_singleton

theorem publication_mass_recurrence_unit : ∀ n, Values.headerMass (fun _ : Fin n => 1)=Values.somewhere n := by
  exact publicationArithmetic.claim_massRecurrence_unit

theorem publication_gamma_recurrence : ∀ (V : Type) [Finite V] (vertices : FiniteListing V) (base : V)
    (action : LabelIso V V), 2 ≤ Nat.card V → ∀ gamma : PermutationOrbit action → List Nat,
    (∀ orbit d, d ∈ gamma orbit → 0 < d) →
    Values.gammaPhysicalCensus action gamma =
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * Values.gammaPhysicalCycle action base gamma +
      Values.gammaInverseSum (permutationOrbitListing vertices action)
        (fun orbit => (gammaPeriod action orbit, gamma orbit)) Values.gammaNumericCensus := by
  exact publicationArithmetic.claim_gamma_recurrence

theorem publication_gamma_decreases : ∀ (I : Type) [Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I), partition ≠ discretePartition I →
    ∀ choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block),
      (Values.gammaPartitionWord cycles nodes partition choices).length < Nat.card I := by
  exact publicationArithmetic.claim_gamma_decreases

theorem publication_determinant : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    let determinant := Values.standardGammaDeterminant (Values.gammaMinor nodes parents)
    determinant = (Values.gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int) ∧
    0 ≤ determinant ∧
    ((∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) → determinant = 0) := by
  exact publicationArithmetic.claim_determinant

theorem publication_producers_gamma : ∀ word, Values.GammaWordValid word → Values.gammaCompiler word = Values.gammaNumericCensus word := by
  exact publicationArithmetic.claim_producers_gamma

theorem publication_producers_primitive : ∀ mode word, Values.electionPrimitiveCompiler mode word = Values.electionValidPrimitive mode word := by
  exact publicationArithmetic.claim_producers_primitive

theorem publication_producers_fixed : ∀ mode (V : Type) [Finite V] (action : LabelIso V V),
    Values.electionModeFixed mode (Values.unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph mode action) : Int) := by
  exact publicationArithmetic.claim_producers_fixed

theorem publication_producers_classes : ∀ mode n loops, Values.electionModeNumerator mode loops n =
    ((Values.electionPhysicalOrbitNumber mode loops n * n.factorial : Nat) : Int) := by
  exact publicationArithmetic.claim_producers_classes

theorem publication_mass_kernel_above : ∀ weights total,weights.sum<total → Values.groupedMassKernel weights total=0 := by
  exact publicationArithmetic.claim_massKernel_above

theorem publication_mass_kernel_singleton : ∀ weight total,Values.groupedMassKernel [weight] total=if total=weight then 1 else 0 := by
  exact publicationArithmetic.claim_massKernel_singleton

theorem publication_mass_unit : ∀ n, Values.groupedHeaderMass (List.replicate n 1) = Values.somewhere n := by
  exact publicationArithmetic.claim_massUnit

theorem publication_terminal_fan_structure : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    Values.ExactlyOnePredecessor E a ∧ Values.ExactlyOnePredecessor E b ∧
    (∀ v, v ≠ a → v ≠ b → Values.ExactlyTwoPredecessors E v) ∧ (∀ root, T1T2Collapse E root) := by
  exact publicationArithmetic.claim_terminalStructure_structureTheorem

theorem publication_terminal_fan_count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2) := by
  exact publicationArithmetic.claim_terminalStructure_count

theorem publication_terminal_fans_recurrence : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b p : V) (different : b≠a),
    Values.predecessorMass capacity a b p = Values.flatFanMass capacity a b different (fun v => @ite Nat (v=p) (Classical.propDecidable (v=p)) 1 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        Values.fanBlockMass capacity block (fun v => @ite Nat (v=p) (Classical.propDecidable (v=p)) 1 0)) := by
  exact publicationArithmetic.claim_terminalFans_recurrence

theorem publication_terminal_fans_decreases : ∀ (V : Type) [Finite V] (a b : V) (block : AnchoredBlock V a b),
    Nat.card {v : V // block.val v}<Nat.card V := by
  exact publicationArithmetic.claim_terminalFans_decreases

theorem publication_terminal_fans_total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    populationSum (fun p => Values.predecessorMass capacity a b p)=Values.terminalMass capacity a b := by
  exact publicationArithmetic.claim_terminalFans_total

theorem publication_two_all_labels : ∀ (V : Type) [Finite V] (mass : V → Nat) (a b : V), a≠b →
    Values.closedCanonicalTwoHeaderMass (mass a) (mass b)
      ((ordinaryTwoMarkListing (ordinaryListing V) a b).elements.map (fun v => mass v.val)) =
      Values.twoRootMass (fun v => 2^(mass v)-1) a b := by
  exact publicationArithmetic.claim_twoAllLabels

theorem publication_two_second_moment : ∀ n, 2≤n →
    Values.closedCanonicalTwoHeaderMass 1 1 (List.replicate (n-2) 1) = Values.moment n 2 := by
  exact publicationArithmetic.claim_twoSecondMoment

theorem publication_two_root_recurrence : ∀ (V : Type) [Finite V] (weight : V → Nat) (a b : V), a≠b →
    (Values.twoRootMass (fun v => 2^weight v-1) a b : Int) =
      (Values.terminalMass (fun v => 2^weight v-1) a b : Int) +
      populationSum (fun partition : Setoid V => Values.partitionSign partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          (Values.protectedFactor partition weight allowed a b : Int))) := by
  exact publicationArithmetic.claim_twoRootRecurrence_recurrence

theorem publication_gamma_matrix_tree_determinant : ∀ {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d), let retained := (Values.electionT2ActualRetainedNonrootWord vertices choice.fst (Values.gammaExcluded choice)).map nodes
    let absent := (Values.electionT2ActualExcludedWord vertices (Values.gammaExcluded choice)).map nodes
    Values.standardGammaDeterminant
      (Values.gammaMinor (Values.electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1)))=
      (Values.gammaTreeSum nodes choice.fst (fun v => ¬Values.gammaExcluded choice v) : Int) := by
  exact publicationArithmetic.claim_standard_gamma_block_determinant

theorem publication_gamma_partition_word_length : ∀ {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)), (Values.gammaPartitionWord cycles nodes partition choices).length = Nat.card (Quotient partition) := by
  exact publicationArithmetic.claim_gamma_partition_word_length

theorem publication_gamma_partition_word_strictly_shorter : ∀ {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (different : partition ≠ discretePartition I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)), (Values.gammaPartitionWord cycles nodes partition choices).length < Nat.card I := by
  exact publicationArithmetic.claim_gamma_partition_word_strictly_shorter

theorem publication_gamma_unit_census : ∀ {V : Type} [Finite V] (action : LabelIso V V), Values.gammaPhysicalCensus action (fun _ => [1]) = (Nat.card (GammaFixedGraph action) : Int) := by
  exact publicationArithmetic.claim_gamma_unit_census

theorem publication_gamma_empty_census : ∀ (action : LabelIso (Fin 0) (Fin 0))
    (gamma : PermutationOrbit action → List Nat), Values.gammaPhysicalCensus action gamma = 0 := by
  exact publicationArithmetic.claim_gamma_empty_census

theorem publication_gamma_singleton_census : ∀ {V : Type} [Finite V] [Subsingleton V] (base : V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat), Values.gammaPhysicalCensus action gamma = 1 := by
  exact publicationArithmetic.claim_gamma_singleton_census

#print axioms publication_some_components
#print axioms publication_every_components
#print axioms publication_moments_binomial
#print axioms publication_moments_inversion
#print axioms publication_moments_no_single_header
#print axioms publication_moments_singleton_class_empty
#print axioms publication_moments_somewhere_count
#print axioms publication_moments_one_root
#print axioms publication_moments_all_roots
#print axioms publication_moments_everywhere_class
#print axioms publication_moments_total
#print axioms publication_labeled_elections
#print axioms publication_mass_recurrence
#print axioms publication_mass_recurrence_decreases
#print axioms publication_mass_recurrence_singleton
#print axioms publication_mass_recurrence_unit
#print axioms publication_gamma_recurrence
#print axioms publication_gamma_decreases
#print axioms publication_determinant
#print axioms publication_producers_gamma
#print axioms publication_producers_primitive
#print axioms publication_producers_fixed
#print axioms publication_producers_classes
#print axioms publication_mass_kernel_above
#print axioms publication_mass_kernel_singleton
#print axioms publication_mass_unit
#print axioms publication_terminal_fan_structure
#print axioms publication_terminal_fan_count
#print axioms publication_terminal_fans_recurrence
#print axioms publication_terminal_fans_decreases
#print axioms publication_terminal_fans_total
#print axioms publication_two_all_labels
#print axioms publication_two_second_moment
#print axioms publication_two_root_recurrence
#print axioms publication_gamma_matrix_tree_determinant
#print axioms publication_gamma_partition_word_length
#print axioms publication_gamma_partition_word_strictly_shorter
#print axioms publication_gamma_unit_census
#print axioms publication_gamma_empty_census
#print axioms publication_gamma_singleton_census
end ReducibleFlow.Statement
