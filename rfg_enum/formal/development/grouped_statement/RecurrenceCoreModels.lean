module
public import AuthorScopePackages
public import ProtectedPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Mathematical kernels, strict contraction, terminal combinatorics,
and every original program-count conclusion; no fuel bookkeeping. -/
structure RecurrenceCoreSpecification : Prop where
  normalForm : ∀ n (E : Fin n → Fin n → Prop), Loopless E → Strong E →
    ∃ N, Reach (PartitionStep E) (discretePartition (Fin n)) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition (Fin n)) T →
        PartitionNormal E T → T=N) ∧ (PartitionOneCell N ↔ HasUnpointedHeader E)
  someComponents : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h
  everyComponents : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h
  moments : MomentSpecification
  labeledElections : ∀ mode, ∃ B D, ElectionSpecification mode B D
  massRecurrence : MassSpecification
  gamma : GammaPhysicalSpecification
  determinant : StandardGammaDeterminantSpecification
  someProducer : CompiledSomeElectionSpecification
  everyProducer : BareEveryElectionSpecification
  massKernel : GroupedMassKernelSpecification
  massCount : ∀ weights,groupedHeaderMass weights=
    headerMass (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1)
  massUnit : ∀ n,groupedHeaderMass (List.replicate n 1)=somewhere n
  terminalStructure : TerminalSpecification
  terminalFans : FanSpecification
  terminalCount : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    closedFanTotal capacity a b=terminalMass capacity a b
  twoCount : ∀ first second weights,closedTwoHeaderMass first second weights=
    twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none)
  twoAllLabels : ∀ (V : Type) [Finite V] (mass : V → Nat) (a b : V),a≠b →
    closedCanonicalTwoHeaderMass (mass a) (mass b)
      ((ordinaryTwoMarkListing (ordinaryListing V) a b).elements.map (fun v => mass v.val))=
      twoRootMass (fun v => 2^(mass v)-1) a b
  twoSecondMoment : ∀ n,2≤n → closedCanonicalTwoHeaderMass 1 1 (List.replicate (n-2) 1)=moment n 2
  twoRootRecurrence : ProtectedSpecification

/-- Only internal fuel/boundary laws separated under the explicit
implementation-law authorization. All six remain proved. -/
structure RecurrenceFuelLaws : Prop where
  massFuel : ∀ fuel weights,weights.length≤fuel → groupedHeaderMassFuel fuel weights=
    (headerMass (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1) : Int)
  massNonnegative : ∀ fuel weights,weights.length≤fuel → 0≤groupedHeaderMassFuel fuel weights
  terminalFuel : ∀ fuel (V : Type) [Finite V] (capacity : V → Nat) (a b p : V), Nat.card V≤fuel →
    closedFanFuel fuel V capacity a b p=predecessorMass capacity a b p
  protectedRootOnly : ∀ root total,groupedProtectedMassKernel root [] total=if total=root then 1 else 0
  twoFuel : ∀ fuel first second weights,weights.length+1≤fuel →
    closedTwoHeaderFuel fuel first second weights=
      (twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none) : Int)
  twoNonnegative : ∀ fuel first second weights,weights.length+1≤fuel → 0≤closedTwoHeaderFuel fuel first second weights

end ReducibleFlow.Statement
