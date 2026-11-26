module
public import StructureEverywhereModels
public import EverywhereGeometryModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The same structural/every-root mathematical subject without duplicating
the partition-normal-form and election characterizations of the next subject.
The six counting/support clauses below are the unchanged full propositions. -/
structure CompactStructureSpecification : Prop where
  rootedStructure : RootedStructureSpecification
  everyRootGeometry : EverywhereGeometrySpecification
  singleEntryAndReversal : StructuralSpecification
  edgeBoundAndWitnesses : EdgeSpecification
  decoratedOrbitTransfer : RootedOrbitTransferSpecification
  ordinarySpecies : ∃ tau marked blockSeries,
    SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=
      sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries)
  uniqueEntrySpecies : ueeRooted=rootedUEEOperator ueeRooted ∧
    ueeUnrooted=unrootedUEEOperator ueeRooted ∧
    ∀ a b : RationalSeries, a=rootedUEEOperator a →
      b=unrootedUEEOperator a → a=ueeRooted ∧ b=ueeUnrooted
  support : SupportSpecification
  finiteNetworkRecognition : NetworkRecognition
  rootedCycleIndex : CycleFunctionalSpecification
  closedUnpointedCycleIndex : BareUnpointedSpecification

end ReducibleFlow.Statement
