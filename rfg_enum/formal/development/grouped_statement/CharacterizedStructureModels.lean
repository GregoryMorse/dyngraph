module
public import CardinalStructureModels
public import CharacterizedCycleModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- All eleven original structural fields. The cycle field is specified
by its complete unique arithmetic solution, not its implementation schedule. -/
structure CharacterizedStructureSpecification : Prop where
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
  rootedCycleIndex : CharacterizedCardinalCycleSpecification
  closedUnpointedCycleIndex : CardinalBareUnpointedSpecification

end ReducibleFlow.Statement
