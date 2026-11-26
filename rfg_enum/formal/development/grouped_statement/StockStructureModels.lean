module
public import CardinalStructureModels
public import CycleStockSpecificationModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Whole structural subject: all eleven principal fields remain. Only
the rooted cycle-index coordinate representation is changed in this pilot. -/
structure StockStructureSpecification : Prop where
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
  rootedCycleIndex : StockCardinalCycleSpecification
  closedUnpointedCycleIndex : CardinalBareUnpointedSpecification

end ReducibleFlow.Statement
