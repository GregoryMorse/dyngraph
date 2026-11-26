module
public import CardinalStructureModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- All principal structural and counting results. Only the three
explicitly authorized supporting groups are presented separately. -/
structure PublicationStructureSpecification : Prop where
  everyRootGeometry : EverywhereGeometrySpecification
  singleEntryAndReversal : StructuralSpecification
  edgeBoundAndWitnesses : EdgeSpecification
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
  rootedCycleIndex : CardinalCycleSpecification
  closedUnpointedCycleIndex : CardinalBareUnpointedSpecification

/-- Complete original auxiliary structural groups, still proved
and audited rather than assumed by the public theorem. -/
structure StructuralSupportingSpecification : Prop where
  rootedStructure : RootedStructureSpecification
  decoratedOrbitTransfer : RootedOrbitTransferSpecification
  finiteNetworkRecognition : NetworkRecognition

end ReducibleFlow.Statement
