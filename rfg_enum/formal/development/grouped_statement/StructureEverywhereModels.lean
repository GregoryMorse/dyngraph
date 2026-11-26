module
public import RootedPublicationModels
public import NetworkRecognitionModels
public import UEEModels
public import CycleFunctionalSemantics
public import ElevenBareUnpointedModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Complete mathematical structural/every-root subject. All graph predicates,
finite actions, formal operations and closed counting producers are defined
in the constituent models; none of the counts is an input oracle. The
ordinary species equations include both actual-population identifications
and uniqueness, not just an arbitrary solution of the displayed equations.
The bare eleven-class theorem is not a universal network congruence. -/
structure StructureEverywhereSpecification : Prop where
  geometry : GeometrySpecification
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
