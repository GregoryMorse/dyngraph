module
public import CoreCountingModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v

/-- Exact coordinates of the simultaneous maximal mark-free quotient.
The label is onto, its fibers are precisely the original canonical clean
regions, and it determines every quotient edge, header and physical mark.
There is no evaluator, count or unconstrained graph choice among the inputs. -/
structure QuotientCoreCoordinates (state core : MarkedStrongState.{u})
    (label : state.carrier → core.carrier) : Prop where
  onto : Function.Surjective label
  fibers : ∀ a b, label a=label b ↔ canonicalCleanSameFiber state a b
  edges : core.relation=quotientRelation state.relation label
  header : core.header=label state.header
  marks : ∀ q, core.marks q ↔ ∃ a, state.marks a ∧ label a=q

/-- The eight original core-geometry conclusions, for any exact quotient
coordinates rather than one particular quotient/listing implementation. -/
structure QuotientCoreGeometryLaw (state core : MarkedStrongState.{u})
    (label : state.carrier → core.carrier) : Prop where
  header : ∀ a, label state.header=label a → state.header=a
  marks : ∀ a b, state.marks a → label a=label b → a=b
  maximal : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e →
    ∀ a, label a=label e ↔ S a
  eachRoot : ∀ a, (a=state.header ∨ state.marks a) →
    (T1T2Collapse state.relation a ↔ T1T2Collapse core.relation (label a))
  joint : state.AllMarksValid ↔ core.AllMarksValid
  shape : CoreSelfcoreShape core
  maximalPosition : ∀ region : CanonicalCleanRegion state,
    CanonicalInflatablePosition core (label region.val.2)
  positions : ∀ q, CanonicalInflatablePosition core q →
    ∃ region : CanonicalCleanRegion state, label region.val.2=q ∧
      ∀ other : CanonicalCleanRegion state, label other.val.2=q → other=region

/-- Proposed implementation-independent core interface. Existence prevents
vacuous coordinates, and the universal law covers every exact realization.
All four original, full physical inflation/allocation counts remain literal.
The bridge to CoreCountingSpecification is not yet a proved release claim. -/
structure QuotientCoreCountingSpecification : Prop where
  existsCore : ∀ state : MarkedStrongState.{u},
    ∃ core : MarkedStrongState.{u}, ∃ label, QuotientCoreCoordinates state core label
  geometry : ∀ (state core : MarkedStrongState.{u}) (label : state.carrier → core.carrier),
    QuotientCoreCoordinates state core label → QuotientCoreGeometryLaw state core label
  frameCount : ∀ (core : MarkedStrongState.{u}) (V : Type v) (frame : CanonicalCoreInflationFrame core V),
    Nat.card (CanonicalInflationFiber frame)=coreFrameProduct frame
  markedFrameCount : ∀ (core : MarkedStrongState.{u}) (V : Type v) (frame : CanonicalCoreInflationFrame core V),
    Nat.card (CoreMarkedFrameFiber frame)=if core.AllMarksValid then coreFrameProduct frame else 0
  allocationCount : ∀ (core : MarkedStrongState.{u}) (A : Type v) (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core),
    (Nat.card (CanonicalInflationUnframedGraphs core extras loopless shape) : Int)=coreInflationSum core extras
  markedAllocationCount : ∀ (core : MarkedStrongState.{u}) (A : Type v) (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core),
    (Nat.card (CoreMarkedUnframedFiber core extras loopless shape) : Int)=
      if core.AllMarksValid then coreInflationSum core extras else 0

end ReducibleFlow.Statement
