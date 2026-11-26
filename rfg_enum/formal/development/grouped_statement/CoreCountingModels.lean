module
public import CanonicalInflationLabelProfiles
public import PopulationSums

/-! Ordinary population formulation of canonical mark-free core reduction.
The graph fibers below are literal canonical-core fibers, not a grammar
assumption. Inflation factors retain full core outdegrees and fixed entries. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v

/-- A supplied complete finite listing proves finiteness, not a count oracle. -/
theorem core_listing_finite {A : Type u} (vertices : FiniteListing A) : Finite A := by
  letI := Fintype.ofList vertices.elements vertices.complete
  infer_instance

/-- Actual finite core carrier and its actual singleton-clean positions. -/
theorem core_positions_finite (core : MarkedStrongState.{u}) :
    Finite {q // CanonicalInflatablePosition core q} := by
  letI := core_listing_finite core.vertices
  infer_instance

/-- One pointed region of the full cell size and one nonempty source subset
per actual outgoing core edge. -/
def corePointedCount (size : Nat) : Nat :=
  Nat.casesOn size 0 (fun n => Nat.card (StrongRootedGraph (Fin (n+1)) ⟨0, Nat.zero_lt_succ n⟩))

/-- The pointed count times the independent choices on all outgoing arcs. -/
def coreCellFactor (size degree : Nat) : Nat := corePointedCount size * (2^size-1)^degree

/-- Full fixed-frame product. Cells outside the inflatable positions are
forced singletons by the frame, including the header and every mark. -/
def coreFrameProduct {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) : Nat :=
  letI := core_listing_finite core.vertices
  populationProduct (fun q => coreCellFactor (Nat.card {a : V // frame.label a = q})
    (Nat.card {r : core.carrier // core.relation q r}))

/-- Bounded added-label populations on the genuine inflatable positions.
Impossible totals receive coefficient zero, rather than a new hypothesis. -/
abbrev CorePopulations (core : MarkedStrongState.{u}) (added : Nat) :=
  {q // CanonicalInflatablePosition core q} → Fin (added+1)

/-- Literal multinomial coefficient for a realizable population vector.
Realizability is just a finite labeled assignment with the specified fiber
sizes. All original labels remain distinct. -/
def coreMultinomial (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (counts : CorePopulations core extras.elements.length) : Nat :=
  letI := core_positions_finite core
  if ∃ tag : A → {q // CanonicalInflatablePosition core q},
      ∀ q, Nat.card {a : A // tag a = q} = (counts q).val then
    extras.elements.length.factorial / populationProduct (fun q => (counts q).val.factorial)
  else 0

/-- A noninflatable core vertex receives no added label. -/
def coreExtraCount (core : MarkedStrongState.{u}) {added : Nat} (counts : CorePopulations core added)
    (q : core.carrier) : Nat :=
  if position : CanonicalInflatablePosition core q then (counts ⟨q, position⟩).val else 0

/-- The manuscript's product with cell size 1+a at every original core vertex. -/
def corePopulationProduct (core : MarkedStrongState.{u}) {added : Nat} (counts : CorePopulations core added) : Nat :=
  letI := core_listing_finite core.vertices
  populationProduct (fun q => coreCellFactor (1+coreExtraCount core counts q)
    (Nat.card {r : core.carrier // core.relation q r}))

/-- Sum all added-label allocations with their exact multinomial factors.
The integer codomain agrees with the signed counting interfaces; every term
here is nonnegative. Empty allowed-position sets are retained. -/
def coreInflationSum (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A) : Int :=
  letI := core_positions_finite core
  populationSum (fun counts : CorePopulations core extras.elements.length =>
    (coreMultinomial core extras counts : Int) * (corePopulationProduct core counts : Int))

/-- Actual valid-mark graphs within one canonical fixed frame. -/
def CoreMarkedFrameFiber {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) :=
  {graph : CanonicalInflationFiber frame //
    ∀ a, core.marks (frame.label a) → T1T2Collapse graph.val.val a}

/-- Actual valid-mark graphs after forgetting the added-label assignment.
The canonical fiber determines that assignment uniquely. -/
def CoreMarkedUnframedFiber (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core) :=
  {graph : CanonicalInflationUnframedGraphs core extras loopless shape //
    (canonicalInflationLabeledState core extras graph.val).AllMarksValid}

/-- Complete core theorem: actual maximal-region collapse, preserved roots,
precise inflatable positions, full fixed-frame counts and labeled allocation
counts, with joint validity filtered on the core rather than assumed. -/
structure CoreCountingSpecification : Prop where
  header : ∀ state : MarkedStrongState.{u}, ∀ v,
    canonicalMarkedCoreVertex state state.header = canonicalMarkedCoreVertex state v → state.header = v
  marks : ∀ state : MarkedStrongState.{u}, ∀ a b, state.marks a →
    canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b → a = b
  maximal : ∀ state : MarkedStrongState.{u}, ∀ S e,
    MaximalMarkedCleanHierarchyRegion state S e → ∀ v,
      canonicalMarkedCoreVertex state v = canonicalMarkedCoreVertex state e ↔ S v
  eachRoot : ∀ state : MarkedStrongState.{u}, ∀ v,
    (v = state.header ∨ state.marks v) →
      (T1T2Collapse state.relation v ↔
        T1T2Collapse (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state v))
  joint : ∀ state : MarkedStrongState.{u},
    state.AllMarksValid ↔ (canonicalMarkedCleanCore state).AllMarksValid
  shape : ∀ state : MarkedStrongState.{u}, CoreSelfcoreShape (canonicalMarkedCleanCore state)
  maximalPosition : ∀ state : MarkedStrongState.{u}, ∀ region : CanonicalCleanRegion state,
    CanonicalInflatablePosition (canonicalMarkedCleanCore state) (canonicalMarkedCoreVertex state region.val.2)
  positions : ∀ state : MarkedStrongState.{u}, ∀ q,
    CanonicalInflatablePosition (canonicalMarkedCleanCore state) q →
      ∃ region : CanonicalCleanRegion state, canonicalMarkedCoreVertex state region.val.2 = q ∧
        ∀ other : CanonicalCleanRegion state, canonicalMarkedCoreVertex state other.val.2 = q → other = region
  frameCount : ∀ (core : MarkedStrongState.{u}) (V : Type v) (frame : CanonicalCoreInflationFrame core V),
    Nat.card (CanonicalInflationFiber frame) = coreFrameProduct frame
  markedFrameCount : ∀ (core : MarkedStrongState.{u}) (V : Type v) (frame : CanonicalCoreInflationFrame core V),
    Nat.card (CoreMarkedFrameFiber frame) = if core.AllMarksValid then coreFrameProduct frame else 0
  allocationCount : ∀ (core : MarkedStrongState.{u}) (A : Type v) (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core),
    (Nat.card (CanonicalInflationUnframedGraphs core extras loopless shape) : Int) = coreInflationSum core extras
  markedAllocationCount : ∀ (core : MarkedStrongState.{u}) (A : Type v) (extras : FiniteListing A)
    (loopless : Loopless core.relation) (shape : CoreSelfcoreShape core),
    (Nat.card (CoreMarkedUnframedFiber core extras loopless shape) : Int) =
      if core.AllMarksValid then coreInflationSum core extras else 0

end ReducibleFlow.Statement
