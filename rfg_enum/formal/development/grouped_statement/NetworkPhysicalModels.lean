module
public import NetworkCellModels

/-! Physical fibers of a finite algebra. A state is realized by a literal
two-pole graph representation; it is never substituted for fixedness of the
graph itself. There is no graph-to-state oracle field in the machine. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The literal private permutation and optional pole exchange. Explicit
Boolean elimination avoids depending on an unrelated compiler matcher. -/
def networkPoleAction {V : Type} (exchange : Bool) (action : LabelIso V V) :
    LabelIso (Sum (Fin 2) V) (Sum (Fin 2) V) :=
  Bool.casesOn exchange (electionPhysicalParallelInteriorLabels action)
    ((electionSPPoleSwapLabels V).trans (electionPhysicalParallelInteriorLabels action))

/-- Fixed physical factors under the actual graph action. The input family
is always instantiated below by an explicitly defined graph population. -/
abbrev NetworkFixedFactors {V : Type} (Family : Type)
    (edges : Family → Sum (Fin 2) V → Sum (Fin 2) V → Prop)
    (action : LabelIso V V) (exchange : Bool) :=
  {graph : Family // transportedRelation (networkPoleAction exchange action) (edges graph) = edges graph}

/-- Realization through a concrete pole-preserving graph representation.
Only finite expression evaluation is used; no chosen classifier is supplied. -/
def NetworkRealizes (machine : NetworkRecognizer) {V : Type}
    (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop) (state : machine.State) : Prop :=
  ∃ model : ElectionSPPhysicalRepresentation edges, machine.evaluate model.expression = state

/-- The literal nonempty S-branch predicate. Explicit pole coordinates
avoid retaining a compiler-shared numeral proof from an unrelated graph map. -/
def NetworkSeriesCondition {V : Type} (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop) : Prop :=
  let first : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let last : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  ElectionPhysicalTwoTerminalDomain edges ∧ Nonempty V ∧ Strong (electionPhysicalParallelInterior edges) ∧
    ¬edges (Sum.inl first) (Sum.inl last) ∧ ¬edges (Sum.inl last) (Sum.inl first)

/-- Actual fixed S graphs in one state fiber, not fixed states. -/
def networkPhysicalSeries (machine : NetworkRecognizer) {V : Type}
    (action : LabelIso V V) (exchange : Bool) (state : machine.State) : Nat :=
  Nat.card {graph : NetworkFixedFactors
      {G : Sum (Fin 2) V → Sum (Fin 2) V → Prop // NetworkSeriesCondition G}
      Subtype.val action exchange //
    NetworkRealizes machine graph.val.val state}

/-- Actual fixed zero-pole-arc graphs, including auxiliary empty UNIT. -/
def networkPhysicalSet (machine : NetworkRecognizer) {V : Type}
    (action : LabelIso V V) (exchange : Bool) (state : machine.State) : Nat :=
  let first : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let last : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  Nat.card {graph : {graph : NetworkFixedFactors
      {G : Sum (Fin 2) V → Sum (Fin 2) V → Prop // ElectionPhysicalTwoTerminalDomain G}
      Subtype.val action exchange //
        ¬graph.val.val (Sum.inl first) (Sum.inl last) ∧ ¬graph.val.val (Sum.inl last) (Sum.inl first)} //
    NetworkRealizes machine graph.val.val.val state}

/-- Actual terminal-irreducible fixed graphs, under the literal ordinary
or pole-exchanged action. Multiple physical graphs in one state are retained. -/
def networkPhysicalGamma (machine : NetworkRecognizer) {V : Type}
    (action : LabelIso V V) (exchange : Bool) (state : machine.State) : Nat :=
  Nat.card {graph : NetworkFixedFactors (ElectionSPTerminalIrreducibleFactor V)
      Subtype.val action exchange //
    NetworkRealizes machine graph.val.val state}

/-- Representation completeness, independence of the representation, and
the exact physical Gamma cell. These are correctness properties of a
single finite algebra, not supplied arithmetic or graph-count callbacks.
The full S/SET recursion and R/M/RM closure remain separate obligations. -/
structure NetworkPhysicalSpecification (machine : NetworkRecognizer) : Prop where
  coverage : ∀ (V : Type) [Finite V] (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop),
    ElectionPhysicalTwoTerminalDomain edges → Nonempty (ElectionSPPhysicalRepresentation edges)
  consistent : ∀ (V : Type) (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop)
      (first second : ElectionSPPhysicalRepresentation edges),
    machine.evaluate first.expression = machine.evaluate second.expression
  gamma : ∀ (V : Type) [Finite V] (action : LabelIso V V) exchange (state : machine.State),
    networkGammaCell machine (Nat.card V) exchange
      (networkPhysicalSeries machine action exchange)
      (networkPhysicalSet machine action exchange) state =
      networkPhysicalGamma machine action exchange state

/-- One finite constructor algebra simultaneously satisfies the algebra
laws, all exact block tests, physical representation and the displayed cell. -/
def FinitePhysicalCountingAlgebra : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine

end ReducibleFlow.Statement
