module
public import GeometryModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Support theorems on the actual directed graph, with maximal vertex-
biconnected blocks and the usual disjoint connected branch-set K4 model. -/
structure SupportSpecification : Prop where
  blocks : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    ((∀ r, T1T2Collapse E r) ↔ ∀ B, MaximalBiconnectedBlock E B →
      ∀ r, T1T2Collapse (inducedRelation E B) r)
  minor : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ r, T1T2Collapse E r) → NoK4Minor (UndirectedSupport E)
  induced : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ r, T1T2Collapse E r) → ∀ S,
      NoK4Minor (UndirectedSupport (inducedRelation E S))

/-- A finite transition machine, not a graph-count oracle. The complete
state listing and decidable equality are data; all six expression constructors
are evaluated by the structural recursion below. No small-state bound is
asserted by the unconditional existence theorem. -/
structure NetworkRecognizer where
  State : Type
  states : FiniteListing State
  equality : DecidableEq State
  unit : State
  edge : Fin 3 → State
  series : State → State → State
  parallel : State → State → State
  add : Bool → Bool → State → State
  exchange : State → State
  accept : State → Bool

/-- Structural evaluation of a two-pole expression. Its graph is the literal
series/parallel/pole-closure graph, not a free semantic interpretation. -/
def NetworkRecognizer.evaluate (machine : NetworkRecognizer) :
    ElectionSPNetworkExpression → machine.State
  | .unit => machine.unit
  | .edge state => machine.edge state
  | .series first second => machine.series (machine.evaluate first) (machine.evaluate second)
  | .parallel first second => machine.parallel (machine.evaluate first) (machine.evaluate second)
  | .add forward backward body => machine.add forward backward (machine.evaluate body)
  | .exchange body => machine.exchange (machine.evaluate body)

/-- Recognition of the actual loopless, strongly connected, robust-support,
all-root-reducible proper block at every expression size. The existence of
this finite machine is separate from its counting cycle-index producer. -/
def NetworkRecognition : Prop := ∃ machine : NetworkRecognizer,
  ∀ expression : ElectionSPNetworkExpression,
    machine.accept (machine.evaluate expression) = true ↔
      ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression)

end ReducibleFlow.Statement
