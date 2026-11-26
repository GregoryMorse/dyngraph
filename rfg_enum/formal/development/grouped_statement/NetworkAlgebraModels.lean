module
public import NetworkRecognitionModels

/-! The finite constructor algebra used by a counting compiler. Its data
are finite transitions, not a function returning counts at arbitrary orders.
The native MSO encoding belongs in the proof witness, not in this interface. -/
@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Laws needed to combine unordered parallel families and ordered series
words under either pole action. Reachability excludes unconstrained junk
states. Neither an eleven-state bound nor a counting algorithm is assumed. -/
structure NetworkAlgebraLaws (machine : NetworkRecognizer) : Prop where
  reachable : ∀ state, ∃ expression, machine.evaluate expression = state
  parallel_comm : ∀ a b, machine.parallel a b = machine.parallel b a
  parallel_assoc : ∀ a b c,
    machine.parallel (machine.parallel a b) c = machine.parallel a (machine.parallel b c)
  parallel_unit_left : ∀ a, machine.parallel machine.unit a = a
  parallel_unit_right : ∀ a, machine.parallel a machine.unit = a
  series_assoc : ∀ a b c,
    machine.series (machine.series a b) c = machine.series a (machine.series b c)
  exchange_involution : ∀ a, machine.exchange (machine.exchange a) = a
  exchange_parallel : ∀ a b, machine.exchange (machine.parallel a b) =
    machine.parallel (machine.exchange a) (machine.exchange b)
  exchange_series : ∀ a b, machine.exchange (machine.series a b) =
    machine.series (machine.exchange b) (machine.exchange a)

/-- The interpretation is the literal two-pole graph, with the complete
proper-block condition, at every expression size. All four pole-closure
tests are included, not merely acceptance of the unmodified expression. -/
structure NetworkAlgebraSemantics (machine : NetworkRecognizer) : Prop where
  accept : ∀ expression, machine.accept (machine.evaluate expression) = true ↔
    ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression)
  closures : ∀ expression forward backward,
    machine.accept (machine.add forward backward (machine.evaluate expression)) = true ↔
      ElectionOriginalProperBlockCondition
        (electionSPNetworkGraph (.add forward backward expression))

/-- There is one finite, effective, reachable constructor algebra for all
orders, satisfying the exact physical block tests and exchange laws.
This is an algebraic foundation for counting; no counting complexity or
completed cycle-index compiler is claimed by this existence statement alone. -/
def FiniteCountingAlgebra : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine

/-- A nonempty ordered product. Empty series words have no state: treating
them as UNIT would incorrectly remove the extra articulation vertex. -/
def networkSeriesWord (machine : NetworkRecognizer) : List machine.State → Option machine.State
  | [] => none
  | first :: rest => some (rest.foldl machine.series first)

/-- Unordered parallel products use the actual empty UNIT. Their order
independence follows from the algebra laws, rather than a sorting convention. -/
def networkParallelWord (machine : NetworkRecognizer) (word : List machine.State) : machine.State :=
  word.foldr machine.parallel machine.unit

end ReducibleFlow.Statement
