module
public import NetworkAlgebraModels
public import PopulationSums

/-! Generic numeric cells over a finite constructor algebra. The arguments
called weights are operands of the displayed sums, not fields supplied by
the finite machine. A complete compiler must still close their recursion. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The complete state listing certifies a finite population. -/
theorem network_state_finite (machine : NetworkRecognizer) : Finite machine.State := by
  classical
  letI : Fintype machine.State := Fintype.ofList machine.states.elements machine.states.complete
  infer_instance

/-- Sum once over every pole flag fixed by the given pole action, then
over every state whose actual pole closure has the requested output. -/
def networkClosureTotal (machine : NetworkRecognizer) (exchange : Bool)
    (sets : machine.State → Nat) (target : machine.State) : Nat :=
  letI := network_state_finite machine
  populationSum (fun flags : ElectionSPFixedPoleFlags exchange => populationSum
    (fun state : {state : machine.State // machine.add flags.val.1 flags.val.2 state = target} =>
      sets state.val))

/-- The disjoint S and UNIT correction after closing the real pole flags.
Natural subtraction is literal; its graph interpretation is a proved
equation, not an assumed positivity condition. -/
def networkGammaCell (machine : NetworkRecognizer) (mass : Nat) (exchange : Bool)
    (series sets : machine.State → Nat) (target : machine.State) : Nat := by
  classical
  exact networkClosureTotal machine exchange sets target - series target -
    (if mass = 0 ∧ machine.unit = target then 1 else 0)

/-- A full ordered series coefficient. All state assignments are retained,
and the state gate is the real associative constructor product. The empty
word has no output. Every input weight is multiplied exactly once. -/
def networkSeriesCoefficient (machine : NetworkRecognizer) (slots : Nat)
    (weight : Fin slots → machine.State → Nat) (target : machine.State) : Nat :=
  letI := network_state_finite machine
  populationSum (fun codes : {codes : Fin slots → machine.State //
      networkSeriesWord machine ((List.finRange slots).map codes) = some target} =>
    populationProduct (fun slot => weight slot (codes.val slot)))

/-- Pole exchange accumulated through a cycle of the given length. -/
def networkPoleParity (exchange : Bool) : Nat → Bool
  | 0 => false
  | length+1 => Bool.xor (networkPoleParity exchange length) exchange

/-- The complete state contributed by an orbit of parallel branches.
Each position carries the accumulated pole action, including period zero. -/
def networkOrbitWeight (machine : NetworkRecognizer) (exchange : Bool)
    (period : Nat) (state : machine.State) : machine.State :=
  networkParallelWord machine ((List.finRange period).map (fun position =>
    if networkPoleParity exchange position.val then machine.exchange state else state))

/-- Sum over every state with the required whole-orbit output. Fixedness of
physical returned objects remains in the input weight, never state equality. -/
def networkReturnCell (machine : NetworkRecognizer) (exchange : Bool)
    (period : Nat) (weight : machine.State → Nat) (target : machine.State) : Nat :=
  letI := network_state_finite machine
  populationSum (fun state : {state : machine.State //
      networkOrbitWeight machine exchange period state = target} => weight state.val)

/-- A full parallel convolution, not a selected pair or single witness. -/
def networkParallelConvolution (machine : NetworkRecognizer)
    (left right : machine.State → Nat) (target : machine.State) : Nat :=
  letI := network_state_finite machine
  populationSum (fun pair : {pair : machine.State × machine.State //
      machine.parallel pair.1 pair.2 = target} => left pair.val.1 * right pair.val.2)

end ReducibleFlow.Statement
