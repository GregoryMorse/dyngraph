module
public import RecurrenceCorePackages
public import LinkedProducerBindings

/-! Total, independent meanings for the three weighted numerical outputs.
The explicit inverse-contraction and fan recurrences remain principal;
the concrete programs and their exact fuel laws remain in verified support. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def HeaderMassOutput (candidate : List Nat → Nat) : Prop :=
  ∀ weights, candidate weights =
    headerMass (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1)

theorem header_mass_output_native : HeaderMassOutput groupedHeaderMass :=
  grouped_header_mass_graph_count

theorem header_mass_output_unique (candidate : List Nat → Nat)
    (specified : HeaderMassOutput candidate) : candidate = groupedHeaderMass := by
  funext weights
  exact (specified weights).trans (grouped_header_mass_graph_count weights).symm

def TwoRootMassOutput (candidate : Nat → Nat → List Nat → Nat) : Prop :=
  ∀ first second weights, candidate first second weights =
    twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none)

theorem two_root_mass_output_native : TwoRootMassOutput closedTwoHeaderMass :=
  closed_two_header_graph_count

theorem two_root_mass_output_unique (candidate : Nat → Nat → List Nat → Nat)
    (specified : TwoRootMassOutput candidate) : candidate = closedTwoHeaderMass := by
  funext first second weights
  exact (specified first second weights).trans (closed_two_header_graph_count first second weights).symm

abbrev FanTotalOutputValue := {V : Type} → [Finite V] → (V → Nat) → V → V → Nat

def FanTotalOutput (candidate : FanTotalOutputValue) : Prop :=
  ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    candidate capacity a b = terminalMass capacity a b

theorem fan_total_output_native : FanTotalOutput (@closedFanTotal) := by
  intro V finite capacity a b
  exact closed_fan_total_exact capacity a b

theorem fan_total_output_unique (candidate : FanTotalOutputValue)
    (specified : FanTotalOutput candidate) : @candidate = @closedFanTotal := by
  funext V finite capacity a b
  exact (specified V capacity a b).trans (closed_fan_total_exact capacity a b).symm

end ReducibleFlow.Statement
