module
public import ClosedFanEvaluation
public import GroupedProtectedMass

/-! Full two-protected-root mass evaluation: closed weighted terminal fans
and closed grouped assemblies, followed by strictly smaller quotient queries. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

/-- Two protected coordinates and all ordinary mass positions, using the
primitive option eliminator rather than an implementation-specific matcher. -/
def twoHeaderMassCoordinates (first second : Nat) (weights : List Nat) : Option (Option (Fin weights.length)) → Nat :=
  Option.rec first (fun rest => Option.rec second (fun i => weights[i.val]'i.isLt) rest)

theorem two_header_mass_coordinates_native first second weights :
    twoHeaderMassCoordinates first second weights=twoMarkMass first second (fun i => weights[i.val]'i.isLt) := by
  funext coordinate
  cases coordinate with
  | none => rfl
  | some inner => cases inner <;> rfl

/-- Every predecessor in the ORIGINAL two-root terminal population is
computed by the closed physical-size fan iteration. -/
def closedTwoHeaderTerminal (first second : Nat) (weights : List Nat) : Nat :=
  closedFanTotal (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none)

theorem closed_two_header_terminal_native first second weights :
    closedTwoHeaderTerminal first second weights=listTerminalMassCompiler first second weights := by
  rw [closedTwoHeaderTerminal,closed_fan_total_exact,list_terminal_mass_compiler_exact]
  unfold listTwoRootTerminalMass
  rw [terminal_mass_bridge,two_header_mass_coordinates_native]

def closedTwoHeaderFuel : Nat → Nat → Nat → List Nat → Int
  | 0, _, _, _ => 0
  | fuel+1, first, second, weights =>
    (closedTwoHeaderTerminal first second weights : Int) +
      groupedTwoProtectedAssembly first second weights (fun left right state =>
        if state.length<weights.length then
          (-1 : Int)^((2+weights.length)-(2+state.length)+1)*closedTwoHeaderFuel fuel left right state else 0)

/-- Ordinary-length+1 includes the root-only terminal seed. -/
def closedTwoHeaderMass (first second : Nat) (weights : List Nat) : Nat :=
  (closedTwoHeaderFuel (weights.length+1) first second weights).toNat

theorem closed_two_header_fuel_native fuel first second weights :
    closedTwoHeaderFuel fuel first second weights=compactTwoHeaderMassFuel fuel first second weights := by
  induction fuel generalizing first second weights with
  | zero => rfl
  | succ fuel ih =>
    rw [closedTwoHeaderFuel,compactTwoHeaderMassFuel,closed_two_header_terminal_native,
      grouped_two_protected_assembly_table]
    simp only [ih,AlternatingSign]

theorem closed_two_header_mass_native first second weights :
    closedTwoHeaderMass first second weights=compactTwoHeaderMass first second weights := by
  simp only [closedTwoHeaderMass,compactTwoHeaderMass,closed_two_header_fuel_native]

theorem closed_two_header_graph_count first second weights :
    closedTwoHeaderMass first second weights=
      twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none) := by
  rw [closed_two_header_mass_native,compact_two_header_mass_exact]
  unfold listTwoHeaderMass
  rw [two_root_mass_bridge,two_header_mass_coordinates_native]

/-- Canonical root order and sorted ordinary masses; no state is lost. -/
def closedCanonicalTwoHeaderMass (first second : Nat) (weights : List Nat) : Nat :=
  if first≤second then closedTwoHeaderMass first second (sortedMassList weights)
  else closedTwoHeaderMass second first (sortedMassList weights)

theorem closed_canonical_two_header_native first second weights :
    closedCanonicalTwoHeaderMass first second weights=compactCanonicalTwoHeaderMass first second weights := by
  simp only [closedCanonicalTwoHeaderMass,compactCanonicalTwoHeaderMass,closed_two_header_mass_native]

structure ClosedTwoHeaderSpecification : Prop where
  terminal : ClosedFanSpecification
  protectedRootOnly : ∀ root total,groupedProtectedMassKernel root [] total=if total=root then 1 else 0
  fuel : ∀ fuel first second weights,weights.length+1≤fuel →
    closedTwoHeaderFuel fuel first second weights=
      (twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none) : Int)
  count : ∀ first second weights,closedTwoHeaderMass first second weights=
    twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none)
  allLabels : ∀ (V : Type) [Finite V] (mass : V → Nat) (a b : V),a≠b →
    closedCanonicalTwoHeaderMass (mass a) (mass b)
      ((ordinaryTwoMarkListing (ordinaryListing V) a b).elements.map (fun v => mass v.val))=
      twoRootMass (fun v => 2^(mass v)-1) a b
  nonnegative : ∀ fuel first second weights,weights.length+1≤fuel → 0≤closedTwoHeaderFuel fuel first second weights
  secondMoment : ∀ n,2≤n → closedCanonicalTwoHeaderMass 1 1 (List.replicate (n-2) 1)=moment n 2

theorem closed_two_header_package : ClosedTwoHeaderSpecification := by
  constructor
  · exact closed_fan_package
  · exact grouped_protected_kernel_root_only
  · intro fuel first second weights enough
    rw [closed_two_header_fuel_native,compact_two_header_mass_fuel_exact fuel first second weights enough]
    unfold listTwoHeaderMass
    rw [two_root_mass_bridge,two_header_mass_coordinates_native]
  · exact closed_two_header_graph_count
  · intro V finite mass a b different
    rw [closed_canonical_two_header_native,compact_canonical_two_header_mass_exact]
    have original := arbitrary_two_header_canonical_state (ordinaryListing V) mass a b different
    rw [two_root_mass_bridge] at original
    exact original.symm
  · intro fuel first second weights enough
    rw [closed_two_header_fuel_native]
    exact compact_two_header_mass_fuel_nonnegative fuel first second weights enough
  · intro n size
    rw [closed_canonical_two_header_native,moment_eq_native]
    exact compact_second_root_moment_exact n size

end ReducibleFlow.Statement
