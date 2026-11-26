module
public import GroupedMassKernel

/-! Closed inverse-mass evaluation through grouped K_B coefficients.
The assembly continuation is explicit and every recursive header query has
strictly fewer quotient vertices. No graph-mass lookup is an input. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

/-- Selected and remaining mass WORDS, with their exact shared binomial
multiplicity. Counter subtraction keeps every remaining occurrence. -/
def groupedMassPairEvaluation (weights : List Nat) (value : List Nat → List Nat → Int) : Int :=
  populationSum (fun counts : GroupedMassChoice weights =>
    let selected := sortedMassList (groupedMassExpansion weights counts)
    groupedMassMultiplicity weights counts*value selected (compactMassRemainder weights selected))

theorem grouped_mass_pair_native weights value :
    groupedMassPairEvaluation weights value=
      ((compactMassSubsetPairs weights).map (fun choice =>
        (choice.snd.snd : Int)*value choice.fst choice.snd.fst)).sum := by
  unfold groupedMassPairEvaluation compactMassSubsetPairs
  rw [List.map_map]
  exact grouped_mass_choice_evaluation weights
    (fun selected => value (sortedMassList selected) (compactMassRemainder weights (sortedMassList selected)))

/-- Anchored unordered assembly, evaluated against an arbitrary observation.
Fuel zero has just the empty assembly; a successor removes the anchor block. -/
def groupedMassAssemblyFuel : Nat → List Nat → (List Nat → Int) → Int
  | 0, [], value => value []
  | 0, _::_, _ => 0
  | _+1, [], value => value []
  | fuel+1, head::tail, value =>
    groupedMassPairEvaluation tail (fun retained remainder =>
      ((List.finRange (head+retained.sum+1)).map (fun total =>
        groupedMassKernel (sortedMassList (head::retained)) total.val *
          groupedMassAssemblyFuel fuel remainder (fun state => value (sortedMassList (total.val::state))))).sum)

theorem grouped_mass_assembly_fuel_native (fuel : Nat) (weights : List Nat) (value : List Nat → Int) :
    groupedMassAssemblyFuel fuel weights value=
      ((compactMassAssembliesFuel fuel weights).map (fun term => term.snd*value term.fst)).sum := by
  induction fuel generalizing weights value with
  | zero => cases weights <;> simp [groupedMassAssemblyFuel,compactMassAssembliesFuel]
  | succ fuel ih =>
    cases weights with
    | nil => simp [groupedMassAssemblyFuel,compact_mass_assemblies_fuel_empty]
    | cons head tail =>
      rw [groupedMassAssemblyFuel,grouped_mass_pair_native,raw_counter_assembly_evaluation]
      simp only [grouped_mass_kernel_native,ih]

/-- Full anchored assembly at its sufficient finite bound. -/
def groupedMassAssembly (weights : List Nat) (value : List Nat → Int) : Int :=
  groupedMassAssemblyFuel weights.length weights value

theorem grouped_mass_assembly_table (weights : List Nat) (value : List Nat → Int) :
    groupedMassAssembly weights value=
      ((compactMassAssemblies weights).map (fun term => term.snd*value term.fst)).sum :=
  grouped_mass_assembly_fuel_native weights.length weights value

theorem grouped_mass_assembly_exact weights value :
    groupedMassAssembly weights value=listMassAssemblySum weights value :=
  (grouped_mass_assembly_table weights value).trans (executable_mass_assemblies_exact weights value)

/-- Signed Hamilton-cycle term, including every original input capacity. -/
def groupedMassCycle (weights : List Nat) : Int :=
  (-1 : Int)^(weights.length+1)*
    ((weights.length-1).factorial*(weights.map (fun w => 2^w-1)).prod : Nat)

theorem grouped_mass_cycle_native weights : groupedMassCycle weights=executableMassCycleTerm weights := by
  simp only [groupedMassCycle,executableMassCycleTerm,native_factorial_eq,AlternatingSign]

/-- Closed finite header recurrence. Every nonterminal assembly query is
guarded by strict decrease of the quotient-word length. -/
def groupedHeaderMassFuel : Nat → List Nat → Int
  | 0, _ => 0
  | _+1, [] => 0
  | _+1, [_] => 1
  | fuel+1, first::second::rest =>
    let weights := first::second::rest
    groupedMassCycle weights + groupedMassAssembly weights (fun state =>
      if state.length<weights.length then
        (-1 : Int)^(weights.length-state.length+1)*groupedHeaderMassFuel fuel state else 0)

/-- Full census at the sufficient physical input length. -/
def groupedHeaderMass (weights : List Nat) : Nat :=
  (groupedHeaderMassFuel weights.length weights).toNat

theorem grouped_header_mass_fuel_native fuel weights :
    groupedHeaderMassFuel fuel weights=compactHeaderMassFuel fuel weights := by
  induction fuel generalizing weights with
  | zero => rfl
  | succ fuel ih =>
    cases weights with
    | nil => rfl
    | cons first tail =>
      cases tail with
      | nil => rfl
      | cons second rest =>
        simp only [groupedHeaderMassFuel,compactHeaderMassFuel,grouped_mass_cycle_native,
          grouped_mass_assembly_table,ih,AlternatingSign]

theorem grouped_header_mass_native weights : groupedHeaderMass weights=compactHeaderMass weights := by
  simp only [groupedHeaderMass,compactHeaderMass,grouped_header_mass_fuel_native]

theorem grouped_header_mass_graph_count weights :
    groupedHeaderMass weights=
      headerMass (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1) := by
  rw [grouped_header_mass_native,executable_header_mass_exact]
  exact header_mass_bridge (finListing weights.length) _

structure GroupedMassEvaluationSpecification : Prop where
  kernel : GroupedMassKernelSpecification
  fuel : ∀ fuel weights,weights.length≤fuel → groupedHeaderMassFuel fuel weights=
    (headerMass (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1) : Int)
  count : ∀ weights,groupedHeaderMass weights=
    headerMass (fun i : Fin weights.length => 2^(weights[i.val]'i.isLt)-1)
  nonnegative : ∀ fuel weights,weights.length≤fuel → 0≤groupedHeaderMassFuel fuel weights
  unit : ∀ n,groupedHeaderMass (List.replicate n 1)=somewhere n

theorem grouped_mass_evaluation_package : GroupedMassEvaluationSpecification := by
  constructor
  · exact grouped_mass_kernel_package
  · intro fuel weights enough
    rw [grouped_header_mass_fuel_native,compact_header_mass_fuel_exact fuel weights enough]
    exact congrArg Int.ofNat (header_mass_bridge (finListing weights.length) _)
  · exact grouped_header_mass_graph_count
  · intro fuel weights enough
    rw [grouped_header_mass_fuel_native]
    exact executable_header_mass_nonnegative fuel weights enough
  · intro n
    rw [grouped_header_mass_native,executable_unit_header_count,← somewhere_eq_native]

end ReducibleFlow.Statement
