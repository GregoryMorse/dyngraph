module
public import NetworkCellModels
public import NetworkAlgebraPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem population_subtype_sum_iff {A : Type} [Finite A] (first second : A → Prop)
    (same : ∀ a, first a ↔ second a) (weight : A → Nat) :
    populationSum (fun a : {a : A // first a} => weight a.val) =
      populationSum (fun a : {a : A // second a} => weight a.val) := by
  classical
  letI := Fintype.ofFinite {a : A // first a}
  letI := Fintype.ofFinite {a : A // second a}
  unfold populationSum
  apply Fintype.sum_equiv (Equiv.subtypeEquivRight same)
  intro a
  rfl

theorem generated_closure_total_bridge (exchange : Bool)
    (sets : ElectionSPFiniteNetworkState → Nat) (target : ElectionSPFiniteNetworkState) :
    networkClosureTotal generatedNetworkAlgebra exchange sets target =
      ((electionSPFixedPoleFlagsListing exchange).elements.map (fun flags =>
        ((electionSPGammaFlagAcceptedNativeListing flags target.val).elements.map
          (fun state => sets state.val)).sum)).sum := by
  letI : Finite ElectionSPFiniteNetworkState := network_state_finite generatedNetworkAlgebra
  unfold networkClosureTotal
  rw [listing_sum (electionSPFixedPoleFlagsListing exchange)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro flags _
  have moved := population_subtype_sum_iff
    (fun state : ElectionSPFiniteNetworkState =>
      electionSPFinitePoleClosure flags.val.1 flags.val.2 state = target)
    (fun state => electionOriginalExecutablePoleClosureMap flags.val.1 flags.val.2 state.val = target.val)
    (fun _ => Subtype.ext_iff) sets
  exact moved.trans (listing_sum (electionSPGammaFlagAcceptedNativeListing flags target.val) _)

theorem generated_gamma_cell_bridge (series : ElectionSPNumericSeriesGetter)
    (sets : ElectionSPNumericGammaGetter) (profile : NumericCycleProfile)
    (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    networkGammaCell generatedNetworkAlgebra (numericCycleProfileWeight profile) exchange
      (fun state => series profile exchange state.val) (sets profile exchange) target =
      electionSPNumericGammaFromSetOperator series sets profile exchange target.val := by
  unfold networkGammaCell electionSPNumericGammaFromSetOperator electionSPNumericUnitNativeBase
  rw [generated_closure_total_bridge]
  congr 2
  exact propext (and_congr Iff.rfl Subtype.ext_iff)

theorem generated_series_gate {slots : Nat} (codes : Fin slots → ElectionSPFiniteNetworkState)
    (target : ElectionSPFiniteNetworkState) :
    networkSeriesWord generatedNetworkAlgebra ((List.finRange slots).map codes) = some target ↔
      electionSPNativeSeriesWord ((List.finRange slots).map (fun slot => (codes slot).val)) = some target.val := by
  have bridge := generated_series_word_bridge ((List.finRange slots).map codes)
  simp only [List.map_map, Function.comp_def] at bridge
  have map_eq (value : Option ElectionSPFiniteNetworkState) :
      value = some target ↔ Option.map Subtype.val value = some target.val := by
    cases value with
    | none => simp
    | some state =>
      simp only [Option.map_some, Option.some.injEq]
      exact Subtype.ext_iff
  exact (map_eq _).trans (Iff.of_eq (congrArg (fun value => value = some target.val) bridge))

theorem generated_series_coefficient_bridge (gamma : ElectionSPNumericGammaGetter) {slots : Nat}
    (profiles : Fin slots → NumericCycleProfile) (target : ElectionSPFiniteNetworkState) :
    networkSeriesCoefficient generatedNetworkAlgebra slots
      (fun slot state => gamma (profiles slot) false state) target =
      electionSPNumericSeriesWordCoefficient gamma profiles target.val := by
  letI : Finite ElectionSPFiniteNetworkState := network_state_finite generatedNetworkAlgebra
  unfold networkSeriesCoefficient
  have moved := population_subtype_sum_iff
    (fun codes : Fin slots → ElectionSPFiniteNetworkState =>
      networkSeriesWord generatedNetworkAlgebra ((List.finRange slots).map codes) = some target)
    (fun codes => electionSPNativeSeriesWord
      ((List.finRange slots).map (fun slot => (codes slot).val)) = some target.val)
    (fun codes => generated_series_gate codes target)
    (fun codes => populationProduct (fun slot => gamma (profiles slot) false (codes slot)))
  refine moved.trans ?_
  rw [listing_sum (subtypeListing
    (generalPiListing (finListing slots) (fun _ => electionSPFiniteGeneratedStateListing)) _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  exact listing_product (finListing slots) _

/-- The generic Gamma cell is the actual graph count, with both pole actions
and every generated state. The operand joins retain the native graph proof. -/
theorem generated_gamma_cell_actual (profile : NumericCycleProfile)
    (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    networkGammaCell generatedNetworkAlgebra (numericCycleProfileWeight profile) exchange
      (fun state => electionSPActualNumericSeriesGetter profile exchange state.val)
      (electionSPActualNumericSetGetter profile exchange) target =
      electionSPActualNumericGammaGetter profile exchange target :=
  (generated_gamma_cell_bridge _ _ profile exchange target).trans
    (election_sp_gamma_SET_ENTIRE_BOTH_pole_actual_Gamma_equation profile exchange target).symm

theorem network_pole_parity_bridge (exchange : Bool) (period : Nat) :
    networkPoleParity exchange period = electionSPOrbitPoleParity exchange period := by
  induction period with
  | zero => rfl
  | succ period ih => exact congrArg (fun value => Bool.xor value exchange) ih

theorem generated_parallel_word_bridge (word : List ElectionSPFiniteNetworkState) :
    networkParallelWord generatedNetworkAlgebra word = electionSPFiniteParallelFold id word := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    change electionSPFiniteParallel head (networkParallelWord generatedNetworkAlgebra tail) = _
    rw [ih]; rfl

theorem generated_orbit_weight_bridge (exchange : Bool) (period : Nat)
    (state : ElectionSPFiniteNetworkState) :
    networkOrbitWeight generatedNetworkAlgebra exchange period state =
      electionSPFiniteOrbitWeight exchange period state := by
  change networkParallelWord generatedNetworkAlgebra
    ((List.finRange period).map (fun position =>
      electionSPFinitePoleAction (networkPoleParity exchange position.val) state)) = _
  rw [generated_parallel_word_bridge]
  rw [election_sp_orbit_weight_ENTIRE_fold_map]
  apply congrArg (fun codes => electionSPFiniteParallelFold codes (List.finRange period))
  funext position
  rw [network_pole_parity_bridge]
  rfl

/-- The native length parameter denotes a positive period length+1. No
zero-period orbit is silently identified with a physical one-cycle orbit. -/
theorem generated_return_cell_bridge (exchange : Bool) (length : Nat)
    (weight : ElectionSPFiniteNetworkState → Nat) (target : ElectionSPFiniteNetworkState) :
    networkReturnCell generatedNetworkAlgebra exchange (length+1) weight target =
      ((electionSPStandardReturnNativeStatesListing length exchange target.val).elements.map
        (fun state => weight state.val)).sum := by
  letI : Finite ElectionSPFiniteNetworkState := network_state_finite generatedNetworkAlgebra
  unfold networkReturnCell
  have moved := population_subtype_sum_iff
    (fun state : ElectionSPFiniteNetworkState =>
      networkOrbitWeight generatedNetworkAlgebra exchange (length+1) state = target)
    (fun state => (electionSPFiniteOrbitWeight exchange (length+1) state).val = target.val)
    (fun state => by rw [generated_orbit_weight_bridge]; exact Subtype.ext_iff) weight
  exact moved.trans (listing_sum (electionSPStandardReturnNativeStatesListing length exchange target.val) _)

theorem generated_parallel_convolution_bridge (left right : ElectionSPFiniteNetworkState → Nat)
    (target : ElectionSPFiniteNetworkState) :
    networkParallelConvolution generatedNetworkAlgebra left right target =
      ((electionSPParallelNativePairListing target).elements.map (fun pair =>
        left pair.val.1 * right pair.val.2)).sum := by
  letI : Finite ElectionSPFiniteNetworkState := network_state_finite generatedNetworkAlgebra
  exact listing_sum (electionSPParallelNativePairListing target) _

#print axioms generated_gamma_cell_actual
end ReducibleFlow.Statement
