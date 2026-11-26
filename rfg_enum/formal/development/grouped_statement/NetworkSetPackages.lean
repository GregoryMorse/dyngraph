module
public import NetworkSetModels
public import NetworkSeriesPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem generated_standard_return_bridge (series : ElectionSPNumericSeriesGetter) {slots : Nat}
    (length : Nat) (sizes : Fin (slots+1) → Nat) (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    networkStandardReturn generatedNetworkAlgebra (fun profile mode state => series profile mode state.val)
      length sizes exchange target = electionSPNumericStandardReturnWeight series length sizes exchange target.val := by
  unfold networkStandardReturn
  rw [network_pole_parity_bridge]
  exact generated_return_cell_bridge exchange length _ target

theorem generated_period_kernel_bridge (series : ElectionSPNumericSeriesGetter) {V : Type}
    (vertices : FiniteListing V) (action : LabelIso V V) (anchor : V)
    (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    networkPeriodKernel generatedNetworkAlgebra (fun profile mode state => series profile mode state.val)
      vertices action anchor exchange target =
      electionSPNumericTransitivePeriodKernel series vertices action anchor exchange target := by
  classical
  unfold networkPeriodKernel electionSPNumericTransitivePeriodKernel
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  split
  · exact congrArg (fun count => (length.val+1)^(electionSPPhysicalCycleCensus vertices action anchor).fst * count)
      (generated_standard_return_bridge series length.val _ exchange target)
  · rfl

theorem generated_set_operator_bridge (series : ElectionSPNumericSeriesGetter) (sets : ElectionSPNumericGammaGetter)
    (profile : NumericCycleProfile) (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    networkSetOperator generatedNetworkAlgebra (fun next mode state => series next mode state.val) sets
      profile exchange target = electionSPNumericSetOperator series sets profile exchange target := by
  classical
  unfold networkSetOperator electionSPNumericSetOperator
  split
  · dsimp only [generatedNetworkAlgebra]
    split_ifs <;> first | contradiction | rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have left : (fun state => networkPeriodKernel generatedNetworkAlgebra
          (fun next mode code => series next mode code.val)
          (subtypeListing (numericCycleProfileVertexListing profile) selected.val.val)
          (invariantSubsetPermutation (numericCycleProfilePermutation profile) selected.val)
          ⟨electionSPNumericNonemptyProfileAnchor profile _,selected.property⟩ exchange state) =
        (fun state => electionSPNumericTransitivePeriodKernel series
          (subtypeListing (numericCycleProfileVertexListing profile) selected.val.val)
          (invariantSubsetPermutation (numericCycleProfilePermutation profile) selected.val)
          ⟨electionSPNumericNonemptyProfileAnchor profile _,selected.property⟩ exchange state) := by
      funext state
      exact generated_period_kernel_bridge series _ _ _ exchange state
    rw [left, generated_parallel_convolution_bridge]

theorem generated_guarded_set_bridge (profile : NumericCycleProfile)
    (series : ElectionSPBoundedSeriesLookup (numericCycleProfileWeight profile))
    (sets : ElectionSPStrictSetLookup (numericCycleProfileWeight profile))
    (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    networkGuardedSet generatedNetworkAlgebra profile
      (fun next bounded mode state => series next bounded mode state.val) sets exchange target =
      electionSPNumericGuardedSetOperator profile series sets exchange target := by
  unfold networkGuardedSet electionSPNumericGuardedSetOperator
  have bounded : networkExtendBounded generatedNetworkAlgebra (numericCycleProfileWeight profile)
      (fun next proof mode state => series next proof mode state.val) =
      (fun next mode state =>
        electionSPExtendBoundedSeriesLookup (numericCycleProfileWeight profile) series next mode state.val) := by
    funext next mode state
    unfold networkExtendBounded electionSPExtendBoundedSeriesLookup
    split_ifs <;> first | contradiction | rfl
  have strict : networkExtendStrict generatedNetworkAlgebra (numericCycleProfileWeight profile) sets =
      electionSPExtendStrictSetLookup (numericCycleProfileWeight profile) sets := by
    funext next mode state
    unfold networkExtendStrict electionSPExtendStrictSetLookup
    split_ifs <;> first | contradiction | rfl
  rw [bounded, strict]
  exact generated_set_operator_bridge
    (electionSPExtendBoundedSeriesLookup (numericCycleProfileWeight profile) series)
    (electionSPExtendStrictSetLookup (numericCycleProfileWeight profile) sets) profile exchange target

#print axioms generated_guarded_set_bridge
end ReducibleFlow.Statement
