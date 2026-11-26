module
public import OwnerRMTModels
public import OwnerRecursionPackages
public import NetworkIncidencePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem owner_series_table_old : ownerSeriesEvaluator generatedNetworkAlgebra = networkSeriesEvaluator generatedNetworkAlgebra := by
  funext profile mode state
  exact (owner_series_evaluator_native profile mode state).trans (network_series_evaluator_native profile mode state).symm

theorem owner_gamma_table_old : ownerGammaEvaluator generatedNetworkAlgebra = networkGammaEvaluator generatedNetworkAlgebra := by
  funext profile mode state
  exact (owner_gamma_evaluator_native profile mode state).trans (network_gamma_evaluator_native profile mode state).symm

theorem owner_gamma_table_native : ownerGammaEvaluator generatedNetworkAlgebra = electionSPNumericGammaEvaluator := by
  funext profile mode state
  exact owner_gamma_evaluator_native profile mode state

theorem owner_ordinary_numeric_matrix_bridge (profile : NumericCycleProfile) (joints : Nat) (state : ElectionSPFiniteNetworkState) :
    electionSPOrdinaryNumericJointNativeCoefficient profile joints state.val =
      electionSPNumericOrdinaryHistogramCoefficient electionSPNumericGammaEvaluator profile joints state.val := by
  refine (election_sp_joint_independence_ENTIRE_numeric_owner_SUM_EQUALS_canonical_MULTINOMIAL profile joints state.val).trans ?_
  rw [←election_rmt_histogram_ENTIRE_Gamma_callback_IS_unfuelled_evaluator]
  exact election_sp_numeric_series_ENTIRE_actual_ordinary_histogram_IS_numeric profile joints state.val

theorem owner_reflected_numeric_matrix_bridge (profile : NumericCycleProfile) (slots : Nat) (state : ElectionSPFiniteNetworkState) :
    electionSPCanonicalReflectedSeriesNativeCoefficient profile slots state.val =
      electionSPNumericReflectedHistogramCoefficient electionSPNumericGammaEvaluator profile slots state.val := by
  refine (election_sp_histogram_conjugacy_ENTIRE_canonical_GRAPH_native_coefficient_IS_histogram profile slots state.val).trans
    ((election_sp_literal_return_ENTIRE_canonical_histogram_native_IS_single_RETURN_PRODUCT profile slots state.val).trans
      ((election_sp_matrix_columns_ENTIRE_canonical_return_coefficient_IS_literal_matrix profile slots state.val).trans ?_))
  rw [←election_rmt_histogram_ENTIRE_Gamma_callback_IS_unfuelled_evaluator]
  exact election_sp_numeric_series_ENTIRE_actual_reflected_histogram_IS_numeric profile slots state.val

theorem owner_open_degree_native (profile : NumericCycleProfile) (exchange : Bool) (degree : Nat) (state : ElectionSPFiniteNetworkState) :
    ownerOpenDegree generatedNetworkAlgebra profile exchange degree state =
      electionRMTOpenDegreeNumericProfileCount profile exchange degree state.val := by
  unfold ownerOpenDegree
  rw [owner_gamma_table_native]
  cases exchange <;> unfold ownerJointOrders electionRMTOpenDegreeNumericProfileCount electionRMTOpenGammaDegreeNumericHistogram
  · simp only [Bool.false_eq_true, ite_false, List.map_map, Function.comp_def]
    unfold electionRMTOpenOrdinaryDegreeNumericHistogram
    apply congrArg List.sum
    apply List.map_congr_left
    intro order _
    split
    · rw [owner_joint_ordinary_native, owner_ordinary_numeric_matrix_bridge]
    · rfl
  · simp only [ite_true, List.map_map, Function.comp_def]
    unfold electionRMTOpenReversingDegreeNumericHistogram
    apply congrArg List.sum
    apply List.map_congr_left
    intro order _
    split
    · rw [owner_joint_reflected_native, owner_reflected_numeric_matrix_bridge]
    · rfl

theorem owner_open_degree_old : ownerOpenDegree generatedNetworkAlgebra = networkOpenDegree generatedNetworkAlgebra := by
  funext profile mode degree state
  exact (owner_open_degree_native profile mode degree state).trans (network_open_degree_native profile mode degree state).symm

#print axioms owner_open_degree_old
end ReducibleFlow.Statement
