module
public import NetworkIncidenceModels
public import NetworkMarkedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem network_open_degree_native (profile : NumericCycleProfile) (exchange : Bool)
    (degree : Nat) (state : ElectionSPFiniteNetworkState) :
    networkOpenDegree generatedNetworkAlgebra profile exchange degree state =
      electionRMTOpenDegreeNumericProfileCount profile exchange degree state.val := by
  cases exchange <;> unfold networkOpenDegree electionRMTOpenDegreeNumericProfileCount
      electionRMTOpenGammaDegreeNumericHistogram
  · simp only [Bool.false_eq_true, ite_false]
    unfold electionRMTOpenOrdinaryDegreeNumericHistogram
    apply congrArg List.sum
    apply List.map_congr_left
    intro order _
    split
    · rw [network_gamma_table_native, generated_ordinary_coefficient_bridge]
    · rfl
  · simp only [ite_true]
    unfold electionRMTOpenReversingDegreeNumericHistogram
    apply congrArg List.sum
    apply List.map_congr_left
    intro order _
    split
    · rw [network_gamma_table_native, generated_reflected_coefficient_bridge]
    · rfl

theorem network_list_sum_zero {A : Type} (items : List A) (weight : A → Nat)
    (zero : ∀ item, weight item = 0) : (items.map weight).sum = 0 := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, List.sum_cons, zero head, ih, Nat.zero_add]

theorem network_raw_series_generated (word : List ElectionSPFiniteNetworkState)
    (state : ElectionOriginalBlockFiniteState)
    (output : electionSPNativeSeriesWord (word.map Subtype.val) = some state) : ElectionSPGeneratedState state := by
  have bridge := generated_series_word_bridge word
  rw [output] at bridge
  cases result : networkSeriesWord generatedNetworkAlgebra word with
  | none => rw [result] at bridge; cases bridge
  | some code =>
    rw [result] at bridge
    have same : code.val = state := Option.some.inj bridge
    exact same ▸ code.property

theorem network_raw_word_coefficient_zero (gamma : ElectionSPNumericGammaGetter) {slots : Nat}
    (profiles : Fin slots → NumericCycleProfile) (state : ElectionOriginalBlockFiniteState)
    (absent : ¬ElectionSPGeneratedState state) : electionSPNumericSeriesWordCoefficient gamma profiles state = 0 := by
  have empty : (subtypeListing (generalPiListing (finListing slots) (fun _ => electionSPFiniteGeneratedStateListing))
      (fun codes => electionSPNativeSeriesWord ((List.finRange slots).map (fun slot => (codes slot).val)) = some state)).elements = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro codes _
    apply absent
    apply network_raw_series_generated ((List.finRange slots).map codes.val) state
    simpa only [List.map_map, Function.comp_def] using codes.property
  unfold electionSPNumericSeriesWordCoefficient
  rw [empty]
  rfl

theorem network_raw_ordinary_zero (gamma : ElectionSPNumericGammaGetter) (profile : NumericCycleProfile)
    (joints : Nat) (state : ElectionOriginalBlockFiniteState) (absent : ¬ElectionSPGeneratedState state) :
    electionSPNumericOrdinaryHistogramCoefficient gamma profile joints state = 0 := by
  unfold electionSPNumericOrdinaryHistogramCoefficient
  apply network_list_sum_zero
  intro matrix
  split
  · rw [network_raw_word_coefficient_zero gamma _ state absent, Nat.mul_zero]
  · exact Nat.mul_zero _

theorem network_raw_reflected_zero (gamma : ElectionSPNumericGammaGetter) (profile : NumericCycleProfile)
    (slots : Nat) (state : ElectionOriginalBlockFiniteState) (absent : ¬ElectionSPGeneratedState state) :
    electionSPNumericReflectedHistogramCoefficient gamma profile slots state = 0 := by
  have empty : (electionSPReflectedOwnerReturnNativeCodesListing slots state).elements = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro codes _
    apply absent
    apply network_raw_series_generated (networkReflectedWord generatedNetworkAlgebra slots codes.val) state
    rw [generated_reflected_word_bridge]
    exact codes.property
  unfold electionSPNumericReflectedHistogramCoefficient
  apply network_list_sum_zero
  intro matrix
  rw [empty]
  exact Nat.mul_zero _

theorem network_raw_open_zero (profile : NumericCycleProfile) (exchange : Bool)
    (degree : Nat) (state : ElectionOriginalBlockFiniteState) (absent : ¬ElectionSPGeneratedState state) :
    electionRMTOpenDegreeNumericProfileCount profile exchange degree state = 0 := by
  cases exchange <;> unfold electionRMTOpenDegreeNumericProfileCount electionRMTOpenGammaDegreeNumericHistogram
  · unfold electionRMTOpenOrdinaryDegreeNumericHistogram
    apply network_list_sum_zero
    intro order
    split
    · rw [network_raw_ordinary_zero _ _ _ state absent, Nat.mul_zero]
    · rfl
  · unfold electionRMTOpenReversingDegreeNumericHistogram
    apply network_list_sum_zero
    intro order
    split
    · rw [network_raw_reflected_zero _ _ _ state absent, Nat.mul_zero]
    · rfl

#print axioms network_raw_open_zero
end ReducibleFlow.Statement
