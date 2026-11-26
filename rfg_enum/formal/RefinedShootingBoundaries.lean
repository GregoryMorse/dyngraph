module
public import RefinedDAGArithmetic

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem coverage_lift_no_sources_required (r m : Nat) (positive : 0 < m) : CoverageLiftNumber 0 r m = 0 := by
  unfold CoverageLiftNumber BipartiteCoverageNumber
  apply cardinality_empty
  intro edges
  obtain ⟨row, _⟩ := edges.val.property (.inr (⟨0, positive⟩ : Fin m)) True.intro
  exact Fin.elim0 row

theorem coverage_lift_no_targets_sources (p : Nat) (positive : 0 < p) : CoverageLiftNumber p 0 0 = 0 := by
  unfold CoverageLiftNumber BipartiteCoverageNumber
  apply cardinality_empty
  intro edges
  obtain ⟨target, _⟩ := edges.property (⟨0, positive⟩ : Fin p) ((finListing p).complete _)
  cases target with
  | inl impossible => exact Fin.elim0 impossible
  | inr impossible => exact Fin.elim0 impossible

theorem coverage_lift_empty_all : CoverageLiftNumber 0 0 0 = 1 := by
  have actual := onto_mandatory_free_targets_formula 0 0 0
  rw [int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero] at actual
  change (CoverageLiftNumber 0 0 0 : Int) = 1 at actual
  omega

theorem dag_positive_remainder_all_isolated_term (t m l : Nat) (positive : 0 < t) :
    (DAGSourceSinkNumber t m l : Int) * (CoverageLiftNumber 0 (t - m) m : Int) = 0 := by
  by_cases noSource : m = 0
  · rw [noSource, dag_source_sink_number_no_sources t l positive, Int.natCast_zero, Int.zero_mul]
  · rw [coverage_lift_no_sources_required (t - m) m (by omega), Int.natCast_zero, Int.mul_zero]

theorem dag_empty_remainder_nonisolated_term (k i m l : Nat) (nonisolated : i < k) :
    (DAGSourceSinkNumber 0 m l : Int) * (CoverageLiftNumber (k - i) (0 - m) m : Int) = 0 := by
  by_cases empty : m = 0 ∧ l = 0
  · rw [empty.1, empty.2, dag_source_sink_number_zero, if_pos ⟨rfl, rfl⟩,
      coverage_lift_no_targets_sources (k - i) (by omega), Int.natCast_zero, Int.mul_zero]
  · rw [dag_source_sink_number_zero, if_neg empty, Int.natCast_zero, Int.zero_mul]

end ReducibleFlow.Formal

