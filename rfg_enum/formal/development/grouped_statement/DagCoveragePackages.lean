module
public import DagCoverageModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators
open Classical

theorem selection_cardinality {V : Type} (vertices : FiniteListing V) (P : V → Prop) :
    selectionSize vertices.elements P = Nat.card {v // P v} := by
  exact (selection_size_listing vertices P).symm.trans (listing_nat_card _).symm

theorem coverage_count_native (rows free mandatory : Nat) :
    coverageCount rows free mandatory = publicationCoverageNumber rows free mandatory := by
  unfold coverageCount publicationCoverageNumber PublicationCoveragePopulation
  exact (native_card_eq_nat_card _).symm

theorem coverage_rows_native (rows free mandatory : Nat) :
    coverageRows rows free mandatory =
      IntPrefixSum (rows+1) (fun z => AlternatingSign (rows-z) * (Binomial rows z : Int) *
        (2^(z*free) : Nat) * ((2^z-1)^mandatory : Nat)) := by
  simp only [coverageRows, native_int_prefix_eq_sum, native_binomial_eq_choose, AlternatingSign]

theorem coverage_targets_native (rows mandatory free : Nat) :
    coverageTargets rows mandatory free = refinedShootingKernel rows mandatory free := by
  simp only [coverageTargets, refinedShootingKernel, native_int_prefix_eq_sum,
    native_binomial_eq_choose, AlternatingSign]

theorem dag_table_native (n sources sinks : Nat) :
    dagTable n sources sinks = dagSourceSinkTable n sources sinks := by
  induction n using Nat.strongRecOn generalizing sources sinks with
  | ind n ih =>
    cases n with
    | zero => rw [dagTable, dagSourceSinkTable]
    | succ n =>
      rw [dagTable, dagSourceSinkTable]
      by_cases invalid : sources=0 ∨ n+1<sources ∨ n+1<sinks
      · rw [ite_eq_left invalid, ite_eq_left invalid]
      · rw [ite_eq_right invalid, ite_eq_right invalid]
        simp only [native_int_prefix_eq_sum, native_binomial_eq_choose, ← coverage_targets_native]
        apply congrArg (fun value : Int => ((n+1).choose sources : Int) * value)
        apply Finset.sum_congr rfl
        intro isolated _
        apply Finset.sum_congr rfl
        intro lowerSources _
        apply Finset.sum_congr rfl
        intro lowerSinks _
        rw [ih (n+1-sources) (by omega)]

theorem dag_population_native (n sources sinks : Nat) :
    Nat.card (dagPopulation n sources sinks) = DAGSourceSinkNumber n sources sinks := by
  unfold DAGSourceSinkNumber DAGSourceSinkCount
  rw [native_card_eq_nat_card]
  unfold dagPopulation
  congr 1
  apply congrArg (fun predicate : DAGraph (Fin n) → Prop => Subtype predicate)
  funext graph
  rw [selection_cardinality, selection_cardinality]

theorem flat_strong_count_native (n : Nat) :
    flatStrongCount n = publicationFlatStrongNumber n := by
  unfold flatStrongCount publicationFlatStrongNumber
  exact (native_card_eq_nat_card _).symm

theorem dag_public_count_native (n sources sinks : Nat) :
    publicationDAGSourceSinkNumber n sources sinks = DAGSourceSinkNumber n sources sinks := by
  rfl

theorem flat_strong_formula_native (n : Nat) :
    flatStrongFormula n = (publicationFlatStrongNumber n : Int) := by
  rw [publication_flat_strong_count]
  simp only [flatStrongFormula, native_nat_prefix_eq_sum, Nat.cast_sum, Nat.cast_mul,
    dag_public_count_native, dag_table_native, dag_source_sink_table_exact]

theorem dag_coverage_package : DagCoverageSpecification := by
  constructor
  · intro rows free mandatory
    rw [coverage_count_native, coverage_rows_native]
    exact publication_coverage_source_sieve _ _ _
  · intro rows mandatory free
    rw [coverage_count_native, coverage_targets_native]
    exact publication_coverage_target_sieve _ _ _
  · intro n sources sinks
    rw [dag_table_native, dag_source_sink_table_exact, dag_population_native]
  · intro n sources sinks
    rw [dag_table_native]
    exact dag_source_sink_table_nonnegative _ _ _
  · intro n
    rw [flat_strong_count_native, flat_strong_formula_native]

#print axioms dag_coverage_package
end ReducibleFlow.Statement
