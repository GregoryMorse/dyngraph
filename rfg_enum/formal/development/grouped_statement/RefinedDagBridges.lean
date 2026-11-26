module
public import RefinedDagModels
public import DagCoveragePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators
open Classical

theorem source_degree_choice_native (n sources degree : Nat) :
    sourceDegreeChoice n sources degree = sourceCoverDegreeKernel n sources degree := by
  simp only [sourceDegreeChoice, sourceCoverDegreeKernel, native_binomial_eq_choose]

theorem marked_shot_native (rows mandatory free hits only : Nat) :
    markedShot rows mandatory free hits only = markedShootingKernel rows mandatory free hits only := by
  simp only [markedShot, markedShootingKernel, native_binomial_eq_choose, ← coverage_targets_native]

theorem marked_source_choice_native (n sources indegree degree : Nat) (hit only : Bool) :
    markedSourceChoice n sources indegree degree hit only =
      markedSourceCoverKernel n sources indegree degree hit only := by
  have bits (b : Bool) : b.toNat = bitValue b := by cases b <;> rfl
  simp only [markedSourceChoice, markedSourceCoverKernel, native_binomial_eq_choose, bits]

theorem single_source_table_native (n degree sinks : Nat) :
    singleSourceTable n degree sinks = singleSourceSinkTable n degree sinks := by
  cases n with
  | zero => rw [singleSourceSinkTable]; rfl
  | succ n => cases n with
    | zero => rw [singleSourceSinkTable]; rfl
    | succ n =>
      simp only [singleSourceTable, singleSourceSinkTable, native_int_prefix_eq_sum,
        dag_table_native, source_degree_choice_native]

theorem marked_dag_table_native (n sources sinks degree only : Nat) :
    markedDagTable n sources sinks degree only = markedDAGSourceSinkTable n sources sinks degree only := by
  induction n using Nat.strongRecOn generalizing sources sinks degree only with
  | ind n ih =>
    cases n with
    | zero => rw [markedDagTable, markedDAGSourceSinkTable]
    | succ n =>
      rw [markedDagTable, markedDAGSourceSinkTable]
      by_cases invalid : sources=0 ∨ sinks=0 ∨ n+1<sources ∨ n+1<sinks ∨ n+1<degree ∨ n+1<only ∨ degree<only
      · rw [ite_eq_left invalid, ite_eq_left invalid]
      · rw [ite_eq_right invalid, ite_eq_right invalid]
        by_cases zero : degree=0
        · rw [ite_eq_left zero, ite_eq_left zero, dag_table_native]
        · rw [ite_eq_right zero, ite_eq_right zero]
          by_cases allSources : n+1≤sources
          · rw [ite_eq_left allSources, ite_eq_left allSources]
          · rw [ite_eq_right allSources, ite_eq_right allSources]
            simp only [native_int_prefix_eq_sum, native_binomial_eq_choose, ← marked_shot_native]
            apply congrArg (fun value : Int => (n.choose sources : Int) * value)
            apply Finset.sum_congr rfl
            intro lowerSources _
            apply Finset.sum_congr rfl
            intro lowerSinks _
            apply Finset.sum_congr rfl
            intro lowerDegree _
            apply Finset.sum_congr rfl
            intro lowerOnly _
            rw [ih (n+1-sources) (by omega)]

theorem marked_source_table_native (n degree sinks indegree : Nat) (hit : Bool) (only : Nat) (sole : Bool) :
    markedSourceTable n degree sinks indegree hit only sole =
      markedSingleSourceTable n degree sinks indegree hit only sole := by
  cases n with
  | zero => rw [markedSingleSourceTable]; rfl
  | succ n => cases n with
    | zero => rw [markedSingleSourceTable]; rfl
    | succ n =>
      simp only [markedSourceTable, markedSingleSourceTable, native_int_prefix_eq_sum,
        marked_dag_table_native, marked_source_choice_native]

theorem single_source_population_native (n degree sinks : Nat) :
    Nat.card (singleSourcePopulation n degree sinks) = SingleSourceSinkNumber (n+1) degree sinks := by
  simp only [SingleSourceSinkNumber, SingleSourceSinkCount]
  rw [native_card_eq_nat_card]
  unfold singleSourcePopulation sinkCard
  congr 1
  apply congrArg (fun predicate : FixedSingleSourceDAG (Fin n) → Prop => Subtype predicate)
  funext graph
  rw [selection_cardinality, selection_cardinality]

theorem marked_dag_population_native (n sources sinks degree only : Nat) :
    Nat.card (markedDagPopulation n sources sinks degree only) =
      MarkedDAGSourceSinkNumber (n+1) sources sinks degree only := by
  simp only [MarkedDAGSourceSinkNumber, MarkedDAGSourceSinkCount]
  rw [native_card_eq_nat_card]
  unfold markedDagPopulation sourceCard sinkCard incomingCard monopolyCard graphInDegree graphMonopolyCount
  congr 1
  apply congrArg (fun predicate : MarkedSinkDAG (Option (Fin n)) none → Prop => Subtype predicate)
  funext graph
  simp only [selection_cardinality]

theorem marked_source_population_native (n degree sinks indegree : Nat) (hit : Bool) (only : Nat) (sole : Bool) :
    Nat.card (markedSourcePopulation n degree sinks indegree hit only sole) =
      MarkedSingleSourceNumber (n+2) degree sinks indegree hit only sole := by
  simp only [MarkedSingleSourceNumber, MarkedSingleSourceCount]
  rw [native_card_eq_nat_card]
  unfold markedSourcePopulation markedSingleSourceKey sinkCard incomingCard monopolyCard
    graphInDegree graphMonopolyCount
  congr 1
  apply congrArg (fun predicate : FixedSourceMarkedSinkDAG (Option (Fin n)) none → Prop => Subtype predicate)
  funext graph
  simp only [selection_cardinality]

end ReducibleFlow.Statement
