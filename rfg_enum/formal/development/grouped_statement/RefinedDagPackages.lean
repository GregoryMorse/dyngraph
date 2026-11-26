module
public import RefinedDagBridges

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem refined_dag_package : RefinedDagSpecification := by
  constructor
  · intro n degree sinks
    rw [single_source_table_native, single_source_sink_table_exact, single_source_population_native]
  · intro n sources sinks degree only
    rw [marked_dag_table_native, marked_dag_source_sink_table_exact, marked_dag_population_native]
  · intro n degree sinks indegree hit only sole
    rw [marked_source_table_native, marked_single_source_table_exact, marked_source_population_native]
  · intro degree sinks indegree hit only sole
    exact ⟨rfl, rfl, rfl⟩
  · intro n sources sinks degree indegree hit only sole
    rw [single_source_table_native, single_source_sink_table_exact, marked_dag_table_native,
      marked_dag_source_sink_table_exact, marked_source_table_native, marked_single_source_table_exact]
    omega

theorem all_refined_dag_package : DagCoverageSpecification ∧ RefinedDagSpecification :=
  ⟨dag_coverage_package, refined_dag_package⟩

#print axioms all_refined_dag_package
end ReducibleFlow.Statement
