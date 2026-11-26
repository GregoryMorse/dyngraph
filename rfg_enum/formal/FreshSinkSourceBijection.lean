module
public import FreshSinkSourceData

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem fresh_sink_graph_data_graph (vertices : FiniteListing V) {h : V}
    (nontrivial : ∃ v, v ≠ h) (graph : FreshSourceSinkGraph V h) :
    rootReturnDataToFreshSinkGraph vertices nontrivial (freshSinkGraphToRootReturnData vertices graph) = graph := by
  apply Subtype.ext
  refine Eq.trans ?_ (fresh_source_sink_reconstruction graph)
  apply congrArg (freshSinkRelation (freshSourceSinkOldEdges graph))
  funext v
  by_cases same : v = h
  · subst v
    simp only [sinkSplitMarks, dif_pos rfl, freshSinkGraphToRootReturnData, decide_eq_true_eq]
  · simp only [sinkSplitMarks, dif_neg same, freshSinkGraphToRootReturnData]

theorem fresh_sink_data_graph_data (vertices : FiniteListing V) {h : V}
    (nontrivial : ∃ v, v ≠ h) (data : RootRegionData V h × Bool) :
    freshSinkGraphToRootReturnData vertices (rootReturnDataToFreshSinkGraph vertices nontrivial data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · funext v
      apply propext
      exact sink_split_marks_proper data.fst.val.snd data.snd v
  · change decide (sinkSplitMarks data.fst.val.snd data.snd h) = data.snd
    rw [propext (sink_split_marks_root data.fst.val.snd data.snd)]
    cases data.snd <;> simp

theorem fresh_source_sink_graph_count (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    finiteCardinality ⟨freshSourceSinkGraphListing vertices h⟩ =
      2 * finiteCardinality ⟨strongRootedGraphListing vertices h⟩ := by
  rw [cardinality_bijection _ ⟨productListing (rootRegionDataListing vertices h) boolListing⟩
    (freshSinkGraphToRootReturnData vertices) (rootReturnDataToFreshSinkGraph vertices nontrivial)
    (fresh_sink_graph_data_graph vertices nontrivial) (fresh_sink_data_graph_data vertices nontrivial),
    cardinality_product ⟨rootRegionDataListing vertices h⟩ ⟨boolListing⟩]
  have two : finiteCardinality ⟨boolListing⟩ = 2 := cardinality_from_listing _ boolListing
  rw [two, ← root_region_data_count vertices h, Nat.mul_comm]

end ReducibleFlow.Formal

