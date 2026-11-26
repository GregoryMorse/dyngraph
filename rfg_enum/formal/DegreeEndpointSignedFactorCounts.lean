module
public import DegreeEndpointIndependentProducts

@[expose] public section

/-! Actual optional source/sink factor sums, for EVERY finite frame:
absent physical mark gives E; present fixed physical mark gives -E on
its exact root complement. Whole original guarded sums are normalized,
not replaced by a new definition of the graph family. -/
namespace ReducibleFlow.Formal

variable {V : Type} {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
  (frame : EndpointRegionFrame permutation entry exit) (vertices : FiniteListing V)
local notation "restPerm" => invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)
local notation "restSource" => endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly
local notation "restSink" => endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly
local notation "sourcePerm" => invariantSubsetPermutation restPerm restSource
local notation "afterSourcePerm" => invariantSubsetPermutation restPerm (complementInvariantPredicate restPerm restSource)
local notation "afterSourceSink" => endpointSinkInSourceComplement restPerm restSource restSink
local notation "sinkPerm" => invariantSubsetPermutation afterSourcePerm afterSourceSink
local notation "sourceVertices" => subtypeListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v)) (Subtype.val restSource)
local notation "sinkVertices" => subtypeListing
  (subtypeListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v)) (fun v => ¬ (Subtype.val restSource) v)) (Subtype.val afterSourceSink)

noncomputable def degreeEndpointSourceFactorSum : Int :=
  ((rootedGraphInvariantListing sourceVertices (sccSourceDiscreteFamily loops) sourcePerm).elements.map
    (degreeEndpointSourceFactorWeight frame vertices)).sum

noncomputable def degreeEndpointSinkFactorSum : Int :=
  ((rootedGraphInvariantListing sinkVertices (sccSourceDiscreteFamily loops) sinkPerm).elements.map
    (degreeEndpointSinkFactorWeight frame vertices)).sum

theorem degree_endpoint_source_factor_absent (absent : ¬ frame.sourceOnly.val entry) :
    degreeEndpointSourceFactorSum (loops := loops) frame vertices = sccSourceDiscreteSignedCount sourceVertices sourcePerm loops := by
  classical
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have guard : degreeEndpointSourceFactorGuard frame graph := fun _ inside => False.elim (absent inside)
  simp only [degreeEndpointSourceFactorWeight, guard, ite_true]
  rfl

theorem degree_endpoint_sink_factor_absent (absent : ¬ frame.sinkOnly.val exit) :
    degreeEndpointSinkFactorSum (loops := loops) frame vertices = sccSourceDiscreteSignedCount sinkVertices sinkPerm loops := by
  classical
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have guard : degreeEndpointSinkFactorGuard frame graph := fun _ _ inside => False.elim (absent inside)
  simp only [degreeEndpointSinkFactorWeight, guard, ite_true]
  rfl

theorem degree_endpoint_source_factor_mandatory (inside : frame.sourceOnly.val entry)
    (fixed : permutation.forward entry = entry) :
    degreeEndpointSourceFactorSum (loops := loops) frame vertices =
      -sccSourceDiscreteSignedCount
        (subtypeListing sourceVertices (fun v => v ≠ ⟨⟨entry, frame.sourceIsolatedDisjoint entry inside⟩, inside⟩))
        (fixedRootComplementPermutation sourcePerm ⟨⟨entry, frame.sourceIsolatedDisjoint entry inside⟩, inside⟩
          (Subtype.ext (Subtype.ext fixed))) loops := by
  classical
  let root : {v : {v : V // ¬ frame.isolated.val v} // (restSource).val v} :=
    ⟨⟨entry, frame.sourceIsolatedDisjoint entry inside⟩, inside⟩
  let graphs := rootedGraphInvariantListing sourceVertices (sccSourceDiscreteFamily loops) sourcePerm
  let sign := fun graph : StrongSetFixedGraph sourcePerm loops => degreeEndpointSourceFactorSign frame vertices graph
  have guardIff : ∀ graph : StrongSetFixedGraph sourcePerm loops,
      degreeEndpointSourceFactorGuard frame graph ↔ Source graph.val.val root := by
    intro graph
    exact ⟨fun guard => guard (frame.sourceIsolatedDisjoint entry inside) inside, fun source _ _ => source⟩
  have masks : degreeEndpointSourceFactorSum (loops := loops) frame vertices =
      (graphs.elements.map (fun graph => if Source graph.val.val root then sign graph else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases valid : Source graph.val.val root
    · have guard := (guardIff graph).mpr valid
      rw [degreeEndpointSourceFactorWeight, ite_eq_left guard]
      exact (ite_eq_left valid).symm
    · have guard : ¬ degreeEndpointSourceFactorGuard frame graph := fun witness => valid ((guardIff graph).mp witness)
      rw [degreeEndpointSourceFactorWeight, ite_eq_right guard]
      exact (ite_eq_right valid).symm
  have selected := weighted_subtype_sum_integer graphs (fun graph => Source graph.val.val root) sign
  exact masks.trans (selected.symm.trans
    (degree_discrete_endpoint_whole_unmarked_signed_count sourceVertices sourcePerm loops root (Subtype.ext (Subtype.ext fixed))))

theorem degree_endpoint_sink_factor_mandatory (inside : frame.sinkOnly.val exit)
    (fixed : permutation.forward exit = exit) :
    degreeEndpointSinkFactorSum (loops := loops) frame vertices =
      -sccSourceDiscreteSignedCount
        (subtypeListing sinkVertices (fun v => v ≠
          ⟨⟨⟨exit, frame.sinkIsolatedDisjoint exit inside⟩,
            fun source => frame.sourceSinkDisjoint exit source inside⟩, inside⟩))
        (fixedRootComplementPermutation sinkPerm
          ⟨⟨⟨exit, frame.sinkIsolatedDisjoint exit inside⟩,
            fun source => frame.sourceSinkDisjoint exit source inside⟩, inside⟩
          (Subtype.ext (Subtype.ext (Subtype.ext fixed)))) loops := by
  classical
  let root : {v : {v : {v : V // ¬ frame.isolated.val v} // ¬ (restSource).val v} // (afterSourceSink).val v} :=
    ⟨⟨⟨exit, frame.sinkIsolatedDisjoint exit inside⟩,
      fun source => frame.sourceSinkDisjoint exit source inside⟩, inside⟩
  let graphs := rootedGraphInvariantListing sinkVertices (sccSourceDiscreteFamily loops) sinkPerm
  let sign := fun graph : StrongSetFixedGraph sinkPerm loops => degreeEndpointSinkFactorSign frame vertices graph
  have guardIff : ∀ graph : StrongSetFixedGraph sinkPerm loops,
      degreeEndpointSinkFactorGuard frame graph ↔ Sink graph.val.val root := by
    intro graph
    exact ⟨fun guard => guard (frame.sinkIsolatedDisjoint exit inside)
      (fun source => frame.sourceSinkDisjoint exit source inside) inside, fun sink _ _ _ => sink⟩
  have masks : degreeEndpointSinkFactorSum (loops := loops) frame vertices =
      (graphs.elements.map (fun graph => if Sink graph.val.val root then sign graph else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases valid : Sink graph.val.val root
    · have guard := (guardIff graph).mpr valid
      rw [degreeEndpointSinkFactorWeight, ite_eq_left guard]
      exact (ite_eq_left valid).symm
    · have guard : ¬ degreeEndpointSinkFactorGuard frame graph := fun witness => valid ((guardIff graph).mp witness)
      rw [degreeEndpointSinkFactorWeight, ite_eq_right guard]
      exact (ite_eq_right valid).symm
  have selected := weighted_subtype_sum_integer graphs (fun graph => Sink graph.val.val root) sign
  exact masks.trans (selected.symm.trans
    (degree_discrete_sink_whole_unmarked_signed_count sinkVertices sinkPerm loops root
      (Subtype.ext (Subtype.ext (Subtype.ext fixed)))))

end ReducibleFlow.Formal

