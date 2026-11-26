module
public import SelfcoreOriginalMinimumMShotBridge

@[expose] public section

/-! Literal M inverse maps on the independent original graph fiber and exact
native return-step relation. The literal guard is the canonical guard derived
from original minimum assignments in SelfcoreOriginalMinimumMShotBridge. -/
namespace ReducibleFlow.Formal
open Classical
section
variable {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)

noncomputable def selfcoreIndependentCountedMOriginalFrame :=
  selfcorePhysicalBranchNativeFrame
    (sumListing (subtypeListing targets (fun q => q≠child)) body)
    (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
    (selfcoreNativeOneChildReturnGraph child point body returned)
    (subtypeListing body (fun a => returned.graph.val (some a) none))
    (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted

noncomputable def selfcoreIndependentMOriginalGraphLabels :
    LabelIso (SelfcoreIndependentFixedReturnGraph
      (selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted))
      (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
        {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) := by
  let whole := selfcoreIndependentFixedReturnGraphLabels
    (sumListing (subtypeListing targets (fun q => q≠child)) body)
    (selfcore_native_one_child_ALL_entries_exact child point)
    (selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted)
    primitive.val.val.property.2.2
  let raw := selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted
  exact {
    forward := fun graph => raw.backward (whole.forward graph)
    backward := fun matrix => whole.backward (raw.forward matrix)
    left_inverse := fun graph =>
      (congrArg whole.backward (raw.right_inverse (whole.forward graph))).trans (whole.left_inverse graph)
    right_inverse := fun matrix =>
      (congrArg raw.backward (whole.right_inverse (raw.forward matrix))).trans (raw.left_inverse matrix) }

theorem selfcore_independent_M_original_extract_assemble_ALL_graph_edges
    (graph : SelfcoreIndependentFixedReturnGraph
      (selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted)) :
  selfcoreTowerMatrixAssembledRelation
    (sumListing (subtypeListing targets (fun q => q≠child)) body)
    (selfcore_native_one_child_ALL_entries_exact child point)
    (selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted)
    ((selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted).forward
      ((selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
        targets body point primitive returned d assignment previous accepted).forward graph))=graph.val.val := by
  exact congrArg (fun original => original.val.val)
    ((selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted).left_inverse graph)

theorem selfcore_independent_M_original_extract_actual_NATIVE_return_ALL_cells
    (graph : SelfcoreIndependentFixedReturnGraph
      (selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted)) :
  (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted
    ((selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted).forward graph)).graph.val=
    entryReturnRelation (inducedRelation graph.val.val
      (fun a => a≠selfcoreNativeOneChildEntry child point r))
      (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point)
        h r (fun q => q=child)
        (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive))
      (fun a => graph.val.val a.val (selfcoreNativeOneChildEntry child point r)) := by
  have recovered := selfcore_independent_M_original_extract_assemble_ALL_graph_edges
    h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted graph
  exact congrArg (fun E => entryReturnRelation (inducedRelation E
    (fun a => a≠selfcoreNativeOneChildEntry child point r))
    (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point)
      h r (fun q => q=child)
      (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive))
    (fun a => E a.val (selfcoreNativeOneChildEntry child point r))) recovered

theorem selfcore_independent_M_original_graph_native_matrix_BOTH_inverses :
  (∀ graph,(selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted).backward
    ((selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted).forward graph)=graph) ∧
  (∀ matrix,(selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted).forward
    ((selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted).backward matrix)=matrix) :=
  ⟨(selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted).left_inverse,
    (selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted).right_inverse⟩

noncomputable def selfcoreIndependentMOriginalGraphListing :=
  listingViaLabels (selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted)
    (exitLiftEdgesListing (finListing (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (fun a => ¬ (assignment a).val<d))

theorem selfcore_independent_M_WHOLE_original_graph_count_literal_native_matrix :
  finiteCardinality ⟨selfcoreIndependentMOriginalGraphListing h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted⟩=
    finiteCardinality ⟨exitLiftEdgesListing
      (finListing (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (fun a => ¬ (assignment a).val<d)⟩ := by
  let labels := selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted
  exact cardinality_bijection
    ⟨selfcoreIndependentMOriginalGraphListing h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted⟩
    ⟨exitLiftEdgesListing (finListing (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (fun a => ¬ (assignment a).val<d)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem selfcore_independent_M_WHOLE_original_graph_actual_native_lift_count :
  (finiteCardinality ⟨selfcoreIndependentMOriginalGraphListing h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted⟩ : Int)=
    standaloneValidHeaderSelfcoreLift (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2
      (subtypeListing (subtypeListing body (fun a => returned.graph.val (some a) none))
        (fun a => (assignment a).val<d)).elements.length
      (subtypeListing (subtypeListing body (fun a => returned.graph.val (some a) none))
        (fun a => ¬ (assignment a).val<d)).elements.length := by
  have counted := selfcore_independent_M_WHOLE_original_graph_count_literal_native_matrix
    h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted
  rw [counted]
  have scalar := tower_exit_placement_scalar_formula
    (finListing (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
    (subtypeListing body (fun a => returned.graph.val (some a) none)) (fun a => (assignment a).val<d)
  rw [standalone_cfg_prefix_as_range] at scalar
  simpa [finListing,standaloneValidHeaderSelfcoreLift] using scalar

end
end ReducibleFlow.Formal

