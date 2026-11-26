module
public import SelfcoreIndependentFixedReturnGraphReverse

@[expose] public section

/-! Literal final A extraction from an independently specified original graph
fiber. FULL child targets and all mandatory return shooters are retained. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreIndependentAOriginalGraphLabels
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) :
    LabelIso (SelfcoreIndependentFixedReturnGraph
      (selfcoreIndependentCountedAFrame h child targets body point primitive returned))
      (ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
        {a : C // returned.graph.val (some a) none} (fun _ => True)) := by
  let whole := selfcoreIndependentFixedReturnGraphLabels
    (sumListing (subtypeListing targets (fun q => q≠child)) body)
    (selfcore_native_one_child_ALL_entries_exact child point)
    (selfcoreIndependentCountedAFrame h child targets body point primitive returned)
    primitive.val.property.2.2
  let raw := selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different
  exact {
    forward := fun graph => raw.backward (whole.forward graph)
    backward := fun matrix => whole.backward (raw.forward matrix)
    left_inverse := fun graph =>
      (congrArg whole.backward (raw.right_inverse (whole.forward graph))).trans (whole.left_inverse graph)
    right_inverse := fun matrix =>
      (congrArg raw.backward (whole.right_inverse (raw.forward matrix))).trans (raw.left_inverse matrix) }

theorem selfcore_independent_A_original_graph_extract_native_assemble_ALL_edges
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (graph : SelfcoreIndependentFixedReturnGraph
      (selfcoreIndependentCountedAFrame h child targets body point primitive returned)) :
  (selfcoreIndependentCountedAGraph h child targets body point primitive returned different
    ((selfcoreIndependentAOriginalGraphLabels h child targets body point primitive returned different).forward graph)).val
      =graph.val.val := by
  have recovered := (selfcoreIndependentAOriginalGraphLabels h child targets body point primitive returned different).left_inverse graph
  exact congrArg (fun original => original.val.val) recovered

theorem selfcore_independent_A_native_assemble_original_extract_ALL_matrix_cells
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
  (selfcoreIndependentAOriginalGraphLabels h child targets body point primitive returned different).forward
    ((selfcoreIndependentAOriginalGraphLabels h child targets body point primitive returned different).backward matrix)=matrix :=
  (selfcoreIndependentAOriginalGraphLabels h child targets body point primitive returned different).right_inverse matrix

noncomputable def selfcoreIndependentAOriginalGraphListing
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) :=
  listingViaLabels (selfcoreIndependentAOriginalGraphLabels h child targets body point primitive returned different)
    (exitLiftEdgesListing
      (finListing (selectionSize targets.elements (fun q => primitive.val.val child q)))
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (fun _ => True))

theorem selfcore_independent_A_WHOLE_original_graph_count_literal_native_matrix
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) :
  finiteCardinality ⟨selfcoreIndependentAOriginalGraphListing h child targets body point primitive returned different⟩=
    finiteCardinality ⟨exitLiftEdgesListing
      (finListing (selectionSize targets.elements (fun q => primitive.val.val child q)))
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (fun _ => True)⟩ := by
  let labels := selfcoreIndependentAOriginalGraphLabels h child targets body point primitive returned different
  exact cardinality_bijection
    ⟨selfcoreIndependentAOriginalGraphListing h child targets body point primitive returned different⟩
    ⟨exitLiftEdgesListing
      (finListing (selectionSize targets.elements (fun q => primitive.val.val child q)))
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (fun _ => True)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

