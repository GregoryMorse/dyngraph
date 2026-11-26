module
public import SelfcoreCountedNativeMatrixPhysicalCells
public import SelfcoreIndependentCountedReturnStep

@[expose] public section

/-! Exact literal counted one-child M constructor: raw source incidence
cells are genuine edges of its ACTUAL physical returned body. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_independent_counted_M_ALL_raw_matrix_returned_body_cells_exact
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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

    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d))
    (source : {a : C // returned.graph.val (some a) none})
    (target : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2) :
  let nativeTarget := (selfcorePrimitiveMOutgoingTargetLabels targets primitive.val.val.val child r).forward target
  let sourcePoint : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} :=
    ⟨.inr source.val,by rw [selfcoreNativeOneChildEntry,dite_eq_right returnNotChild]; intro same; cases same⟩
  let targetPoint : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} :=
    ⟨selfcoreNativeOneChildEntry child point nativeTarget.val,by
      intro same
      have equal : nativeTarget.val=r :=
        (selfcore_native_one_child_ALL_entries_exact child point nativeTarget.val).symm.trans
          ((congrArg (selfcoreNativeOneChildLabel child) same).trans
            (selfcore_native_one_child_ALL_entries_exact child point r))
      exact nativeTarget.property.2 (congrArg some equal.symm)⟩
  (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted matrix).graph.val
      (some sourcePoint) (some targetPoint) ↔ matrix.val source target := by
  intro nativeTarget sourcePoint targetPoint
  exact selfcore_counted_native_M_ALL_raw_matrix_returned_body_cells_exact h r child (fun q => q=child)
    (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
    (sumListing (subtypeListing targets (fun q => q≠child)) body) targets
    (selfcore_native_one_child_ALL_entries_exact child point) (Ne.symm returnNotChild)
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
    (selfcoreNativeOneChildReturnGraph child point body returned)
    (subtypeListing body (fun a => returned.graph.val (some a) none))
    (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous accepted matrix source target

theorem selfcore_independent_counted_M_actual_return_graph_forces_ALL_raw_matrices_equal
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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

    (first second : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d))
    (same : selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted first=
      selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
        targets body point primitive returned d assignment previous accepted second) : first=second :=
  selfcore_counted_native_M_actual_return_graph_forces_ALL_raw_matrices_equal h r child (fun q => q=child)
    (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
    (sumListing (subtypeListing targets (fun q => q≠child)) body) targets
    (selfcore_native_one_child_ALL_entries_exact child point) (Ne.symm returnNotChild)
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
    (selfcoreNativeOneChildReturnGraph child point body returned)
    (subtypeListing body (fun a => returned.graph.val (some a) none))
    (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous accepted first second same

end ReducibleFlow.Formal

