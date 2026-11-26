module
public import SelfcoreNativeOneChildCarrier

@[expose] public section

/-! Literal M records and actual recursive return bodies produce the complete
next native return graph on an independent physical sum carrier. No frame,
entry, singleton, shooter-label or whole-matrix witness is supplied. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreIndependentCountedReturnStep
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) :
    SelfcoreTowerReturnGraph {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}
      (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point) h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)) :=
  selfcoreCountedNativeLevelReturnGraph h r child (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive) (sumListing (subtypeListing targets (fun q => q≠child)) body) targets (selfcore_native_one_child_ALL_entries_exact child point)
    (Ne.symm returnNotChild) (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
    (selfcoreNativeOneChildReturnGraph child point body returned) (subtypeListing body (fun a => returned.graph.val (some a) none))
    (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous accepted matrix

noncomputable def selfcoreIndependentCountedReturnStepMatrixLabels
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
 :
    LabelIso (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) (SelfcoreTowerExitMatrices (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)) :=
  selfcoreCountedNativeLevelMatrixLabels h r child (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive) (sumListing (subtypeListing targets (fun q => q≠child)) body) targets (selfcore_native_one_child_ALL_entries_exact child point)
    (Ne.symm returnNotChild) (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
    (selfcoreNativeOneChildReturnGraph child point body returned) (subtypeListing body (fun a => returned.graph.val (some a) none))
    (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous accepted

theorem selfcore_independent_counted_return_step_WHOLE_matrices_BOTH_inverses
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
 :
    (∀ matrix,(selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).backward
      ((selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix)=matrix) ∧
    (∀ matrices,(selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward
      ((selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).backward matrices)=matrices) :=
  ⟨(selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).left_inverse,
    (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).right_inverse⟩

noncomputable def selfcoreIndependentCountedReturnStepShooterLabels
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d})
      {a : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} //
        (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val (some a) none} := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let childGraph := (selfcoreNativeOneChildReturnGraph child point body returned)
  let rows := (selfcoreNativeOneChildShooterLabels child point body returned)
  let singleton := selfcore_native_one_child_ALL_other_cells_are_singletons child point
  let outer := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let above := selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment
  have flags : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,frame.above child a ↔ above a.val := by
    intro a
    simp only [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,ite_true,above]
    rfl
  have eligible : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,above a.val → childGraph.graph.val (some a) none := by
    intro a retained
    obtain ⟨source,same,_⟩ := retained
    have equal : (rows.forward source).val=a := Subtype.ext same
    exact equal ▸ (rows.forward source).property
  have guard : levelActualReturnShot outer.val (some r) child=true ↔ ∃ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,above a.val := by
    constructor
    · intro shot
      obtain ⟨q,same,arc⟩ := of_decide_eq_true shot
      obtain ⟨a,covered⟩ := frame.returnCovered child q same arc
      exact ⟨a,(flags a).mp covered⟩
    · rintro ⟨a,retained⟩
      exact decide_eq_true (frame.aboveSupported child a ((flags a).mpr retained))
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  exact selfcoreNativeRecursiveShooterLabels h r child (fun q => q=child) outer vertices targets entryIn
    (Ne.symm returnNotChild) singleton childGraph rows d assignment guard matrices

theorem selfcore_independent_counted_return_step_WHOLE_actual_native_histogram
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
    (current : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1 → Fin d) :
    selfcorePhysicalHistogram (subtypeListing (subtypeListing (sumListing (subtypeListing targets (fun q => q≠child)) body) (fun a => a≠selfcoreNativeOneChildEntry child point r))
        (fun a => (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val (some a) none)) d
      (fun a => Sum.elim current (selfcorePhysicalReverseRetainedAssignment d assignment)
        ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).backward a))=
      List.zipWith (·+·)
        (selfcorePhysicalHistogram (finListing (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1) d current)
        (selfcorePhysicalHistogram (subtypeListing body (fun a => returned.graph.val (some a) none)) (d+1) assignment).dropLast := by
  have counted := selfcore_physical_histogram_ALL_label_transport
    (sumListing (finListing (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      (selfcorePhysicalReverseRetainedRows (subtypeListing body (fun a => returned.graph.val (some a) none)) d assignment))
    (subtypeListing (subtypeListing (sumListing (subtypeListing targets (fun q => q≠child)) body) (fun a => a≠selfcoreNativeOneChildEntry child point r))
        (fun a => (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val (some a) none)) (selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix) d (Sum.elim current (selfcorePhysicalReverseRetainedAssignment d assignment))
  exact counted.trans (by rw [selfcore_physical_histogram_WHOLE_current_descendant_merge,
    selfcore_physical_reverse_WHOLE_retained_carrier_histogram_exact])

end ReducibleFlow.Formal

