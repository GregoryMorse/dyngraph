module
public import SelfcoreLiteralGlobalTerminalSupport

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public theorem quotientIsoPullback {V W Q : Type} {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (label : V → Q) :
    quotientRelation F (fun a => label (iso.backward a))=quotientRelation E label := by
  funext a b
  apply propext
  constructor
  · rintro ⟨different,x,y,atX,atY,edge⟩
    exact ⟨different,iso.backward x,iso.backward y,atX,atY,
      (iso.edge_iff (iso.backward x) (iso.backward y)).mpr (by simpa only [iso.right_inverse] using edge)⟩
  · rintro ⟨different,x,y,atX,atY,edge⟩
    exact ⟨different,iso.forward x,iso.forward y,by simpa only [iso.left_inverse] using atX,
      by simpa only [iso.left_inverse] using atY,(iso.edge_iff x y).mp edge⟩

theorem selfcore_counted_A_actual_native_quotient_ENTIRE_source_primitive
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
    quotientRelation (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (selfcoreNativeOneChildLabel child)=primitive.val.val :=
  (selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix).val.property.2.2.2.2

theorem selfcore_counted_A_actual_native_ALL_canonical_component_labels
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (a b : SelfcoreNativeOneChildCarrier Q child C) :
    componentOf (deleteVertex (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (selfcoreNativeOneChildEntry child point h)) a=
    componentOf (deleteVertex (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (selfcoreNativeOneChildEntry child point h)) b ↔ selfcoreNativeOneChildLabel child a=selfcoreNativeOneChildLabel child b := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact (C := C) child point
  let frame := selfcoreIndependentCountedAFrame h child targets body point primitive returned
  let matrices := (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix
  exact selfcore_independent_tower_ALL_deleted_component_labels_recovered vertices entryIn frame matrices h
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point h (Ne.symm different)) primitive.val.property.2.1 a b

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

    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d))

noncomputable def selfcoreCountedMActualFullReturnGraphIso :
    GraphIso (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted matrix).val.val
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted matrix).graph.val := by
  let entryIn := selfcore_native_one_child_ALL_entries_exact (C := C) child point
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let frame := selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  exact selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child)
    (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive) data
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild)

theorem selfcore_counted_M_actual_FULL_return_iso_exact_physical_header :
    (selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted matrix).forward
      (selfcoreNativeOneChildEntry child point h)=
    some (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point)
      h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)) :=
  level_return_encode_survivor (selfcoreNativeOneChildEntry child point r)
    (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point)
      h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive))

theorem selfcore_counted_M_actual_return_quotient_ENTIRE_source_primitive :
    quotientRelation (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted matrix).graph.val
      (fun a => match a with | none => r | some v => selfcoreNativeOneChildLabel child v.val)=primitive.val.val.val := by
  let iso := selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted matrix
  have coordinates : (fun a => selfcoreNativeOneChildLabel child (iso.backward a))=
      (fun a => match a with | none => r | some v => selfcoreNativeOneChildLabel child v.val) := by
    funext a
    cases a with
    | none => exact selfcore_native_one_child_ALL_entries_exact child point r
    | some a => rfl
  have recovered := quotientIsoPullback iso (selfcoreNativeOneChildLabel child)
  rw [coordinates] at recovered
  exact recovered.trans (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted matrix).val.property.2.2.2.2

theorem selfcore_counted_M_actual_return_ALL_canonical_component_labels
    (a b : Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}) :
  let graph := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted matrix
  let iso := selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted matrix
  let label := fun a => match a with | none => r | some v => selfcoreNativeOneChildLabel child v.val
  componentOf (deleteVertex graph.graph.val (iso.forward (selfcoreNativeOneChildEntry child point h))) a=
    componentOf (deleteVertex graph.graph.val (iso.forward (selfcoreNativeOneChildEntry child point h))) b ↔ label a=label b := by
  intro graph iso label
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact (C := C) child point
  let frame := selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted).forward matrix
  have source := selfcore_independent_tower_ALL_deleted_component_labels_recovered vertices entryIn frame matrices h
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point h (Ne.symm childDifferent))
    primitive.val.val.property.2.1 (iso.backward a) (iso.backward b)
  have sourceScc : SameSCC (deleteVertex
      (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild
        targets body point primitive returned d assignment previous accepted matrix).val.val
      (selfcoreNativeOneChildEntry child point h)) (iso.backward a) (iso.backward b) ↔
      selfcoreNativeOneChildLabel child (iso.backward a)=selfcoreNativeOneChildLabel child (iso.backward b) :=
    component_eq_iff.symm.trans source
  have moved := iso_scc_iff (iso.deleted (selfcoreNativeOneChildEntry child point h)) (a := iso.backward a) (b := iso.backward b)
  simp only [GraphIso.deleted,iso.right_inverse] at moved
  have coordinates : ∀ a,selfcoreNativeOneChildLabel child (iso.backward a)=label a := by
    intro a
    cases a with
    | none => exact selfcore_native_one_child_ALL_entries_exact child point r
    | some a => rfl
  rw [component_eq_iff]
  have cells : (selfcoreNativeOneChildLabel child (iso.backward a)=selfcoreNativeOneChildLabel child (iso.backward b))=(label a=label b) := by
    rw [coordinates a,coordinates b]
  exact moved.symm.trans (sourceScc.trans (Iff.of_eq cells))

end
end ReducibleFlow.Formal

