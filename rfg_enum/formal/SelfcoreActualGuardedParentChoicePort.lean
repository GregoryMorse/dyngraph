module
public import SelfcoreActualSourceMatrixRowPort

@[expose] public section

/-! The source ordered guarded parent step is exactly an ACTUAL next native
M choice. All current assignments, matrix cells and literal child-shot guards
are retained, with no graph correctness premise substituted for construction. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def SelfcoreSourceOrderedParentChoice
    (before parent : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+3))
    (choice : selfcoreLiteralNativeChainChoice before (parent::remaining) state) (outerDegree : Nat) : Type :=
  (_current : Fin (selfcoreLiteralMLevelKey parent).1 → Fin (remaining.length+1)) ×
    {_matrix : ExitLiftEdges (Fin (selfcoreLiteralMLevelKey parent).2.2)
      (Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+2}
        (Fin (selfcoreLiteralMLevelKey before).1))
      (fun a => ¬ (Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+2) state.assignment) choice.fst a).val<remaining.length+1) //
      standaloneValidHeaderSelfcoreReverseGuard
        (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow parent) outerDegree)
        (selectionSize (sumListing (subtypeListing
          (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
          (fun a => (state.assignment a).val<remaining.length+2)) (finListing (selfcoreLiteralMLevelKey before).1)).elements
          (fun a => (Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+2) state.assignment) choice.fst a).val<remaining.length+1))=true}

noncomputable def selfcoreActualSourceGuardedParentChoiceLabels
    (before parent : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+3))
    (choice : selfcoreLiteralNativeChainChoice before (parent::remaining) state) (outerDegree : Nat) :
  LabelIso (SelfcoreSourceOrderedParentChoice before parent remaining state choice outerDegree)
    (selfcoreLiteralNativeChainChoice parent remaining
      (selfcoreLiteralNativeChainAdvance before (parent::remaining) state choice)) := by
  let next := selfcoreLiteralNativeChainAdvance before (parent::remaining) state choice
  let sourceRows := sumListing (subtypeListing
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (fun a => (state.assignment a).val<remaining.length+2)) (finListing (selfcoreLiteralMLevelKey before).1)
  let nativeRows := subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)
  let tags := Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+2) state.assignment) choice.fst
  let sourceGuard := standaloneValidHeaderSelfcoreReverseGuard
    (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow parent) outerDegree)
    (selectionSize sourceRows.elements (fun a => (tags a).val<remaining.length+1))
  let nativeGuard := standaloneValidHeaderSelfcoreReverseGuard
    (selfcoreLiteralMLevelFrame parent::remaining.map selfcoreLiteralMLevelFrame)
    (selectionSize nativeRows.elements (fun a => (next.assignment a).val<remaining.length+1))
  have populations : selectionSize sourceRows.elements (fun a => (tags a).val<remaining.length+1)=
      selectionSize nativeRows.elements (fun a => (next.assignment a).val<remaining.length+1) :=
    (selfcore_actual_M_SOURCE_optional_mandatory_row_populations_exact
      before (parent::remaining) state choice (remaining.length+1)).1
  have guards : sourceGuard=nativeGuard := by
    change standaloneValidHeaderSelfcoreReverseGuard
      (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow parent) outerDegree)
      (selectionSize sourceRows.elements (fun a => (tags a).val<remaining.length+1))=nativeGuard
    rw [selfcore_native_ACTUAL_parent_aligned_previous_child_shot_guard_exact,populations]
  let matrices := selfcoreLiteralMSourceOrderedNextMatrixLabels before (parent::remaining) state choice
    (selfcoreLiteralMLevelKey parent).2.2 (remaining.length+1)
  let qualified := markedSubtypeLabels matrices (fun _ => sourceGuard=true) (fun _ => nativeGuard=true)
    (fun _ => Iff.of_eq (congrArg (fun bit : Bool => bit=true) guards.symm))
  exact {
    forward := fun code => ⟨code.fst,qualified.forward code.snd⟩
    backward := fun code => ⟨code.fst,qualified.backward code.snd⟩
    left_inverse := fun code => by
      rcases code with ⟨tag,matrix⟩
      exact congrArg (fun m => Sigma.mk tag m) (qualified.left_inverse matrix)
    right_inverse := fun code => by
      rcases code with ⟨tag,matrix⟩
      exact congrArg (fun m => Sigma.mk tag m) (qualified.right_inverse matrix) }

theorem selfcore_actual_SOURCE_guarded_parent_ALL_current_tags_and_matrix_cells_exact
    (before parent : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+3))
    (choice : selfcoreLiteralNativeChainChoice before (parent::remaining) state) (outerDegree : Nat)
    (code : SelfcoreSourceOrderedParentChoice before parent remaining state choice outerDegree) :
  let native := (selfcoreActualSourceGuardedParentChoiceLabels before parent remaining state choice outerDegree).forward code
  native.fst=code.fst ∧ ∀ source target,
    native.snd.val.val ((selfcoreLiteralMSourceOrderedNextShooterLabels before (parent::remaining) state choice).forward source) target=
      code.snd.val.val source target := by
  constructor
  · rfl
  · exact selfcore_actual_M_SOURCE_matrix_ALL_native_row_target_cells_exact
      before (parent::remaining) state choice (selfcoreLiteralMLevelKey parent).2.2 (remaining.length+1) code.snd.val

noncomputable def selfcoreActualSourceFinalAMatrixLabels {R : Type}
    (rows : FiniteListing R) (assignment : R → Fin 1)
    (final : SelfcoreNativeChainState 1)
    (labels : LabelIso R {a : final.carrier // final.returned.graph.val (some a) none})
    (targets : Nat) :
  LabelIso {_matrix : ExitLiftEdges (Fin targets) R (fun a => ¬ (assignment a).val<0) //
      standaloneValidHeaderSelfcoreReverseGuard [] (selectionSize rows.elements (fun a => (assignment a).val<0))=true}
    (ExitLiftEdges (Fin targets) {a : final.carrier // final.returned.graph.val (some a) none} (fun _ => True)) := by
  let matrices := selfcoreExitMatrixRowRelabel (T := Fin targets) labels (fun a => ¬ (assignment a).val<0) (fun _ => True)
    (fun a => ⟨fun _ => Nat.not_lt_zero _,fun _ => trivial⟩)
  exact {
    forward := fun matrix => matrices.forward matrix.val
    backward := fun matrix => ⟨matrices.backward matrix,rfl⟩
    left_inverse := fun matrix => Subtype.ext (matrices.left_inverse matrix.val)
    right_inverse := matrices.right_inverse }

theorem selfcore_actual_SOURCE_final_A_ALL_mandatory_row_target_cells_exact {R : Type}
    (rows : FiniteListing R) (assignment : R → Fin 1)
    (final : SelfcoreNativeChainState 1)
    (labels : LabelIso R {a : final.carrier // final.returned.graph.val (some a) none})
    (targets : Nat)
    (matrix : {_matrix : ExitLiftEdges (Fin targets) R (fun a => ¬ (assignment a).val<0) //
      standaloneValidHeaderSelfcoreReverseGuard [] (selectionSize rows.elements (fun a => (assignment a).val<0))=true}) :
  ∀ source target,((selfcoreActualSourceFinalAMatrixLabels rows assignment final labels targets).forward matrix).val
    (labels.forward source) target=matrix.val.val source target := by
  intro source target
  change matrix.val.val (labels.backward (labels.forward source)) target=matrix.val.val source target
  rw [labels.left_inverse]

noncomputable def selfcoreActualSourceLastMFinalAMatrixLabels
    (level : SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState 2)
    (choice : selfcoreLiteralNativeChainChoice level [] state) (targets : Nat) :
  let final := selfcoreLiteralNativeChainAdvance level [] state choice
  let rows := sumListing (subtypeListing
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (fun a => (state.assignment a).val<1)) (finListing (selfcoreLiteralMLevelKey level).1)
  let tags := Sum.elim (selfcorePhysicalReverseRetainedAssignment 1 state.assignment) choice.fst
  LabelIso {_matrix : ExitLiftEdges (Fin targets)
      (Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<1}
        (Fin (selfcoreLiteralMLevelKey level).1)) (fun a => ¬ (tags a).val<0) //
      standaloneValidHeaderSelfcoreReverseGuard [] (selectionSize rows.elements (fun a => (tags a).val<0))=true}
    (ExitLiftEdges (Fin targets) {a : final.carrier // final.returned.graph.val (some a) none} (fun _ => True)) := by
  exact selfcoreActualSourceFinalAMatrixLabels
    (sumListing (subtypeListing (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
      (fun a => (state.assignment a).val<1)) (finListing (selfcoreLiteralMLevelKey level).1))
    (Sum.elim (selfcorePhysicalReverseRetainedAssignment 1 state.assignment) choice.fst)
    (selfcoreLiteralNativeChainAdvance level [] state choice)
    (selfcoreLiteralMSourceOrderedNextShooterLabels level [] state choice) targets

end ReducibleFlow.Formal

