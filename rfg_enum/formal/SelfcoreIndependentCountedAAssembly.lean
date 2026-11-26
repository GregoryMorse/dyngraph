module
public import SelfcoreLiteralTerminalReturnGraphs

@[expose] public section

/-! Literal outer A assembly on the independent physical carrier. Its return
flag is NONE, its child degree is FULL outgoing T and all shooters are mandatory.
The exact native frame and whole matrices are constructed from counted choices. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreIndependentCountedAFrame
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
 :
    SelfcoreTowerExitFrame primitive.val.val (selfcoreNativeOneChildLabel (C := C) child)
      (selfcoreNativeOneChildEntry child point) (selfcore_native_one_child_ALL_entries_exact child point) none :=
  (selfcoreIndependentOneChildFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) none child (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (fun _ => False) (fun _ impossible => False.elim impossible) (by simp [levelActualReturnShot]))

noncomputable def selfcoreIndependentCountedAMatrixLabels
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) :
    LabelIso (ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) (SelfcoreTowerExitMatrices (selfcoreIndependentCountedAFrame h child targets body point primitive returned)) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let singleton := (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
  let childGraph := (selfcoreNativeOneChildReturnGraph child point body returned)
  let rows := selfcoreNativeOneChildShooterLabels child point body returned
  let eligible : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child,
      False → childGraph.graph.val (some a) none := fun _ impossible => False.elim impossible
  have guard : levelActualReturnShot primitive.val.val none child=true ↔
      ∃ _a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child,False := by simp [levelActualReturnShot]
  let whole := selfcoreIndependentWholeMatrixLabels vertices entryIn none child singleton childGraph (fun _ => False)
    eligible guard primitive.val.property.1 h child (Ne.symm different)
  let childLabels := selfcorePhysicalBranchNativeMatrixLabels entryIn none child childGraph rows
    (selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child) 0 (fun _ => (0 : Fin 1))
  have recovered := selfcore_independent_one_child_frame_child_graph_and_shots_exact vertices entryIn
    none child singleton childGraph (fun _ => False) eligible guard
  let base := selfcoreIndependentOneChildFrame vertices entryIn none child singleton childGraph (fun _ => False) eligible guard
  have transported : LabelIso (ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
      (ExitLiftEdges (SelfcoreTowerExitTarget primitive.val.val none child)
        {a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child // childGraph.graph.val (some a) none}
        (fun a => ¬ base.above child a.val)) := by
    simpa [base,recovered.2,selfcorePhysicalBranchAbove] using childLabels
  have aligned : LabelIso (ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
      (ExitLiftEdges (SelfcoreTowerExitTarget primitive.val.val none child) (SelfcoreTowerExitRow base child)
        (fun a => ¬ base.above child a.val)) :=
    Eq.mpr (congrArg (fun graph : SelfcoreTowerReturnGraph (SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child)
      ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩ =>
      LabelIso (ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
        (ExitLiftEdges (SelfcoreTowerExitTarget primitive.val.val none child)
          {a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child // graph.graph.val (some a) none}
          (fun a => ¬ base.above child a.val))) recovered.1) transported
  refine ⟨fun matrix => whole.forward (aligned.forward matrix),fun matrices => aligned.backward (whole.backward matrices),?_,?_⟩
  · intro matrix
    exact (congrArg aligned.backward (whole.left_inverse (aligned.forward matrix))).trans (aligned.left_inverse matrix)
  · intro matrices
    exact (congrArg whole.forward (aligned.right_inverse (whole.backward matrices))).trans (whole.right_inverse matrices)

noncomputable def selfcoreIndependentCountedAGraph
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
    StrongRootedGraph (SelfcoreNativeOneChildCarrier Q child C) (selfcoreNativeOneChildEntry child point h) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcoreIndependentCountedAFrame h child targets body point primitive returned)
  let matrices := (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let E := singleEntryInflationRelation data
  have strong : Strong E := single_entry_inflation_strong data entryIn primitive.val.property.2.2 primitive.val.property.1
  have valid : T1T2Collapse E (selfcoreNativeOneChildEntry child point h) :=
    (finite_collapse_iff_hu vertices.elements vertices.complete (strong (selfcoreNativeOneChildEntry child point h))).mpr
      (single_entry_inflation_fat_entry_root_hu data entryIn primitive.val.property.2.2 primitive.val.property.1 h
        (flat_root_hu primitive.val.property.2.1))
  exact ⟨E,strong,single_entry_inflation_loopless data,valid⟩

theorem selfcore_actual_A_incidence_force_nonempty_terminal_shooters
    {Q R : Type} (h child : Q) (different : child≠h) (targets : FiniteListing Q)
    (outer : Q → Q → Prop) (strong : Strong outer)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => outer child q))) R (fun _ => True)) :
    Nonempty R := by
  obtain ⟨a,member,b,_outside,edge⟩ := strong_region_has_exit
    (S := fun a => a=child) (t := child) (h := h) strong rfl (Ne.symm different)
  have arc : outer child b := member ▸ edge
  let labels := selfcorePrimitiveAOutgoingTargetLabels targets outer child
  let target : SelfcoreTowerExitTarget outer none child := ⟨b,arc,by simp⟩
  obtain ⟨source,_⟩ := matrix.property.1 (labels.backward target)
  exact ⟨source⟩

theorem selfcore_actual_A_empty_FS_subset_has_NO_counted_extension
    {Q C : Type} (h child : Q) (different : child≠h) (targets : FiniteListing Q)
    (outer : Q → Q → Prop) (strong : Strong outer) (selected : C → Prop)
    (empty : ∀ a,¬ selected a)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => outer child q)))
      {a : C // selected a} (fun _ => True)) : False := by
  obtain ⟨source⟩ := selfcore_actual_A_incidence_force_nonempty_terminal_shooters h child different targets outer strong matrix
  exact empty source.val source.property

theorem selfcore_independent_counted_A_WHOLE_matrix_BOTH_inverses
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) :
    (∀ matrix,(selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).backward
      ((selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix)=matrix) ∧
    (∀ matrices,(selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward
      ((selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).backward matrices)=matrices) :=
  ⟨(selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).left_inverse,
    (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).right_inverse⟩

end ReducibleFlow.Formal

