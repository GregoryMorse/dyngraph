module
public import SelfcoreCountedNativeLevel
public import SelfcoreIndependentTowerRecovery

@[expose] public section

/-! Literal counted M matrices are recovered from genuine assembled physical
arcs, including the dependent child-return representation conversion. -/
namespace ReducibleFlow.Formal
open Classical

public theorem returnMatrixCastCells {C S T U : Type} (point : C)
    (first second : SelfcoreTowerReturnGraph C point) (graphs : first=second)
    (firstRequired secondRequired : C → Prop) (required : firstRequired=secondRequired)
    (sourceRequired : S → Prop)
    (firstCast : LabelIso (ExitLiftEdges U S sourceRequired)
        (ExitLiftEdges T {a : C // second.graph.val (some a) none} (fun a => firstRequired a.val))=
      LabelIso (ExitLiftEdges U S sourceRequired)
        (ExitLiftEdges T {a : C // second.graph.val (some a) none} (fun a => secondRequired a.val)))
    (secondCast : LabelIso (ExitLiftEdges U S sourceRequired)
        (ExitLiftEdges T {a : C // first.graph.val (some a) none} (fun a => firstRequired a.val))=
      LabelIso (ExitLiftEdges U S sourceRequired)
        (ExitLiftEdges T {a : C // second.graph.val (some a) none} (fun a => firstRequired a.val)))
    (labels : LabelIso (ExitLiftEdges U S sourceRequired)
      (ExitLiftEdges T {a : C // second.graph.val (some a) none} (fun a => secondRequired a.val)))
    (matrix : ExitLiftEdges U S sourceRequired)
    (a : {a : C // first.graph.val (some a) none}) (b : {a : C // second.graph.val (some a) none})
    (same : a.val=b.val) (target : T) :
  ((Eq.mpr secondCast (Eq.mpr firstCast labels)).forward matrix).val a target=
    (labels.forward matrix).val b target := by
  cases graphs
  cases required
  have rows : a=b := Subtype.ext same
  cases rows
  rfl

theorem selfcore_counted_native_M_ALL_raw_matrix_physical_cells_exact
    {V Q R : Type} {label : V → Q} {entry : Q → V}
    (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer.val child returned).1,
        bitValue (levelActualReturnShot outer.val (some returned) child)],
        (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
      (fun a => ¬ (assignment a).val<d))
    (source : R) (target : Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) :
  let frame := selfcorePhysicalBranchNativeFrame vertices entryIn (some returned) child singleton childGraph
    sourceRows rows d assignment previous
    (flatMarkedPhysicalMSourceKey targets outer.val child returned).1
    (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2 accepted
  let matrices := (selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn
    different singleton childGraph sourceRows rows d assignment previous accepted).forward matrix
  selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices (rows.forward source).val.val
    (entry ((selfcorePrimitiveMOutgoingTargetLabels targets outer.val child returned).forward target).val) ↔
      matrix.val source target := by
  intro frame matrices
  let targetLabels := selfcorePrimitiveMOutgoingTargetLabels targets outer.val child returned
  let above := selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment
  have childSame : frame.returns child=childGraph := by
    simp only [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,
      dite_true]
  let row : SelfcoreTowerExitRow frame child := ⟨(rows.forward source).val,by
    rw [childSame]; exact (rows.forward source).property⟩
  have physical := selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame matrices
    outer.property.loopless child row (targetLabels.forward target)
  have cells : (matrices child).val row (targetLabels.forward target)=matrix.val source target := by
    have flags : (fun a : SelfcoreTowerCell label child => ¬ frame.above child a)=
        (fun a : SelfcoreTowerCell label child => ¬ above a.val) := by
      funext a
      simp only [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,ite_true,above]
    simp only [matrices,selfcoreCountedNativeLevelMatrixLabels,selfcoreIndependentWholeMatrixLabels,
      selfcoreIndependentWholeMatrices,dite_eq_left rfl]
    have converted := returnMatrixCastCells ⟨entry child,entryIn child⟩ (frame.returns child) childGraph childSame
      (fun a => ¬ frame.above child a) (fun a => ¬ above a.val) flags
      (fun a => ¬ (assignment a).val<d)
      (congrArg (fun pred : SelfcoreTowerCell label child → Prop =>
        LabelIso (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
          (fun a => ¬ (assignment a).val<d))
          (ExitLiftEdges (SelfcoreTowerExitTarget outer.val (some returned) child)
            {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none} (fun a => pred a.val))) flags)
      (congrArg (fun graph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩ =>
        LabelIso (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
          (fun a => ¬ (assignment a).val<d))
          (ExitLiftEdges (SelfcoreTowerExitTarget outer.val (some returned) child)
            {a : SelfcoreTowerCell label child // graph.graph.val (some a) none} (fun a => ¬ frame.above child a.val))) childSame)
      (selfcorePhysicalBranchNativeMatrixLabels entryIn (some returned) child childGraph rows targetLabels d assignment)
      matrix row (rows.forward source) rfl (targetLabels.forward target)
    exact converted.trans (selfcore_physical_branch_native_matrix_ALL_cells_exact entryIn (some returned) child
      childGraph rows targetLabels d assignment matrix source target)
  exact physical.trans (Iff.of_eq cells)

theorem selfcore_counted_native_M_ALL_raw_matrix_returned_body_cells_exact
    {V Q R : Type} {label : V → Q} {entry : Q → V}
    (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer.val child returned).1,
        bitValue (levelActualReturnShot outer.val (some returned) child)],
        (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
      (fun a => ¬ (assignment a).val<d))
    (source : R) (target : Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) :
  let nativeTarget := (selfcorePrimitiveMOutgoingTargetLabels targets outer.val child returned).forward target
  let sourcePoint : {a : V // a≠entry returned} := ⟨(rows.forward source).val.val,by
    intro same
    have labelSame := congrArg label same
    have member := (rows.forward source).val.property
    exact different (member.symm.trans (labelSame.trans (entryIn returned)))⟩
  let targetPoint : {a : V // a≠entry returned} := ⟨entry nativeTarget.val,by
    intro same
    have equal : nativeTarget.val=returned := (entryIn nativeTarget.val).symm.trans ((congrArg label same).trans (entryIn returned))
    exact nativeTarget.property.2 (congrArg some equal.symm)⟩
  (selfcoreCountedNativeLevelReturnGraph root returned child seeds outer vertices targets entryIn different singleton childGraph
    sourceRows rows d assignment previous accepted matrix).graph.val (some sourcePoint) (some targetPoint) ↔
      matrix.val source target := by
  intro nativeTarget sourcePoint targetPoint
  exact selfcore_counted_native_M_ALL_raw_matrix_physical_cells_exact root returned child seeds outer vertices targets entryIn
    different singleton childGraph sourceRows rows d assignment previous accepted matrix source target

theorem selfcore_counted_native_M_actual_return_graph_forces_ALL_raw_matrices_equal
    {V Q R : Type} {label : V → Q} {entry : Q → V}
    (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer.val child returned).1,
        bitValue (levelActualReturnShot outer.val (some returned) child)],
        (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true)
    (first second : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
      (fun a => ¬ (assignment a).val<d))
    (same : selfcoreCountedNativeLevelReturnGraph root returned child seeds outer vertices targets entryIn different singleton childGraph
      sourceRows rows d assignment previous accepted first=
      selfcoreCountedNativeLevelReturnGraph root returned child seeds outer vertices targets entryIn different singleton childGraph
        sourceRows rows d assignment previous accepted second) : first=second := by
  apply Subtype.ext
  funext source target
  apply propext
  let nativeTarget := (selfcorePrimitiveMOutgoingTargetLabels targets outer.val child returned).forward target
  let sourcePoint : {a : V // a≠entry returned} := ⟨(rows.forward source).val.val,by
    intro equal
    have member := (rows.forward source).val.property
    exact different (member.symm.trans ((congrArg label equal).trans (entryIn returned)))⟩
  let targetPoint : {a : V // a≠entry returned} := ⟨entry nativeTarget.val,by
    intro equal
    have labels : nativeTarget.val=returned := (entryIn nativeTarget.val).symm.trans
      ((congrArg label equal).trans (entryIn returned))
    exact nativeTarget.property.2 (congrArg some labels.symm)⟩
  have left := selfcore_counted_native_M_ALL_raw_matrix_returned_body_cells_exact root returned child seeds outer vertices targets entryIn
    different singleton childGraph sourceRows rows d assignment previous accepted first source target
  have right := selfcore_counted_native_M_ALL_raw_matrix_returned_body_cells_exact root returned child seeds outer vertices targets entryIn
    different singleton childGraph sourceRows rows d assignment previous accepted second source target
  have moved := congrArg (fun graph : SelfcoreTowerReturnGraph {a : V // a≠entry returned}
      (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer) =>
    graph.graph.val (some sourcePoint) (some targetPoint)) same
  exact left.symm.trans ((Iff.of_eq moved).trans right)

end ReducibleFlow.Formal

