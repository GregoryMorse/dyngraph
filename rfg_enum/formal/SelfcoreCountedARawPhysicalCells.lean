module
public import SelfcoreCountedAPhysicalEdgeClauses
public import SelfcoreCountedNativeMatrixPhysicalCells

@[expose] public section
namespace ReducibleFlow.Formal
open Classical
public theorem matrixPredicateHEq {S U : Type} (src1 src2 : S → Prop) (same : src1=src2)
    (first : ExitLiftEdges U S src1) (second : ExitLiftEdges U S src2)
    (cells : first.val=second.val) : HEq first second := by
  cases same
  exact heq_of_eq (Subtype.ext cells)

public theorem matrixLabelsHEqCells {C S T U : Type} (point : C)
    (first second : SelfcoreTowerReturnGraph C point) (graphs : first=second)
    (req1 req2 : C → Prop) (required : req1=req2)
    (src1 src2 : S → Prop) (sources : src1=src2)
    (labels1 : LabelIso (ExitLiftEdges U S src1)
      (ExitLiftEdges T {a : C // first.graph.val (some a) none} (fun a => req1 a.val)))
    (labels2 : LabelIso (ExitLiftEdges U S src2)
      (ExitLiftEdges T {a : C // second.graph.val (some a) none} (fun a => req2 a.val)))
    (labelsSame : HEq labels1 labels2)
    (matrix1 : ExitLiftEdges U S src1) (matrix2 : ExitLiftEdges U S src2)
    (matricesSame : HEq matrix1 matrix2)
    (a : {a : C // first.graph.val (some a) none})
    (b : {a : C // second.graph.val (some a) none}) (same : a.val=b.val) (target : T) :
    (labels1.forward matrix1).val a target=(labels2.forward matrix2).val b target := by
  cases graphs
  cases required
  cases sources
  cases labelsSame
  cases matricesSame
  have rows : a=b := Subtype.ext same
  cases rows
  rfl

public theorem castLabelsHEq {A B : Type} (same : A=B) (a : A) : HEq (Eq.mp same a) a := by
  cases same
  rfl

theorem selfcore_counted_A_ALL_raw_matrix_physical_cells_exact
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (source : {a : C // returned.graph.val (some a) none})
    (target : Fin (selectionSize targets.elements (fun q => primitive.val.val child q))) :
    (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (.inr source.val)
      (selfcoreNativeOneChildEntry child point ((selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child).forward target).val)
      ↔ matrix.val source target := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact (C := C) child point
  let frame := selfcoreIndependentCountedAFrame h child targets body point primitive returned
  let matrices := (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  let rows := selfcoreNativeOneChildShooterLabels child point body returned
  let targetLabels := selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child
  have childSame : frame.returns child=childGraph := by
    simp [frame,selfcoreIndependentCountedAFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,childGraph]
  let row : SelfcoreTowerExitRow frame child := ⟨(rows.forward source).val,by
    rw [childSame]; exact (rows.forward source).property⟩
  have physical := selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame matrices
    primitive.val.property.2.2 child row (targetLabels.forward target)
  have cells : (matrices child).val row (targetLabels.forward target)=matrix.val source target := by
    simp only [matrices,selfcoreIndependentCountedAMatrixLabels,selfcoreIndependentWholeMatrixLabels,
      selfcoreIndependentWholeMatrices,dite_eq_left rfl]
    let rawLabels := selfcorePhysicalBranchNativeMatrixLabels entryIn none child childGraph rows targetLabels 0 (fun _ => (0 : Fin 1))
    have src : (fun _ : {a : C // returned.graph.val (some a) none} => True)=
        (fun _ : {a : C // returned.graph.val (some a) none} => ¬ (0 : Fin 1).val<0) := by
      funext a; simp
    let rawMatrix : ExitLiftEdges _ _ (fun _ => ¬ (0 : Fin 1).val<0) :=
      ⟨matrix.val,matrix.property.1,fun a _ => matrix.property.2 a trivial⟩
    have flags : (fun a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child => ¬ frame.above child a)=
        (fun a => ¬ selfcorePhysicalBranchAbove entryIn child childGraph rows 0 (fun _ => (0 : Fin 1)) a.val) := by
      funext a
      simp [frame,selfcoreIndependentCountedAFrame,selfcoreIndependentOneChildFrame,selfcorePhysicalBranchAbove]
    apply Eq.trans _ (selfcore_physical_branch_native_matrix_ALL_cells_exact entryIn none child childGraph rows targetLabels 0
      (fun _ => (0 : Fin 1)) rawMatrix source target)
    apply matrixLabelsHEqCells _ (frame.returns child) childGraph childSame _ _ flags _ _ src _ rawLabels _ matrix rawMatrix _ row (rows.forward source) rfl (targetLabels.forward target)
    · dsimp only [rawLabels,childGraph,rows,targetLabels,entryIn]
      exact (castLabelsHEq _ _).trans ((castLabelsHEq _ _).trans (castLabelsHEq _ _))
    · exact matrixPredicateHEq _ _ src matrix rawMatrix rfl
  exact physical.trans (Iff.of_eq cells)
theorem selfcore_counted_A_WHOLE_native_relation_recovers_actual_raw_matrix
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (first second : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (same : (selfcoreIndependentCountedAGraph h child targets body point primitive returned different first).val=
      (selfcoreIndependentCountedAGraph h child targets body point primitive returned different second).val) : first=second := by
  apply Subtype.ext
  funext source target
  apply propext
  have cells := congrFun (congrFun same (.inr source.val))
    (selfcoreNativeOneChildEntry child point ((selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child).forward target).val)
  exact (selfcore_counted_A_ALL_raw_matrix_physical_cells_exact h child targets body point primitive returned different first source target).symm.trans
    ((Iff.of_eq cells).trans (selfcore_counted_A_ALL_raw_matrix_physical_cells_exact h child targets body point primitive returned different second source target))

end ReducibleFlow.Formal


