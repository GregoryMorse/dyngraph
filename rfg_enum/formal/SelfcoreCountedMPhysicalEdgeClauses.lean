module
public import SelfcoreMSourcePinnedActualProducer

@[expose] public section

/-! Actual counted M physical graph: internal child cells, singleton sources
and physical return shots. These are the remaining assembly edge clauses. -/
namespace ReducibleFlow.Formal
open Classical

public theorem portPrivate_SelfcoreCountedMPhysicalEdgeClauses_singletonSourceEdges {V Q : Type} (outer : Q → Q → Prop)
    (label : V → Q) (entry : Q → V) (entryIn : ∀ q,label (entry q)=q)
    (graph : SingleEntryInflationGraph outer label entry) (q : Q)
    (singleton : ∀ a,label a=q → a=entry q) (b : V) :
    graph.val (entry q) b ↔ b=entry (label b) ∧ outer q (label b) := by
  constructor
  · intro edge
    have different : q≠label b := by
      intro same
      have atRoot := singleton b same.symm
      rw [atRoot] at edge
      exact graph.property.1 (entry q) edge
    refine ⟨graph.property.2.2.2.1 (entry q) b edge (fun same => different ((entryIn q).symm.trans same)),?_⟩
    rw [← graph.property.2.2.2.2]
    exact ⟨different,entry q,b,entryIn q,rfl,edge⟩
  · rintro ⟨target,arc⟩
    rw [← graph.property.2.2.2.2] at arc
    obtain ⟨different,a,c,source,hit,edge⟩ := arc
    have sourceEq := singleton a source
    have targetEq := graph.property.2.2.2.1 a c edge (fun same => different (source.symm.trans (same.trans hit)))
    have cEq : c=b := targetEq.trans ((congrArg entry hit).trans target.symm)
    exact sourceEq ▸ cEq ▸ edge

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

noncomputable def selfcoreCountedMOriginalPhysicalGraph :=
  (selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous accepted).backward matrix

theorem selfcore_counted_M_actual_return_FULL_physical_graph_representation :
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val=
    entryReturnRelation (inducedRelation
      (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val
      (fun a => a≠selfcoreNativeOneChildEntry child point r))
      (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point)
        h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive))
      (fun a => (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val a.val
        (selfcoreNativeOneChildEntry child point r)) := by
  have representation := selfcore_independent_M_original_extract_actual_NATIVE_return_ALL_cells
    h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted
    ((selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).backward matrix)
  rw [LabelIso.right_inverse] at representation
  exact representation


theorem selfcore_counted_M_original_physical_ALL_singleton_source_edges
    (q : Q) (notChild : q≠child) (b : SelfcoreNativeOneChildCarrier Q child C) :
    (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val
      (selfcoreNativeOneChildEntry child point q) b ↔
    b=selfcoreNativeOneChildEntry child point (selfcoreNativeOneChildLabel child b) ∧
      primitive.val.val.val q (selfcoreNativeOneChildLabel child b) :=
  portPrivate_SelfcoreCountedMPhysicalEdgeClauses_singletonSourceEdges _ _ _ (selfcore_native_one_child_ALL_entries_exact child point)
    (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val q
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point q notChild) b

theorem selfcore_counted_M_original_physical_ALL_internal_child_edges (a b : C) :
    (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val (.inr a) (.inr b) ↔
      returned.graph.val (some a) (some b) := by
  let graph := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  have recovered := graph.property.1 child
  have childSame : (selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted).returns child=
      selfcoreNativeOneChildReturnGraph child point body returned := by
    simp [selfcoreIndependentCountedMOriginalFrame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
  rw [childSame] at recovered
  have cells := congrFun (congrFun recovered (some ((selfcoreNativeOneChildCellLabels (C := C) child).forward a)))
    (some ((selfcoreNativeOneChildCellLabels (C := C) child).forward b))
  exact (Iff.of_eq cells).trans ((selfcore_native_one_child_WHOLE_return_graph_body_and_shooters_exact child point body returned).1 a b)

theorem selfcore_counted_M_original_physical_ALL_child_return_shots
    (source : {a : C // returned.graph.val (some a) none}) :
    (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val
      (.inr source.val) (selfcoreNativeOneChildEntry child point r) ↔ (assignment source).val<d := by
  let graph := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let rows := selfcoreNativeOneChildShooterLabels child point body returned
  have physical := graph.property.2 child (rows.forward source).val r rfl
  have flags := selfcore_physical_branch_actual_guard_frame_ALL_source_flags_exact
    (outer := primitive.val.val.val)
    (sumListing (subtypeListing targets (fun q => q≠child)) body)
    (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
    (selfcoreNativeOneChildReturnGraph child point body returned)
    (subtypeListing body (fun a => returned.graph.val (some a) none)) rows d assignment previous
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted source
  have both := physical.trans flags
  change (graph.val.val (.inr source.val) (selfcoreNativeOneChildEntry child point r) ∧ child≠r) ↔ (assignment source).val<d at both
  exact ⟨fun edge => both.mp ⟨edge,Ne.symm returnNotChild⟩,fun tag => (both.mpr tag).1⟩

theorem selfcore_counted_M_original_physical_ALL_raw_incidence_cells
    (source : {a : C // returned.graph.val (some a) none})
    (target : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2) :
    let nativeTarget := (selfcorePrimitiveMOutgoingTargetLabels targets primitive.val.val.val child r).forward target
    (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val
      (.inr source.val) (selfcoreNativeOneChildEntry child point nativeTarget.val) ↔ matrix.val source target := by
  have cells := selfcore_independent_counted_M_ALL_raw_matrix_returned_body_cells_exact
    h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source target
  rw [selfcore_counted_M_actual_return_FULL_physical_graph_representation] at cells
  exact cells

end
end ReducibleFlow.Formal

