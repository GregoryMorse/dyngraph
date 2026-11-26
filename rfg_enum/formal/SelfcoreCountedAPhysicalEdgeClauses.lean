module
public import SelfcoreOriginalOuterAMatrix

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
public theorem portPrivate_SelfcoreCountedAPhysicalEdgeClauses_singletonSourceEdges {V Q : Type} (outer : Q → Q → Prop)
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
variable {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
  (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
  (different : child≠h)
  (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
    {a : C // returned.graph.val (some a) none} (fun _ => True))

noncomputable def selfcoreCountedAOriginalPhysicalGraph :=
  (selfcoreIndependentAOriginalGraphLabels h child targets body point primitive returned different).backward matrix

theorem selfcore_counted_A_original_physical_actual_native_relation_exact :
    (selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix).val.val=
      (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val := rfl

theorem selfcore_counted_A_original_physical_ALL_singleton_source_edges
    (q : Q) (notChild : q≠child) (b : SelfcoreNativeOneChildCarrier Q child C) :
    (selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix).val.val
      (selfcoreNativeOneChildEntry child point q) b ↔
      b=selfcoreNativeOneChildEntry child point (selfcoreNativeOneChildLabel child b) ∧
      primitive.val.val q (selfcoreNativeOneChildLabel child b) :=
  portPrivate_SelfcoreCountedAPhysicalEdgeClauses_singletonSourceEdges _ _ _ (selfcore_native_one_child_ALL_entries_exact child point)
    (selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix).val q
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point q notChild) b

theorem selfcore_counted_A_original_physical_ALL_internal_child_edges (a b : C) :
    (selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix).val.val (.inr a) (.inr b) ↔
      returned.graph.val (some a) (some b) := by
  let graph := selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix
  have recovered := graph.property.1 child
  have childSame : (selfcoreIndependentCountedAFrame h child targets body point primitive returned).returns child=
      selfcoreNativeOneChildReturnGraph child point body returned := by
    simp [selfcoreIndependentCountedAFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
  rw [childSame] at recovered
  have cells := congrFun (congrFun recovered (some ((selfcoreNativeOneChildCellLabels (C := C) child).forward a)))
    (some ((selfcoreNativeOneChildCellLabels (C := C) child).forward b))
  exact (Iff.of_eq cells).trans ((selfcore_native_one_child_WHOLE_return_graph_body_and_shooters_exact child point body returned).1 a b)

theorem selfcore_counted_A_original_physical_ALL_exterior_sources_are_return_shooters
    (a : C) (b : SelfcoreNativeOneChildCarrier Q child C)
    (outside : selfcoreNativeOneChildLabel child b≠child)
    (edge : (selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix).val.val (.inr a) b) :
    returned.graph.val (some a) none := by
  let graph := selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix
  have recovered := graph.property.1 child
  have childSame : (selfcoreIndependentCountedAFrame h child targets body point primitive returned).returns child=
      selfcoreNativeOneChildReturnGraph child point body returned := by
    simp [selfcoreIndependentCountedAFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
  rw [childSame] at recovered
  have cells := congrFun (congrFun recovered (some ((selfcoreNativeOneChildCellLabels (C := C) child).forward a))) none
  apply (selfcore_native_one_child_WHOLE_return_graph_body_and_shooters_exact child point body returned).2 a |>.mp
  apply Eq.mp cells
  exact ⟨b,outside,edge⟩

end

noncomputable def selfcoreCountedAChildMatrixLabels {R S T : Type} (rows : LabelIso R S) :
    LabelIso (ExitLiftEdges T R (fun _ => True)) (ExitLiftEdges T S (fun _ => True)) :=
  selfcoreCountedMChildIncidenceLabels rows (fun _ => True)

theorem selfcore_counted_A_child_matrix_ALL_literal_row_target_cells {R S T : Type}
    (rows : LabelIso R S) (matrix : ExitLiftEdges T R (fun _ => True)) (a : R) (b : T) :
    ((selfcoreCountedAChildMatrixLabels rows).forward matrix).val (rows.forward a) b ↔ matrix.val a b :=
  selfcore_counted_M_child_incidence_ALL_row_target_cells rows (fun _ => True) matrix a b

theorem selfcore_counted_A_child_matrix_BOTH_inverse_maps {R S T : Type} (rows : LabelIso R S) :
    (∀ a,(selfcoreCountedAChildMatrixLabels (T := T) rows).backward ((selfcoreCountedAChildMatrixLabels rows).forward a)=a) ∧
    (∀ b,(selfcoreCountedAChildMatrixLabels (T := T) rows).forward ((selfcoreCountedAChildMatrixLabels rows).backward b)=b) :=
  ⟨(selfcoreCountedAChildMatrixLabels rows).left_inverse,(selfcoreCountedAChildMatrixLabels rows).right_inverse⟩

end ReducibleFlow.Formal

