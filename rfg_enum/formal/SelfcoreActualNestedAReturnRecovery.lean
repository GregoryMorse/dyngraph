module
public import PhysicalReturnSubregionComposition

@[expose] public section

/-! Actual outer A lifts EVERY original inner return extraction. In particular,
a literal M followed by actual A recovers the entire original inner graph,
with original physical sources and the full outside-exit union. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreCountedAOriginalSubregionReturnGraphIso
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (P : C → Prop) (innerPoint : {a // P a}) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  let S := fun a => selfcoreNativeOneChildLabel child a=child
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  GraphIso (returnRelation returned.graph.val (fun a => Option.elim a False P) ⟨some innerPoint.val,innerPoint.property⟩)
    (returnRelation graph.val (physicalReturnSubregionImage S labels P)
      ⟨(labels.forward innerPoint.val).val,⟨innerPoint.val,innerPoint.property,rfl⟩⟩) := by
  exact physicalReturnSubregionGraphIso returned.graph.val
    (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
    (fun a => selfcoreNativeOneChildLabel child a=child)
    ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩
    (selfcoreNativeOneChildCellLabels (C := C) child)
    (selfcoreCountedAOriginalChildReturnGraphIso h child targets body point primitive returned different matrix)
    rfl (fun _ => rfl) P innerPoint

theorem selfcore_actual_A_ALL_inner_original_physical_coordinates
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (P : C → Prop) (innerPoint : {a // P a}) :
  (selfcoreCountedAOriginalSubregionReturnGraphIso h child targets body point primitive returned different matrix P innerPoint).forward none=none ∧
    ∀ (a : C) (inside : P a),
      (selfcoreCountedAOriginalSubregionReturnGraphIso h child targets body point primitive returned different matrix P innerPoint).forward (some ⟨some a,inside⟩)=
        some ⟨Sum.inr a,⟨a,inside,rfl⟩⟩ := by
  exact physical_return_subregion_ALL_original_physical_coordinates returned.graph.val
    (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
    (fun a => selfcoreNativeOneChildLabel child a=child)
    ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩
    (selfcoreNativeOneChildCellLabels (C := C) child)
    (selfcoreCountedAOriginalChildReturnGraphIso h child targets body point primitive returned different matrix)
    rfl (fun _ => rfl) P innerPoint

noncomputable def selfcoreLiteralMActualAOriginalReturnGraphIso
    {Q : Type} (h child : Q) (targets : FiniteListing Q)
    (primitive : FlatMarkedWholeValidGraph Q h child) (different : child≠h)
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier //
        (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val (some a) none} (fun _ => True)) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let graph := selfcoreIndependentCountedAGraph h child targets next.vertices next.point primitive next.returned different matrix
  let S := fun a => selfcoreNativeOneChildLabel child a=child
  let labels := selfcoreNativeOneChildCellLabels (C := next.carrier) child
  let P := fun v : next.carrier => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩
  GraphIso state.returned.graph.val
    (returnRelation graph.val (physicalReturnSubregionImage S labels P)
      ⟨Sum.inr (selfcoreLiteralNativeChainOldEmbedding level remaining state choice state.point),
        ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state choice state.point,rfl,rfl⟩⟩) := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let P := fun v : next.carrier => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩
  let point : {a // P a} := ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state choice state.point,rfl⟩
  exact (selfcoreLiteralMOriginalNormalizedReturnGraphIso level remaining state choice).trans
    (selfcoreCountedAOriginalSubregionReturnGraphIso h child targets next.vertices next.point primitive next.returned different matrix P point)

theorem selfcore_literal_M_actual_A_ENTIRE_original_return_physical_coordinates
    {Q : Type} (h child : Q) (targets : FiniteListing Q)
    (primitive : FlatMarkedWholeValidGraph Q h child) (different : child≠h)
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier //
        (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val (some a) none} (fun _ => True)) :
  (selfcoreLiteralMActualAOriginalReturnGraphIso h child targets primitive different level remaining state choice matrix).forward none=none ∧
    ∀ a,(selfcoreLiteralMActualAOriginalReturnGraphIso h child targets primitive different level remaining state choice matrix).forward (some a)=
      some ⟨Sum.inr (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a),
        ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state choice a,rfl,rfl⟩⟩ := by
  constructor
  · rfl
  · intro a
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let P := fun v : next.carrier => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩
    let point : {a // P a} := ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state choice state.point,rfl⟩
    change (selfcoreCountedAOriginalSubregionReturnGraphIso h child targets next.vertices next.point primitive next.returned different matrix P point).forward
      ((selfcoreLiteralMOriginalNormalizedReturnGraphIso level remaining state choice).forward (some a))=_
    rw [(selfcore_literal_M_NORMALIZED_return_ALL_original_physical_coordinates level remaining state choice).2 a]
    exact (selfcore_actual_A_ALL_inner_original_physical_coordinates h child targets next.vertices next.point primitive next.returned different matrix P point).2
      (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a) rfl

theorem selfcore_literal_M_actual_A_ALL_original_outside_shots_exact
    {Q : Type} (h child : Q) (targets : FiniteListing Q)
    (primitive : FlatMarkedWholeValidGraph Q h child) (different : child≠h)
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier //
        (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val (some a) none} (fun _ => True)) (a : state.carrier) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let graph := selfcoreIndependentCountedAGraph h child targets next.vertices next.point primitive next.returned different matrix
  let S := fun v => selfcoreNativeOneChildLabel child v=child
  let labels := selfcoreNativeOneChildCellLabels (C := next.carrier) child
  let P := fun v : next.carrier => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩
  (∃ b : SelfcoreNativeOneChildCarrier Q child next.carrier,
    ¬ physicalReturnSubregionImage S labels P b ∧
      graph.val (Sum.inr (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)) b) ↔
    state.returned.graph.val (some a) none := by
  have edge := (selfcoreLiteralMActualAOriginalReturnGraphIso h child targets primitive different level remaining state choice matrix).edge_iff (some a) none
  have coordinates := selfcore_literal_M_actual_A_ENTIRE_original_return_physical_coordinates h child targets primitive different level remaining state choice matrix
  rw [coordinates.2 a,coordinates.1] at edge
  exact edge.symm

end ReducibleFlow.Formal

