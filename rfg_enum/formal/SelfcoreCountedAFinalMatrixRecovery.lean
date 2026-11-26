module
public import SelfcoreWholeChainSuffixGraphEquality

@[expose] public section

/-! Complete final A matrix recovery from the ACTUAL assembled graph.
The full child degree and all mandatory return rows are retained. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_counted_A_actual_graph_forces_ALL_raw_matrices_equal
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (first second : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (same : selfcoreIndependentCountedAGraph h child targets body point primitive returned different first=
      selfcoreIndependentCountedAGraph h child targets body point primitive returned different second) : first=second := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let frame := selfcoreIndependentCountedAFrame h child targets body point primitive returned
  let labels := selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different
  have matrices : labels.forward first=labels.forward second := by
    funext q
    apply Subtype.ext
    funext row target
    apply propext
    have left := selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame
      (labels.forward first) primitive.val.property.2.2 q row target
    have right := selfcore_independent_tower_ALL_matrix_cells_physical_recovery vertices entryIn frame
      (labels.forward second) primitive.val.property.2.2 q row target
    have moved := congrArg (fun graph => graph.val row.val.val (selfcoreNativeOneChildEntry child point target.val)) same
    exact left.symm.trans ((Iff.of_eq moved).trans right)
  exact label_iso_injective labels matrices

theorem selfcore_WHOLE_fixed_empty_chain_graph_forces_final_A_matrices_equal
    (state : SelfcoreNativeChainState 1) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (first second : SelfcoreLiteralNativeWholeMatrixCode [] state
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    (same : selfcoreLiteralWHOLEFixedPhysicalOuterGraph [] state first.fst size primitive first.snd=
      selfcoreLiteralWHOLEFixedPhysicalOuterGraph [] state second.fst size primitive second.snd) : first=second := by
  rcases first with ⟨firstCode,firstMatrix⟩
  rcases second with ⟨secondCode,secondMatrix⟩
  cases firstCode
  cases secondCode
  have different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by
    intro equal; have values := congrArg Fin.val equal; change 1=0 at values; omega
  have native : selfcoreIndependentCountedAGraph (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
      (finListing (size+2)) state.vertices state.point primitive state.returned different firstMatrix=
    selfcoreIndependentCountedAGraph (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
      (finListing (size+2)) state.vertices state.point primitive state.returned different secondMatrix := by
    apply Subtype.ext
    funext a b
    have moved := congrArg (fun graph => graph.val a b) same
    cases a <;> cases b <;> exact moved
  have matrices := selfcore_counted_A_actual_graph_forces_ALL_raw_matrices_equal
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) state.vertices state.point
    primitive state.returned different firstMatrix secondMatrix native
  exact congrArg (fun matrix => Sigma.mk () matrix) matrices

end ReducibleFlow.Formal

