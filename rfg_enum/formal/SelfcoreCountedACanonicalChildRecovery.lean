module
public import SelfcoreLiteralTerminalInnermostFatRecovery

@[expose] public section

/-! Canonical child extraction from the ACTUAL final A graph, with BOTH
physical label maps, ALL original body edges and ambient hierarchy entry. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_counted_A_actual_canonical_child_region_and_entry
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  (∀ a,ChildRegion graph.val (fun _ => True) (selfcoreNativeOneChildEntry child point h)
      (Sum.inr point) a ↔ selfcoreNativeOneChildLabel child a=child) ∧
    (∀ a b,selfcoreNativeOneChildLabel child a≠child → selfcoreNativeOneChildLabel child b=child →
      graph.val a b → b=Sum.inr point) := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let frame := selfcoreIndependentCountedAFrame h child targets body point primitive returned
  let matrices := (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix
  let choices := selfcoreTowerExitMatricesToReturnChoices frame matrices
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn choices
  have entryChild : selfcoreNativeOneChildEntry child point child=(Sum.inr point : SelfcoreNativeOneChildCarrier Q child C) := by
    simp only [selfcoreNativeOneChildEntry,dite_true]
  constructor
  · intro a
    simp only [ChildRegion,inside_true_eq,true_and]
    change DeletedSCC (singleEntryInflationRelation data) (selfcoreNativeOneChildEntry child point h)
      (Sum.inr point) a ↔ selfcoreNativeOneChildLabel child a=child
    rw [← entryChild,single_entry_inflation_flat_level_deleted_scc_exact data entryIn h
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point h (Ne.symm different)) primitive.val.property.2.1]
    rw [entryIn child]
    constructor
    · rintro ⟨_,same⟩; exact same.symm
    · intro member
      refine ⟨?_,member.symm⟩
      intro equal
      exact different (member.symm.trans ((congrArg (selfcoreNativeOneChildLabel child) equal).trans (entryIn h)))
  · intro a b outside inside edge
    have landed := single_entry_inflation_common_entry data a b (fun same => outside (same.trans inside)) edge
    exact (landed.trans (congrArg (selfcoreNativeOneChildEntry child point) inside)).trans entryChild

noncomputable def selfcoreCountedACanonicalChildLabels
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  LabelIso C {a : SelfcoreNativeOneChildCarrier Q child C //
    ChildRegion graph.val (fun _ => True) (selfcoreNativeOneChildEntry child point h) (Sum.inr point) a} := by
  intro graph
  let cell := selfcoreNativeOneChildCellLabels (C := C) child
  have canonical := (selfcore_counted_A_actual_canonical_child_region_and_entry h child targets body point primitive returned different matrix).1
  refine ⟨fun a => ⟨Sum.inr a,(canonical (Sum.inr a)).mpr rfl⟩,
    fun a => cell.backward ⟨a.val,(canonical a.val).mp a.property⟩,?_,?_⟩
  · intro a; exact cell.left_inverse a
  · intro a; exact Subtype.ext (congrArg (fun a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child => a.val) (cell.right_inverse ⟨a.val,(canonical a.val).mp a.property⟩))

noncomputable def selfcoreCountedACanonicalChildGraphIso
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  GraphIso (fun a b => returned.graph.val (some a) (some b))
    (inducedRelation graph.val (ChildRegion graph.val (fun _ => True)
      (selfcoreNativeOneChildEntry child point h) (Sum.inr point))) := by
  intro graph
  let labels := selfcoreCountedACanonicalChildLabels h child targets body point primitive returned different matrix
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩
  intro a b
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let frame := selfcoreIndependentCountedAFrame h child targets body point primitive returned
  let matrices := (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix
  let choices := selfcoreTowerExitMatricesToReturnChoices frame matrices
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn choices
  let cell := selfcoreNativeOneChildCellLabels (C := C) child
  have internal := selfcore_tower_return_internal_physical_cell_iff choices child (cell.forward a) (cell.forward b)
  have childGraph : choices.returns child=selfcoreNativeOneChildReturnGraph child point body returned := by
    simp [choices,frame,selfcoreTowerExitMatricesToReturnChoices,selfcoreIndependentCountedAFrame,
      selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
  rw [childGraph] at internal
  have inner : data.internal (Sum.inr a) (Sum.inr b) ↔ returned.graph.val (some a) (some b) := internal
  change returned.graph.val (some a) (some b) ↔ singleEntryInflationRelation data (Sum.inr a) (Sum.inr b)
  exact ⟨fun edge => ((single_entry_inflation_internal_iff data (Sum.inr a) (Sum.inr b)).mpr (inner.mpr edge)).1,
    fun edge => inner.mp ((single_entry_inflation_internal_iff data (Sum.inr a) (Sum.inr b)).mp ⟨edge,rfl⟩)⟩

theorem selfcore_counted_A_actual_canonical_child_ORIGINAL_hierarchy_node
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  HierarchyDescent graph.val (fun _ => True) (selfcoreNativeOneChildEntry child point h)
    (ChildRegion graph.val (fun _ => True) (selfcoreNativeOneChildEntry child point h) (Sum.inr point)) (Sum.inr point) := by
  intro graph
  let region := ChildRegion graph.val (fun _ => True) (selfcoreNativeOneChildEntry child point h) (Sum.inr point)
  have canonical := selfcore_counted_A_actual_canonical_child_region_and_entry h child targets body point primitive returned different matrix
  have member : region (Sum.inr point) := (canonical.1 (Sum.inr point)).mpr rfl
  have pointDifferent : (Sum.inr point : SelfcoreNativeOneChildCarrier Q child C)≠selfcoreNativeOneChildEntry child point h :=
    fun same => member.2.1 same
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  have hierarchy := (hierarchy_characterization vertices.elements vertices.complete
    (graph.property.1 (selfcoreNativeOneChildEntry child point h))).mp graph.property.2.2
  cases hierarchy with
  | node rootIn ambient headers headersIn children =>
    have certificate := children (Sum.inr point) trivial pointDifferent
    have ports : ∀ a b,¬ region a → region b → graph.val a b → b=Sum.inr point := by
      intro a b outside inside edge
      exact canonical.2 a b (fun member => outside ((canonical.1 a).mpr member)) ((canonical.1 b).mp inside) edge
    have same := common_entry_unique (E := graph.val) (S := region)
      (root := selfcoreNativeOneChildEntry child point h) (d := Sum.inr point) (e := headers (Sum.inr point))
      (fun inside => inside.2.1 rfl) member (graph.property.1 _ _) ports (entry_from_child certificate)
    rw [← same] at certificate
    exact .child .self trivial pointDifferent member certificate

end ReducibleFlow.Formal

