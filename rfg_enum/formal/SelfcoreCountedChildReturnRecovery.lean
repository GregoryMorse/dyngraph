module
public import ReturnGraphIsomorphismTransport

@[expose] public section

/-! The actual recursive return graph is recovered from the independently
counted next graph, including all physical child labels and exit sources.
The full fresh-return isomorphism is used, with no original graph witness. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcore_counted_M_actual_child_return_graph_recovery
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) :
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let native := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) native data
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild)
  let cell := fun a : SelfcoreNativeOneChildCarrier Q child C => selfcoreNativeOneChildLabel child a=child
  let rootCell : {a : SelfcoreNativeOneChildCarrier Q child C // cell a} :=
    ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩
  GraphIso (frame.returns child).graph.val
    (returnRelation (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
      (fun a => cell (iso.backward a)) ((returnGraphCellTransportLabels iso cell).forward rootCell)) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let native := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) native data
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild)
  let cell := fun a : SelfcoreNativeOneChildCarrier Q child C => selfcoreNativeOneChildLabel child a=child
  let rootCell : {a : SelfcoreNativeOneChildCarrier Q child C // cell a} :=
    ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩
  let transported := returnGraphIsomorphismTransport iso cell rootCell
  have recovered := selfcore_independent_tower_ALL_return_graphs_physical_recovery vertices entryIn frame matrices
    primitive.val.val.property.2.2 child
  exact Eq.mp (congrArg (fun relation => GraphIso relation
    (returnRelation (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
      (fun a => cell (iso.backward a)) ((returnGraphCellTransportLabels iso cell).forward rootCell))) recovered) transported

theorem selfcore_counted_M_actual_canonical_child_region_and_entry
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) :
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let native := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) native data
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild)
  let cell := fun a : SelfcoreNativeOneChildCarrier Q child C => selfcoreNativeOneChildLabel child a=child
  let rootCell : {a : SelfcoreNativeOneChildCarrier Q child C // cell a} :=
    ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩
  (∀ a,ChildRegion (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
      (fun _ => True) (iso.forward (selfcoreNativeOneChildEntry child point h))
      (iso.forward (selfcoreNativeOneChildEntry child point child)) a ↔ cell (iso.backward a)) ∧
    (∀ a b,¬ cell (iso.backward a) → cell (iso.backward b) →
      (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val a b →
        b=iso.forward (selfcoreNativeOneChildEntry child point child)) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let native := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) native data
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild)
  let cell := fun a : SelfcoreNativeOneChildCarrier Q child C => selfcoreNativeOneChildLabel child a=child
  let rootCell : {a : SelfcoreNativeOneChildCarrier Q child C // cell a} :=
    ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩
  have source : ∀ a,ChildRegion (selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices)
      (fun _ => True) (selfcoreNativeOneChildEntry child point h) (selfcoreNativeOneChildEntry child point child) a ↔ cell a := by
    intro a
    simp only [ChildRegion,inside_true_eq,true_and]
    change DeletedSCC (singleEntryInflationRelation data) (selfcoreNativeOneChildEntry child point h)
      (selfcoreNativeOneChildEntry child point child) a ↔ cell a
    rw [single_entry_inflation_flat_level_deleted_scc_exact data entryIn h
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point h (Ne.symm childDifferent)) primitive.val.val.property.2.1]
    rw [entryIn child]
    constructor
    · rintro ⟨_,same⟩; exact same.symm
    · intro member
      refine ⟨?_,member.symm⟩
      intro equal
      exact childDifferent (member.symm.trans ((congrArg (selfcoreNativeOneChildLabel child) equal).trans (entryIn h)))
  constructor
  · intro a
    exact (graph_isomorphism_ALL_whole_child_regions_transport iso
      (selfcoreNativeOneChildEntry child point h) (selfcoreNativeOneChildEntry child point child) a).trans (source (iso.backward a))
  · intro a b outside inside edge
    have physical := (iso.symm.edge_iff a b).mp edge
    have landed := single_entry_inflation_common_entry data (iso.backward a) (iso.backward b)
      (fun same => outside (same.trans inside)) physical
    have pointEq := landed.trans (congrArg (selfcoreNativeOneChildEntry child point) inside)
    exact (iso.right_inverse b).symm.trans (congrArg iso.forward pointEq)

noncomputable def selfcore_counted_M_ORIGINAL_child_return_graph_recovery
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) :
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let native := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) native data
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild)
  let cell := fun a : SelfcoreNativeOneChildCarrier Q child C => selfcoreNativeOneChildLabel child a=child
  let rootCell : {a : SelfcoreNativeOneChildCarrier Q child C // cell a} :=
    ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩
  GraphIso returned.graph.val
    (returnRelation (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
      (fun a => cell (iso.backward a)) ((returnGraphCellTransportLabels iso cell).forward rootCell)) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let native := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) native data
    (selfcore_native_one_child_ALL_other_cells_are_singletons child point r returnNotChild)
  let cell := fun a : SelfcoreNativeOneChildCarrier Q child C => selfcoreNativeOneChildLabel child a=child
  let rootCell : {a : SelfcoreNativeOneChildCarrier Q child C // cell a} :=
    ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  have roundtrip : ∀ a,Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  let bodyIso : GraphIso returned.graph.val (selfcoreNativeOneChildReturnGraph child point body returned).graph.val := {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := roundtrip
    right_inverse := fun a => by cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
    edge_iff := fun a b => by
      change returned.graph.val a b ↔ returned.graph.val (Option.map labels.backward (Option.map labels.forward a))
        (Option.map labels.backward (Option.map labels.forward b))
      rw [roundtrip,roundtrip] }
  have childRecovered : frame.returns child=selfcoreNativeOneChildReturnGraph child point body returned := by
    simp [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
  let first : GraphIso returned.graph.val (frame.returns child).graph.val :=
    Eq.mpr (congrArg (fun graph => GraphIso returned.graph.val graph.graph.val) childRecovered) bodyIso
  let second := selfcore_counted_M_actual_child_return_graph_recovery h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  exact first.trans second

end ReducibleFlow.Formal

