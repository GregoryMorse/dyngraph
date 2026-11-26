module
public import IndependentNestedReturnComposition

@[expose] public section

/-! Actual outer A returns recover the ENTIRE input return graph, including
all original outside shooters and BOTH old/fresh physical vertex maps. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreCountedAOriginalChildReturnGraphIso
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  GraphIso returned.graph.val (returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
    ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩) := by
  intro graph
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let frame := selfcoreIndependentCountedAFrame h child targets body point primitive returned
  let matrices := (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix
  let choices := selfcoreTowerExitMatricesToReturnChoices frame matrices
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn choices
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  have roundtrip : ∀ a,Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  let bodyIso : GraphIso returned.graph.val childGraph.graph.val := {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := roundtrip
    right_inverse := fun a => by cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
    edge_iff := fun a b => by
      change returned.graph.val a b ↔ returned.graph.val (Option.map labels.backward (Option.map labels.forward a))
        (Option.map labels.backward (Option.map labels.forward b))
      rw [roundtrip,roundtrip] }
  have childRecovered : frame.returns child=childGraph := by
    simp [frame,selfcoreIndependentCountedAFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,childGraph]
  have physicalRecovered := selfcore_independent_tower_ALL_return_graphs_physical_recovery vertices entryIn frame matrices
    primitive.val.property.2.2 child
  have same : returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
      ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩=childGraph.graph.val :=
    physicalRecovered.trans (congrArg (fun graph => graph.graph.val) childRecovered)
  refine ⟨bodyIso.forward,bodyIso.backward,bodyIso.left_inverse,bodyIso.right_inverse,?_⟩
  intro a b
  exact (bodyIso.edge_iff a b).trans (Iff.of_eq
    (congrFun (congrFun same (bodyIso.forward a)) (bodyIso.forward b))).symm

theorem selfcore_counted_A_ORIGINAL_return_graph_BOTH_physical_coordinates
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
  (selfcoreCountedAOriginalChildReturnGraphIso h child targets body point primitive returned different matrix).forward none=none ∧
    ∀ a,((selfcoreCountedAOriginalChildReturnGraphIso h child targets body point primitive returned different matrix).forward (some a))=
      some ⟨Sum.inr a,rfl⟩ := by
  exact ⟨rfl,fun _ => rfl⟩

theorem selfcore_counted_A_ALL_original_body_outside_shots_exact
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h) (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) (a : C) :
  let graph := selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix
  (∃ b : SelfcoreNativeOneChildCarrier Q child C,
    selfcoreNativeOneChildLabel child b≠child ∧ graph.val (Sum.inr a) b) ↔
      returned.graph.val (some a) none := by
  let iso := selfcoreCountedAOriginalChildReturnGraphIso h child targets body point primitive returned different matrix
  have edge := iso.edge_iff (some a) none
  change returned.graph.val (some a) none ↔
    ∃ b : SelfcoreNativeOneChildCarrier Q child C,
      ¬ selfcoreNativeOneChildLabel child b=child ∧
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val (Sum.inr a) b at edge
  exact edge.symm

end ReducibleFlow.Formal

