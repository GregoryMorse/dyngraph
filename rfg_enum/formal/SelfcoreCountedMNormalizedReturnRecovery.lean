module
public import ReturnRegionPredicateTransport

@[expose] public section

/-! Actual M return extraction on the surviving physical child cell. Both
maps are explicit, fresh return is excluded from the body, and every original
outside-exit source is preserved. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreCountedMOriginalNormalizedReturnGraphIso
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
  let next := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  GraphIso returned.graph.val
    (returnRelation next.graph.val (fun a => Option.elim a False (fun v => selfcoreNativeOneChildLabel child v.val=child))
      ⟨some (⟨Sum.inr point,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩ : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}),rfl⟩) := by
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
  let next := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let oldRegion := fun a => cell (iso.backward a)
  let newRegion := fun a : Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} => Option.elim a False (fun v => selfcoreNativeOneChildLabel child v.val=child)
  let oldPoint := (returnGraphCellTransportLabels iso cell).forward rootCell
  let childPoint : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} := ⟨Sum.inr point,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩
  let newPoint : {a // newRegion a} := ⟨some childPoint,rfl⟩
  have regions : ∀ a,oldRegion a ↔ newRegion a := by
    intro a
    cases a with
    | none =>
      change selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point r)=child ↔ False
      rw [entryIn r]
      exact ⟨fun same => returnNotChild same,False.elim⟩
    | some a => exact Iff.rfl
  have survivingEntry : selfcoreNativeOneChildEntry child point child≠selfcoreNativeOneChildEntry child point r := by
    intro same
    exact returnNotChild ((entryIn r).symm.trans ((congrArg (selfcoreNativeOneChildLabel child) same).symm.trans (entryIn child)))
  have entryChild : selfcoreNativeOneChildEntry child point child=(Sum.inr point : SelfcoreNativeOneChildCarrier Q child C) := by
    simp only [selfcoreNativeOneChildEntry,dite_true]
  have points : oldPoint.val=newPoint.val := by
    have encoded := level_return_encode_survivor (selfcoreNativeOneChildEntry child point r)
      (⟨selfcoreNativeOneChildEntry child point child,survivingEntry⟩ : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r})
    change levelReturnEncode (selfcoreNativeOneChildEntry child point r) (selfcoreNativeOneChildEntry child point child)=some childPoint
    exact encoded.trans (congrArg some (Subtype.ext entryChild))
  let originalLabels := selfcoreNativeOneChildCellLabels (C := C) child
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  let originalIso : GraphIso returned.graph.val childGraph.graph.val := {
    forward := Option.map originalLabels.forward
    backward := Option.map originalLabels.backward
    left_inverse := fun a => by cases a <;> simp only [Option.map_none,Option.map_some,originalLabels.left_inverse]
    right_inverse := fun a => by cases a <;> simp only [Option.map_none,Option.map_some,originalLabels.right_inverse]
    edge_iff := fun a b => by
      change returned.graph.val a b ↔ returned.graph.val (Option.map originalLabels.backward (Option.map originalLabels.forward a))
        (Option.map originalLabels.backward (Option.map originalLabels.forward b))
      cases a <;> cases b <;> simp only [Option.map_none,Option.map_some,originalLabels.left_inverse] }
  have childRecovered : frame.returns child=childGraph := by
    simp [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,childGraph]
  have physicalRecovered := selfcore_independent_tower_ALL_return_graphs_physical_recovery vertices entryIn frame matrices primitive.val.val.property.2.2 child
  have same : returnRelation (selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices) cell rootCell=childGraph.graph.val :=
    physicalRecovered.trans (congrArg (fun graph => graph.graph.val) childRecovered)
  let physicalIso : GraphIso returned.graph.val
      (returnRelation (selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices) cell rootCell) := {
    forward := originalIso.forward
    backward := originalIso.backward
    left_inverse := originalIso.left_inverse
    right_inverse := originalIso.right_inverse
    edge_iff := fun a b => (originalIso.edge_iff a b).trans
      (Iff.of_eq (congrFun (congrFun same (originalIso.forward a)) (originalIso.forward b))).symm }
  let transported := returnGraphIsomorphismTransport iso cell rootCell
  let normalized := returnRegionPredicateGraphIso next.graph.val oldRegion newRegion regions oldPoint newPoint points
  let joined := (physicalIso.trans transported).trans normalized
  let labels : LabelIso C {a // newRegion a} := {
    forward := fun a => ⟨some ⟨Sum.inr a,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩,rfl⟩
    backward := fun a => match same : a.val with
      | none => False.elim (by have inside := a.property; rw [same] at inside; exact inside)
      | some v => match physical : v.val with
        | .inl q => False.elim (q.property (by have inside := a.property; rw [same] at inside; change selfcoreNativeOneChildLabel child v.val=child at inside; rw [physical] at inside; exact inside))
        | .inr old => old
    left_inverse := fun _ => rfl
    right_inverse := by
      rintro ⟨a,inside⟩
      cases a with
      | none => exact False.elim inside
      | some a =>
        rcases a with ⟨a,survives⟩
        cases a with
        | inl q => exact False.elim (q.property inside)
        | inr a => rfl }
  have coordinates : ∀ a,joined.forward a=Option.map labels.forward a := by
    intro a
    cases a with
    | none => rfl
    | some a =>
      apply congrArg some
      apply Subtype.ext
      change levelReturnEncode (selfcoreNativeOneChildEntry child point r) (Sum.inr a)=
        some (⟨Sum.inr a,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩ : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r})
      exact level_return_encode_survivor (selfcoreNativeOneChildEntry child point r)
        (⟨Sum.inr a,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩ : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r})
  refine ⟨Option.map labels.forward,Option.map labels.backward,?_,?_,?_⟩
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  · intro a b
    have edge := joined.edge_iff a b
    rw [coordinates a,coordinates b] at edge
    exact edge

theorem selfcore_counted_M_NORMALIZED_ORIGINAL_return_physical_coordinates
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
  (selfcoreCountedMOriginalNormalizedReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward none=none ∧
    ∀ a,((selfcoreCountedMOriginalNormalizedReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (some a))=
      some ⟨some (⟨Sum.inr a,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩ : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}),rfl⟩ := by
  exact ⟨rfl,fun _ => rfl⟩

noncomputable def selfcoreLiteralMOriginalNormalizedReturnGraphIso
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  GraphIso state.returned.graph.val
    (returnRelation next.returned.graph.val
      (fun a => Option.elim a False (fun v => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩))
      ⟨some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice state.point),rfl⟩) := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have childDifferent : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have returnDifferent : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have returnNotChild : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  have accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val child r
    have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guarded := choice.snd.property
    change standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.1],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
    rw [shotKey] at guarded
    exact guarded

  have represented :
      (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
        (finListing (level.size+3)) state.vertices state.point level.graph state.returned
        (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val).graph.val=
      (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val := rfl
  let recovered := selfcoreCountedMOriginalNormalizedReturnGraphIso h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val
  let labels : LabelIso state.carrier {a : Option (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier //
      Option.elim a False (fun v => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩)} := {
    forward := fun a => ⟨some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a),rfl⟩
    backward := fun a => match same : a.val with
      | none => False.elim (by have inside := a.property; rw [same] at inside; exact inside)
      | some v => match physical : v.val with
        | .inl q => False.elim (q.property (by have inside := a.property; rw [same] at inside; change selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩ at inside; rw [physical] at inside; exact inside))
        | .inr old => old
    left_inverse := fun _ => rfl
    right_inverse := by
      rintro ⟨a,inside⟩
      cases a with
      | none => exact False.elim inside
      | some a =>
        rcases a with ⟨a,survives⟩
        cases a with
        | inl q => exact False.elim (q.property inside)
        | inr a => rfl }
  refine ⟨Option.map labels.forward,Option.map labels.backward,?_,?_,?_⟩
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  · intro a b
    have edge := recovered.edge_iff a b
    have sameEdge := congrArg (fun (E : Option {a : SelfcoreNativeOneChildCarrier (Fin (level.size+3)) child state.carrier // a≠selfcoreNativeOneChildEntry child state.point r} → Option {a : SelfcoreNativeOneChildCarrier (Fin (level.size+3)) child state.carrier // a≠selfcoreNativeOneChildEntry child state.point r} → Prop) => returnRelation E
      (fun a => Option.elim a False (fun v => selfcoreNativeOneChildLabel child v.val=child))
      ⟨some (⟨Sum.inr state.point,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩ : {a : SelfcoreNativeOneChildCarrier (Fin (level.size+3)) child state.carrier // a≠selfcoreNativeOneChildEntry child state.point r}),rfl⟩
      (recovered.forward a) (recovered.forward b)) represented
    exact edge.trans (Iff.of_eq sameEdge)

theorem selfcore_literal_M_NORMALIZED_return_ALL_original_physical_coordinates
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  (selfcoreLiteralMOriginalNormalizedReturnGraphIso level remaining state choice).forward none=none ∧
    ∀ a,(selfcoreLiteralMOriginalNormalizedReturnGraphIso level remaining state choice).forward (some a)=
      some ⟨some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a),rfl⟩ := by
  exact ⟨rfl,fun _ => rfl⟩

/-- Every original return shooter is exactly an original physical source with
an exit outside the surviving child, including the deleted-return boundary. -/
theorem selfcore_literal_M_ALL_original_outside_shots_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (a : state.carrier) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  (∃ b : Option next.carrier,
    ¬ Option.elim b False (fun v => selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3)) v.val=⟨1,by omega⟩) ∧
      next.returned.graph.val (some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)) b) ↔
    state.returned.graph.val (some a) none := by
  exact (selfcoreLiteralMOriginalNormalizedReturnGraphIso level remaining state choice).edge_iff (some a) none |>.symm

end ReducibleFlow.Formal

