module
public import SelfcoreNativeChainCoreAcceptance

@[expose] public section

/-! ORIGINAL core acceptance through the actual counted fresh-return step,
with exact physical mark/header transport, not a substitute grammar predicate. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_independent_counted_M_next_state_original_core_acceptance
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) (m : C)
    (core : CoreSelfcoreShape (selfcoreMarkedReturnState body point returned (fun a => a=m))) :
    CoreSelfcoreShape (selfcoreMarkedReturnState
      (subtypeListing (sumListing (subtypeListing targets (fun q => q≠child)) body) (fun a => a≠selfcoreNativeOneChildEntry child point r))
      (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point) h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive))
      (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix)
      (fun a => a=⟨Sum.inr m,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩)) := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let childGraph := (selfcoreNativeOneChildReturnGraph child point body returned)
  let rows := (selfcoreNativeOneChildShooterLabels child point body returned)
  let singleton := selfcore_native_one_child_ALL_other_cells_are_singletons child point
  let outer := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let above := selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment
  have flags : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,frame.above child a ↔ above a.val := by
    intro a
    simp only [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,ite_true,above]
    rfl
  have eligible : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,above a.val → childGraph.graph.val (some a) none := by
    intro a retained
    obtain ⟨source,same,_⟩ := retained
    have equal : (rows.forward source).val=a := Subtype.ext same
    exact equal ▸ (rows.forward source).property
  have guard : levelActualReturnShot outer.val (some r) child=true ↔ ∃ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,above a.val := by
    constructor
    · intro shot
      obtain ⟨q,same,arc⟩ := of_decide_eq_true shot
      obtain ⟨a,covered⟩ := frame.returnCovered child q same arc
      exact ⟨a,(flags a).mp covered⟩
    · rintro ⟨a,retained⟩
      exact decide_eq_true (frame.aboveSupported child a ((flags a).mpr retained))
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn (selfcoreTowerExitMatricesToReturnChoices frame matrices)
  let rooted : StrongRootedGraph Q h := ⟨primitive.val.val.val,primitive.val.val.property.1,primitive.val.val.property.2.2,
    flat_root_reducible targets.elements targets.complete (primitive.val.val.property.1 h) primitive.val.val.property.2.1⟩
  let old := selfcoreIndependentInflationState vertices entryIn h rooted data (fun a => a=Sum.inr m)
  let fresh := selfcoreNativeOneChildEntry child point r
  let nativeRoot := selfcoreNativeExpandedReturnBodyRoot entryIn h r (fun q => q=child) outer
  let nativeMark : {a : SelfcoreNativeOneChildCarrier Q child C // a≠fresh} :=
    ⟨Sum.inr m,by simp [fresh,selfcoreNativeOneChildEntry,returnNotChild]⟩
  let next := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let new := selfcoreMarkedReturnState (subtypeListing vertices (fun a => a≠fresh)) nativeRoot next (fun a => a=nativeMark)
  let iso := selfcoreNativeExpandedReturnIso entryIn h r (fun q => q=child) outer data
    (singleton r returnNotChild)
  have assembled := selfcore_independent_one_child_original_core_assembly h child childDifferent targets body point m
    primitive.val returned core (some r) above eligible guard matrices
  have physicalCore : CoreSelfcoreShape old := assembled
  have roots : iso.forward old.header=new.header := level_return_encode_survivor fresh nativeRoot
  have markNotHeader : (Sum.inr m : SelfcoreNativeOneChildCarrier Q child C)≠selfcoreNativeOneChildEntry child point h := by
    simp [selfcoreNativeOneChildEntry,Ne.symm childDifferent]
  have marks : ∀ a,old.marks a ↔ new.marks (iso.forward a) := by
    intro a
    dsimp only [old,new,selfcoreIndependentInflationState,selfcoreMarkedReturnState,iso,selfcoreNativeExpandedReturnIso,GraphIso.symm]
    by_cases isFresh : a=fresh
    · subst a
      rw [level_return_encode_return]
      simp [fresh,selfcoreNativeOneChildEntry,returnNotChild]
    · let v : {a : SelfcoreNativeOneChildCarrier Q child C // a≠fresh} := ⟨a,isFresh⟩
      rw [level_return_encode_survivor fresh v]
      constructor
      · intro same
        exact ⟨Subtype.ext same,fun equal => markNotHeader (same.symm.trans (congrArg Subtype.val equal))⟩
      · rintro ⟨same,_⟩; exact congrArg Subtype.val same
  exact marked_core_selfcore_shape_relabel old new iso roots marks physicalCore

theorem selfcore_literal_native_chain_advance_original_core_acceptance
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (core : SelfcoreNativeChainStateCore state) :
    SelfcoreNativeChainStateCore (selfcoreLiteralNativeChainAdvance level remaining state choice) := by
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

  exact selfcore_independent_counted_M_next_state_original_core_acceptance h child r
    childDifferent returnDifferent returnNotChild (finListing (level.size+3)) state.vertices state.point
    level.graph state.returned (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    accepted choice.snd.val state.mark core

theorem selfcore_literal_WHOLE_native_chain_original_core_acceptance
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (core : SelfcoreNativeChainStateCore state) :
    SelfcoreNativeChainStateCore (selfcoreLiteralNativeChainProduce levels state code) := by
  induction levels with
  | nil => exact core
  | cons level remaining ih =>
    exact ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
      (selfcore_literal_native_chain_advance_original_core_acceptance level remaining state code.fst core)

theorem selfcore_independent_counted_A_graph_original_core_acceptance
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point m : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (core : CoreSelfcoreShape (selfcoreMarkedReturnState body point returned (fun a => a=m)))
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) :
    CoreSelfcoreShape (show MarkedStrongState from
      ⟨SelfcoreNativeOneChildCarrier Q child C,sumListing (subtypeListing targets (fun q => q≠child)) body,
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val,
        selfcoreNativeOneChildEntry child point h,(fun a => a=Sum.inr m),
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).property.1,
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).property.2.2⟩) := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  let eligible : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child,
      False → childGraph.graph.val (some a) none := fun _ impossible => False.elim impossible
  have guard : levelActualReturnShot primitive.val.val none child=true ↔
      ∃ _a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child,False := by simp [levelActualReturnShot]
  let matrices := (selfcoreIndependentCountedAMatrixLabels h child targets body point primitive returned different).forward matrix
  exact selfcore_independent_one_child_original_core_assembly h child different targets body point m primitive returned
    core none (fun _ => False) eligible guard matrices

theorem selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (core : SelfcoreNativeChainStateCore state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
    CoreSelfcoreShape (show MarkedStrongState from
      ⟨SelfcoreNativeOneChildCarrier (Fin (size+2)) ⟨1,by omega⟩ (selfcoreLiteralNativeChainProduce levels state code).carrier,
        sumListing (subtypeListing (finListing (size+2)) (fun q => q≠⟨1,by omega⟩))
          (selfcoreLiteralNativeChainProduce levels state code).vertices,
        (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).val,
        selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) (selfcoreLiteralNativeChainProduce levels state code).point ⟨0,by omega⟩,
        (fun a => a=Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark),
        (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.1,
        (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.2⟩) := by
  have inner := selfcore_literal_WHOLE_native_chain_original_core_acceptance levels state code core
  exact selfcore_independent_counted_A_graph_original_core_acceptance ⟨0,by omega⟩ ⟨1,by omega⟩
    (finListing (size+2)) (selfcoreLiteralNativeChainProduce levels state code).vertices
    (selfcoreLiteralNativeChainProduce levels state code).point (selfcoreLiteralNativeChainProduce levels state code).mark
    primitive (selfcoreLiteralNativeChainProduce levels state code).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) inner matrix

end ReducibleFlow.Formal

