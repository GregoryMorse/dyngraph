module
public import SelfcoreNativeChainMarkValidity
public import MarkedCoreHierarchyRelabeling

@[expose] public section

/-! The ORIGINAL singleton-clean hierarchy predicate for literal chain
states, retaining every clean proper region and the physical mark. -/
namespace ReducibleFlow.Formal
open Classical

abbrev SelfcoreNativeChainStateCore {parts : Nat} (state : SelfcoreNativeChainState parts) :=
  CoreSelfcoreShape (selfcoreMarkedReturnState state.vertices state.point state.returned (fun a => a=state.mark))

theorem selfcore_literal_FS_seed_original_core_acceptance {C : Type} (parts : Nat)
    (vertices : FiniteListing C) (point : C) (graph : FlatStrongGraph C point)
    (selected : C → Prop) (nonempty : ∃ a,selected a)
    (assignment : {a : C // selected a} → Fin parts) :
    SelfcoreNativeChainStateCore (selfcoreLiteralFSChainStart parts vertices point graph selected nonempty assignment) := by
  let returned := selfcoreLiteralFSTerminalReturnGraph vertices point graph selected nonempty
  have deleted : deleteVertex returned.graph.val (some point)=
      freshSinkRelation (deleteVertex graph.val point) (fun a => a≠point ∧ selected a) := by
    funext a b
    cases a <;> cases b <;> simp [returned,selfcoreLiteralFSTerminalReturnGraph,deleteVertex,entryReturnRelation,hubRelation,freshSinkRelation]
  have flat : Acyclic (deleteVertex returned.graph.val (some point)) := by
    rw [deleted]
    exact fresh_sink_acyclic graph.property.2.1 _
  exact selfcore_native_flat_graph_original_core_shape (optionListing vertices) (some point) returned.graph flat
    (fun a => match a with | none => False | some a => a=point ∧ a≠point)

theorem selfcore_literal_Is_seed_original_core_acceptance {Q : Type} (parts : Nat)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (primitive : FlatMarkedWholeIsGraph Q h child r)
    (assignment : {a : Q // primitive.val.val.val a r} → Fin parts) :
    SelfcoreNativeChainStateCore (selfcoreLiteralIsChainStart parts h child r childDifferent returnDifferent returnNotChild vertices primitive assignment) := by
  let native := selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive
  let returned := selfcoreLiteralIsTerminalReturnGraph h child r childDifferent returnDifferent returnNotChild vertices primitive
  let old := selfcoreNativeFlatMarkedState vertices h child r primitive
  let mark : LevelReturnSurvivor Q r := ⟨child,Ne.symm returnNotChild⟩
  let new := selfcoreMarkedReturnState (subtypeListing vertices (fun a => a≠r)) (levelMarkedOldEntry native) returned (fun a => a=mark)
  let iso := levelMarkedReturnGraphIso native
  have roots : iso.forward old.header=new.header := level_marked_return_iso_entry native
  have marks : ∀ q,old.marks q ↔ new.marks (iso.forward q) := by
    intro q
    dsimp only [old,new,iso,selfcoreNativeFlatMarkedState,selfcoreMarkedReturnState,levelMarkedReturnGraphIso,GraphIso.symm]
    by_cases isReturn : q=r
    · subst q
      rw [level_return_encode_return]
      exact ⟨fun same => False.elim (returnNotChild same),False.elim⟩
    · let a : LevelReturnSurvivor Q r := ⟨q,isReturn⟩
      rw [level_return_encode_survivor r a]
      constructor
      · intro same
        exact ⟨Subtype.ext same,fun equal => childDifferent (same.symm.trans (congrArg Subtype.val equal))⟩
      · rintro ⟨same,_⟩; exact congrArg Subtype.val same
  exact marked_core_selfcore_shape_relabel old new iso roots marks
    (selfcore_actual_M_Is_WHOLE_native_graphs_original_core_acceptance vertices h child r primitive).2

theorem selfcore_native_one_child_return_original_core_relabel
    {Q C : Type} (child : Q) (point : C) (targets : FiniteListing Q) (body : FiniteListing C)
    (returned : SelfcoreTowerReturnGraph C point) (m : C)
    (core : CoreSelfcoreShape (selfcoreMarkedReturnState body point returned (fun a => a=m))) :
    CoreSelfcoreShape (selfcoreMarkedReturnState
      (subtypeListing (sumListing (subtypeListing targets (fun q => q≠child)) body)
        (fun a => selfcoreNativeOneChildLabel child a=child))
      ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩
      (selfcoreNativeOneChildReturnGraph child point body returned) (fun a => a.val=Sum.inr m)) := by
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  have roundtrip : ∀ a,Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  let iso : GraphIso returned.graph.val (selfcoreNativeOneChildReturnGraph child point body returned).graph.val := {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := roundtrip
    right_inverse := fun a => by cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
    edge_iff := fun a b => by
      change returned.graph.val a b ↔ returned.graph.val (Option.map labels.backward (Option.map labels.forward a))
        (Option.map labels.backward (Option.map labels.forward b))
      rw [roundtrip,roundtrip] }
  let root := (⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩ :
    SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child)
  have rootSame : labels.forward point=root := by
    apply Subtype.ext
    simp [labels,root,selfcoreNativeOneChildCellLabels,selfcoreNativeOneChildEntry]
  let old := selfcoreMarkedReturnState body point returned (fun a => a=m)
  let new := selfcoreMarkedReturnState
    (subtypeListing (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (fun a => selfcoreNativeOneChildLabel child a=child)) root
    (selfcoreNativeOneChildReturnGraph child point body returned) (fun a => a.val=Sum.inr m)
  have roots : iso.forward old.header=new.header := congrArg some rootSame
  have marks : ∀ a,old.marks a ↔ new.marks (iso.forward a) := by
    intro a
    cases a with
    | none => exact Iff.rfl
    | some a =>
      change (a=m ∧ a≠point) ↔ ((labels.forward a).val=Sum.inr m ∧ labels.forward a≠root)
      constructor
      · rintro ⟨same,different⟩
        refine ⟨congrArg Sum.inr same,?_⟩
        intro equal
        exact different (label_iso_injective labels (equal.trans rootSame.symm))
      · rintro ⟨same,different⟩
        have markEq : a=m := Sum.inr.inj same
        exact ⟨markEq,fun equal => different ((congrArg labels.forward equal).trans rootSame)⟩
  exact marked_core_selfcore_shape_relabel old new iso roots marks core

public theorem singletonReturnCore {C : Type} (vertices : FiniteListing C) (point : C)
    (returned : SelfcoreTowerReturnGraph C point) (one : ∀ a,a=point) (marks : C → Prop) :
    CoreSelfcoreShape (selfcoreMarkedReturnState vertices point returned marks) := by
  have flat : Acyclic (deleteVertex returned.graph.val (some point)) := by
    intro a b edge _path
    cases a with
    | some a => exact False.elim (edge.1 (congrArg some (one a)))
    | none =>
      cases b with
      | none => exact returned.graph.property.2.1 none edge.2.2
      | some b => exact False.elim (edge.2.1 (congrArg some (one b)))
  exact selfcore_native_flat_graph_original_core_shape (optionListing vertices) (some point) returned.graph flat
    (fun a => match a with | none => False | some a => marks a ∧ a≠point)

theorem selfcore_independent_one_child_original_core_assembly
    {Q C : Type} (h child : Q) (different : child≠h) (targets : FiniteListing Q)
    (body : FiniteListing C) (point m : C) (primitive : FlatMarkedWholeValidGraph Q h child)
    (returned : SelfcoreTowerReturnGraph C point)
    (core : CoreSelfcoreShape (selfcoreMarkedReturnState body point returned (fun a => a=m)))
    (ret : Option Q) (above : SelfcoreNativeOneChildCarrier Q child C → Prop)
    (eligible : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child,
      above a.val → (selfcoreNativeOneChildReturnGraph child point body returned).graph.val (some a) none)
    (guard : levelActualReturnShot primitive.val.val ret child=true ↔
      ∃ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child,above a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame
      (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (selfcore_native_one_child_ALL_entries_exact child point) ret child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
      (selfcoreNativeOneChildReturnGraph child point body returned) above eligible guard)) :
    CoreSelfcoreShape (selfcoreIndependentInflationState
      (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (selfcore_native_one_child_ALL_entries_exact child point) h
      (show StrongRootedGraph Q h from ⟨primitive.val.val,primitive.val.property.1,primitive.val.property.2.2,
        flat_root_reducible targets.elements targets.complete (primitive.val.property.1 h) primitive.val.property.2.1⟩)
      (selfcoreTowerReturnChoicesToInflationData
        (sumListing (subtypeListing targets (fun q => q≠child)) body)
        (selfcore_native_one_child_ALL_entries_exact child point)
        (selfcoreTowerExitMatricesToReturnChoices (selfcoreIndependentOneChildFrame
          (sumListing (subtypeListing targets (fun q => q≠child)) body)
          (selfcore_native_one_child_ALL_entries_exact child point) ret child
          (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
          (selfcoreNativeOneChildReturnGraph child point body returned) above eligible guard) matrices))
      (fun a => a=Sum.inr m)) := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let singleton := selfcore_native_one_child_ALL_other_cells_are_singletons child point
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  let frame := selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard
  let outer : StrongRootedGraph Q h := ⟨primitive.val.val,primitive.val.property.1,primitive.val.property.2.2,
    flat_root_reducible targets.elements targets.complete (primitive.val.property.1 h) primitive.val.property.2.1⟩
  apply selfcore_independent_return_cells_original_core_assembly vertices entryIn h outer frame matrices
    (fun a => a=Sum.inr m) (singleton h (Ne.symm different)) primitive.val.property.2.1
  · intro q _notRoot
    by_cases isChild : q=child
    · subst q
      have recovered : frame.returns child=childGraph := by
        simp [frame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
      have transported := selfcore_native_one_child_return_original_core_relabel child point targets body returned m core
      exact Eq.mpr (congrArg (fun graph => CoreSelfcoreShape (selfcoreMarkedReturnState
        (subtypeListing vertices (fun a => selfcoreNativeOneChildLabel child a=child))
        ⟨selfcoreNativeOneChildEntry child point child,entryIn child⟩ graph (fun a => a.val=Sum.inr m))) recovered) transported
    · exact singletonReturnCore (subtypeListing vertices (fun a => selfcoreNativeOneChildLabel child a=q))
        ⟨selfcoreNativeOneChildEntry child point q,entryIn q⟩ (frame.returns q)
        (fun a => Subtype.ext (singleton q isChild a.val a.property)) (fun a => a.val=Sum.inr m)
  · intro q _notRoot clean a member
    by_cases isChild : q=child
    · exact False.elim (clean (Sum.inr m) (by change child=q; exact isChild.symm) rfl)
    · exact singleton q isChild a member

end ReducibleFlow.Formal

