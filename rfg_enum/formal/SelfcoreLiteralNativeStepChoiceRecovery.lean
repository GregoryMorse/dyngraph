module
public import SelfcoreOriginalDirectFlatBranch
public import SelfcoreLiteralNativeRetainedTagRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

abbrev SelfcoreLiteralNativeStepBody (level : SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState parts) :=
  {a : SelfcoreNativeOneChildCarrier (Fin (level.size+3)) (⟨1,by omega⟩ : Fin (level.size+3)) state.carrier //
    a≠selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (level.size+3)) state.point ⟨2,by omega⟩}

noncomputable def selfcoreLiteralNativeStepActualSignature
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    (Option (SelfcoreLiteralNativeStepBody level state) → Option (SelfcoreLiteralNativeStepBody level state) → Prop) ×
      (Fin (selfcoreLiteralMLevelKey level).1 → Fin (remaining.length+1)) :=
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  ⟨next.returned.graph.val,fun source =>
    next.assignment ((selfcoreLiteralMNextTaggedShooterLabels level remaining state choice).forward (.inl source))⟩

public theorem portPrivate_SelfcoreLiteralNativeStepChoiceRecovery_actualGuard (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    standaloneValidHeaderSelfcoreReverseGuard
      (([(selfcoreLiteralMLevelKey level).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩)],
        (selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
  have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
    (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩
  have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
  have guarded := choice.snd.property
  change standaloneValidHeaderSelfcoreReverseGuard
    (([(selfcoreLiteralMLevelKey level).1,(selfcoreLiteralMLevelKey level).2.1],
      (selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
  change (selfcoreLiteralMLevelKey level).2.1=bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩) at shotKey
  rw [shotKey] at guarded
  exact guarded

theorem selfcore_literal_native_step_actual_signature_ALL_current_tag_getters
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (source : Fin (selfcoreLiteralMLevelKey level).1) :
    (selfcoreLiteralNativeStepActualSignature level remaining state choice).2 source=choice.fst source :=
  selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level remaining state choice (.inl source)

noncomputable def selfcoreLiteralNativeStepRawSourcePoint
    (level : SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState parts)
    (source : {a : state.carrier // state.returned.graph.val (some a) none}) :
    SelfcoreLiteralNativeStepBody level state :=
  ⟨.inr source.val,by
    have different : (⟨2,by omega⟩ : Fin (level.size+3))≠⟨1,by omega⟩ := by
      intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
    rw [selfcoreNativeOneChildEntry,dite_eq_right different]
    intro same; cases same⟩

noncomputable def selfcoreLiteralNativeStepRawTargetPoint
    (level : SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState parts)
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) : SelfcoreLiteralNativeStepBody level state := by
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  let nativeTarget := (selfcorePrimitiveMOutgoingTargetLabels (finListing (level.size+3)) level.graph.val.val.val child r).forward target
  refine ⟨selfcoreNativeOneChildEntry child state.point nativeTarget.val,?_⟩
  intro same
  have equal : nativeTarget.val=r :=
    (selfcore_native_one_child_ALL_entries_exact child state.point nativeTarget.val).symm.trans
      ((congrArg (selfcoreNativeOneChildLabel child) same).trans
        (selfcore_native_one_child_ALL_entries_exact child state.point r))
  exact nativeTarget.property.2 (congrArg some equal.symm)

theorem selfcore_literal_native_step_actual_signature_ALL_raw_matrix_cells
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (source : {a : state.carrier // state.returned.graph.val (some a) none})
    (target : Fin (selfcoreLiteralMLevelKey level).2.2) :
    (selfcoreLiteralNativeStepActualSignature level remaining state choice).1
      (some (selfcoreLiteralNativeStepRawSourcePoint level state source))
      (some (selfcoreLiteralNativeStepRawTargetPoint level state target)) ↔ choice.snd.val.val source target := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have cd : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have rd : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have rc : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  exact selfcore_independent_counted_M_ALL_raw_matrix_returned_body_cells_exact h child r cd rd rc
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned (remaining.length+1)
    state.assignment (remaining.map selfcoreLiteralMLevelFrame) (portPrivate_SelfcoreLiteralNativeStepChoiceRecovery_actualGuard level remaining state choice)
    choice.snd.val source target

theorem selfcore_literal_native_step_actual_signature_injective
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (first second : selfcoreLiteralNativeChainChoice level remaining state)
    (same : selfcoreLiteralNativeStepActualSignature level remaining state first=
      selfcoreLiteralNativeStepActualSignature level remaining state second) : first=second := by
  have currents : first.fst=second.fst := by
    funext source
    exact (selfcore_literal_native_step_actual_signature_ALL_current_tag_getters level remaining state first source).symm.trans
      ((congrFun (congrArg Prod.snd same) source).trans
        (selfcore_literal_native_step_actual_signature_ALL_current_tag_getters level remaining state second source))
  have matrices : first.snd=second.snd := by
    apply Subtype.ext
    apply Subtype.ext
    funext source target
    apply propext
    have cells := congrFun (congrFun (congrArg Prod.fst same)
      (some (selfcoreLiteralNativeStepRawSourcePoint level state source)))
      (some (selfcoreLiteralNativeStepRawTargetPoint level state target))
    exact (selfcore_literal_native_step_actual_signature_ALL_raw_matrix_cells level remaining state first source target).symm.trans
      ((Iff.of_eq cells).trans (selfcore_literal_native_step_actual_signature_ALL_raw_matrix_cells level remaining state second source target))
  apply Sigma.ext currents
  exact heq_of_eq matrices

end ReducibleFlow.Formal

