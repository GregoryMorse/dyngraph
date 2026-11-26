module
public import SelfcorePhysicalIsSeedNormalization
public import SelfcoreNativeSeedWholeSourceBridge

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public def swappedRows {A B : Type} : LabelIso (Sum A B) (Sum B A) where
  forward := Sum.swap
  backward := Sum.swap
  left_inverse := by intro a; cases a <;> rfl
  right_inverse := by intro a; cases a <;> rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2))
  (frames : List (List Nat × Nat)) (length : frames.length=remaining.length) (targets : Nat)

include length in
public theorem parts : remaining.length+1=frames.length+1 := congrArg (fun n => n+1) length.symm

public noncomputable def joinedRows :=
  sumListing
    (selfcorePhysicalReverseRetainedRows
      (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
      (remaining.length+1) state.assignment)
    (finListing (selfcoreLiteralMLevelKey level).1)

public noncomputable def sourceTags
    (tag : Fin (selfcoreLiteralMLevelKey level).1 → Fin (remaining.length+1)) :=
  fun a => Fin.cast (parts remaining frames length)
    (Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) tag a)

public noncomputable def actualTags (choice : selfcoreLiteralNativeChainChoice level remaining state) :=
  fun a => Fin.cast (parts remaining frames length)
    ((selfcoreLiteralNativeChainAdvance level remaining state choice).assignment a)

public noncomputable def joinedActualRows (choice : selfcoreLiteralNativeChainChoice level remaining state) :=
  (swappedRows (A := {a : {a : state.carrier // state.returned.graph.val (some a) none} //
    (state.assignment a).val<remaining.length+1}) (B := Fin (selfcoreLiteralMLevelKey level).1)).trans
    (selfcoreLiteralMNextTaggedShooterLabels level remaining state choice)

public theorem actualSourceTags (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    ∀ a,actualTags level remaining state frames length choice
      ((joinedActualRows level remaining state choice).forward a)=
      sourceTags level remaining state frames length choice.fst a := by
  intro a
  apply congrArg (Fin.cast (parts remaining frames length))
  cases a with
  | inl a => exact selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level remaining state choice (.inr a)
  | inr a => exact selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level remaining state choice (.inl a)

public noncomputable def wholeTailLabels (choice : selfcoreLiteralNativeChainChoice level remaining state) :=
  selfcorePhysicalWHOLETaggedBodyRowLabels frames
    (joinedRows level remaining state)
    (subtypeListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices
      (fun a => (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val (some a) none))
    (joinedActualRows level remaining state choice)
    (sourceTags level remaining state frames length choice.fst)
    (actualTags level remaining state frames length choice)
    (actualSourceTags level remaining state frames length choice) targets

public theorem headGuardExact :
    standaloneValidHeaderSelfcoreReverseGuard
      (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) targets)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=
    standaloneValidHeaderSelfcoreReverseGuard
      (((selfcoreLiteralMLevelKey level).1 :: [(selfcoreLiteralMLevelKey level).2.1],
        (selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1)) :=
  selfcore_native_ACTUAL_parent_aligned_previous_child_shot_guard_exact level remaining targets _

noncomputable def SelfcoreNativeStepActualWholeSourceTail :=
  (choice : selfcoreLiteralNativeChainChoice level remaining state) ×
    SelfcorePhysicalTaggedReverseBody frames _
      (subtypeListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices
        (fun a => (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val (some a) none))
      (actualTags level remaining state frames length choice) targets

noncomputable def SelfcoreSourceMatrixFirstWholeTail :=
  (_matrix : {_matrix : ExitLiftEdges (Fin (selfcoreLiteralMLevelKey level).2.2)
    {a : state.carrier // state.returned.graph.val (some a) none}
    (fun a => ¬ (state.assignment a).val<remaining.length+1) //
    standaloneValidHeaderSelfcoreReverseGuard
      (selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) targets)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true}) ×
  (tag : Fin (selfcoreLiteralMLevelKey level).1 → Fin (remaining.length+1)) ×
    SelfcorePhysicalTaggedReverseBody frames _ (joinedRows level remaining state)
      (sourceTags level remaining state frames length tag) targets

noncomputable def selfcoreNativeSourceActualStepWholeTailLabels :
    LabelIso (SelfcoreNativeStepActualWholeSourceTail level remaining state frames length targets)
      (SelfcoreSourceMatrixFirstWholeTail level remaining state frames length targets) where
  forward := fun code => ⟨⟨code.fst.snd.val,(headGuardExact level remaining state targets).symm ▸ code.fst.snd.property⟩,⟨code.fst.fst,
    (wholeTailLabels level remaining state frames length targets code.fst).backward code.snd⟩⟩
  backward := fun code =>
    let nativeMatrix := ⟨code.fst.val,(headGuardExact level remaining state targets) ▸ code.fst.property⟩
    ⟨⟨code.snd.fst,nativeMatrix⟩,
      (wholeTailLabels level remaining state frames length targets ⟨code.snd.fst,nativeMatrix⟩).forward code.snd.snd⟩
  left_inverse := by
    rintro ⟨⟨tag,matrix⟩,tail⟩
    exact congrArg (fun t => (⟨⟨tag,matrix⟩,t⟩ : SelfcoreNativeStepActualWholeSourceTail level remaining state frames length targets))
      ((wholeTailLabels level remaining state frames length targets ⟨tag,matrix⟩).right_inverse tail)
  right_inverse := by
    rintro ⟨matrix,⟨tag,tail⟩⟩
    exact congrArg (fun t => (⟨matrix,⟨tag,t⟩⟩ : SelfcoreSourceMatrixFirstWholeTail level remaining state frames length targets))
      ((wholeTailLabels level remaining state frames length targets
        ⟨tag,⟨matrix.val,(headGuardExact level remaining state targets) ▸ matrix.property⟩⟩).left_inverse tail)

theorem selfcore_native_source_actual_step_WHOLE_tail_BOTH_inverse_maps :
    (∀ code,(selfcoreNativeSourceActualStepWholeTailLabels level remaining state frames length targets).backward
      ((selfcoreNativeSourceActualStepWholeTailLabels level remaining state frames length targets).forward code)=code) ∧
    (∀ code,(selfcoreNativeSourceActualStepWholeTailLabels level remaining state frames length targets).forward
      ((selfcoreNativeSourceActualStepWholeTailLabels level remaining state frames length targets).backward code)=code) :=
  ⟨(selfcoreNativeSourceActualStepWholeTailLabels level remaining state frames length targets).left_inverse,
    (selfcoreNativeSourceActualStepWholeTailLabels level remaining state frames length targets).right_inverse⟩

theorem selfcore_native_source_actual_step_WHOLE_tail_literal_matrix_and_current_tags
    (code : SelfcoreNativeStepActualWholeSourceTail level remaining state frames length targets) :
    ((selfcoreNativeSourceActualStepWholeTailLabels level remaining state frames length targets).forward code).fst.val=code.fst.snd.val ∧
    ((selfcoreNativeSourceActualStepWholeTailLabels level remaining state frames length targets).forward code).snd.fst=code.fst.fst := ⟨rfl,rfl⟩

end
end ReducibleFlow.Formal

