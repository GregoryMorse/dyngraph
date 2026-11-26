module
public import SelfcoreNativeSeedWholeSourceBridge

@[expose] public section

/-! Actual native chains include the final A matrix. The source boundary
uses the literal complete parent schedule, with only the lossless Fin length
conversion needed to express its assignments on the physical native rows. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreNativeSourceHeadDegree : List SelfcoreLiteralMLevel → Nat → Nat
  | [],degree => degree
  | level::_,_degree => (selfcoreLiteralMLevelKey level).2.2

noncomputable def selfcoreNativeSourceRestFrames : List SelfcoreLiteralMLevel → Nat → List (List Nat × Nat)
  | [],_degree => []
  | level::remaining,degree =>
    (selfcoreNativeMSourceRow level,selfcoreNativeSourceHeadDegree remaining degree)::selfcoreNativeSourceRestFrames remaining degree

theorem selfcore_native_source_rest_frames_complete_parent_schedule
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel) (degree : Nat) :
  selfcoreNativeSourceRestFrames (level::remaining) degree=
    selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) degree := by
  induction remaining generalizing level with
  | nil => rfl
  | cons parent remaining ih =>
    change (selfcoreNativeMSourceRow level,(selfcoreLiteralMLevelKey parent).2.2)::
      selfcoreNativeSourceRestFrames (parent::remaining) degree=_
    rw [ih]
    rfl

theorem selfcore_native_source_parent_schedule_length
    (levels : List SelfcoreLiteralMLevel) (row : List Nat) (degree : Nat) :
  (selfcoreNativeChainParentAlignedSchedule levels row degree).length=levels.length+1 := by
  induction levels generalizing row with
  | nil => rfl
  | cons level remaining ih =>
    simp only [selfcoreNativeChainParentAlignedSchedule,List.length_cons,ih]

theorem selfcore_native_source_rest_frames_length (levels : List SelfcoreLiteralMLevel) (degree : Nat) :
  (selfcoreNativeSourceRestFrames levels degree).length=levels.length := by
  cases levels with
  | nil => rfl
  | cons level remaining =>
    rw [selfcore_native_source_rest_frames_complete_parent_schedule]
    exact selfcore_native_source_parent_schedule_length remaining (selfcoreNativeMSourceRow level) degree

public noncomputable def rows {parts : Nat} (state : SelfcoreNativeChainState parts) :=
  subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)

public noncomputable def sourceAssignment (levels : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (levels.length+1)) (degree : Nat) :
    {a : state.carrier // state.returned.graph.val (some a) none} →
      Fin ((selfcoreNativeSourceRestFrames levels degree).length+1) :=
  fun a => ⟨(state.assignment a).val,by rw [selfcore_native_source_rest_frames_length]; exact (state.assignment a).isLt⟩

noncomputable def SelfcoreActualNativeSourceBody
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1)) (degree : Nat) : Type :=
  SelfcorePhysicalTaggedReverseBody (selfcoreNativeSourceRestFrames levels degree) _ (rows state)
    (sourceAssignment levels state degree) (selfcoreNativeSourceHeadDegree levels degree)

noncomputable def SelfcoreLiteralNativeWholeMatrixCode
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1)) (degree : Nat) : Type :=
  (code : SelfcoreLiteralNativeChainCode levels state) ×
    ExitLiftEdges (Fin degree)
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)

noncomputable def selfcoreSourceNativeWholeChainEmptyLabels
    (state : SelfcoreNativeChainState 1) (degree : Nat) :
  LabelIso (SelfcoreActualNativeSourceBody [] state degree)
    (SelfcoreLiteralNativeWholeMatrixCode [] state degree) := by
  let matrices := selfcoreActualSourceFinalAMatrixLabels (rows state) (sourceAssignment [] state degree) state
    (⟨id,id,fun _ => rfl,fun _ => rfl⟩) degree
  exact {
    forward := fun code => ⟨code.snd,matrices.forward code.fst⟩
    backward := fun code => ⟨matrices.backward code.snd,code.fst⟩
    left_inverse := by
      rintro ⟨matrix,tail⟩
      exact congrArg (fun m => (⟨m,tail⟩ : SelfcoreActualNativeSourceBody [] state degree)) (matrices.left_inverse matrix)
    right_inverse := by
      rintro ⟨tail,matrix⟩
      exact congrArg (fun m => (⟨tail,m⟩ : SelfcoreLiteralNativeWholeMatrixCode [] state degree)) (matrices.right_inverse matrix) }

public noncomputable def sourceMatrix (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2)) (degree : Nat) : Type :=
  {_matrix : ExitLiftEdges (Fin (selfcoreLiteralMLevelKey level).2.2)
    {a : state.carrier // state.returned.graph.val (some a) none}
    (fun a => ¬ (state.assignment a).val<(selfcoreNativeSourceRestFrames remaining degree).length+1) //
    standaloneValidHeaderSelfcoreReverseGuard (selfcoreNativeSourceRestFrames (level::remaining) degree)
      (selectionSize (rows state).elements
        (fun a => (state.assignment a).val<(selfcoreNativeSourceRestFrames remaining degree).length+1))=true}

public noncomputable def sourceChoice (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2)) (degree : Nat) : Type :=
  (_tag : Fin (selfcoreLiteralMLevelKey level).1 → Fin ((selfcoreNativeSourceRestFrames remaining degree).length+1)) ×
    sourceMatrix level remaining state degree

public noncomputable def tagLabels (q : Nat) (remaining : List SelfcoreLiteralMLevel) (degree : Nat) :
  LabelIso (Fin q → Fin ((selfcoreNativeSourceRestFrames remaining degree).length+1))
    (Fin q → Fin (remaining.length+1)) where
  forward := fun tag a => ⟨(tag a).val,by rw [← selfcore_native_source_rest_frames_length remaining degree]; exact (tag a).isLt⟩
  backward := fun tag a => ⟨(tag a).val,by rw [selfcore_native_source_rest_frames_length]; exact (tag a).isLt⟩
  left_inverse := fun tag => by funext a; exact Fin.ext rfl
  right_inverse := fun tag => by funext a; exact Fin.ext rfl

public noncomputable def shiftChoiceLabels (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2)) (degree : Nat) :
  LabelIso (sourceChoice level remaining state degree) (selfcoreLiteralNativeChainChoice level remaining state) := by
  let tag := tagLabels (selfcoreLiteralMLevelKey level).1 remaining degree
  let rowLabels : LabelIso {a : state.carrier // state.returned.graph.val (some a) none}
      {a : state.carrier // state.returned.graph.val (some a) none} := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  let matrices := selfcoreExitMatrixRowRelabel (T := Fin (selfcoreLiteralMLevelKey level).2.2) rowLabels
    (fun a => ¬ (state.assignment a).val<(selfcoreNativeSourceRestFrames remaining degree).length+1)
    (fun a => ¬ (state.assignment a).val<remaining.length+1)
    (fun a => by rw [selfcore_native_source_rest_frames_length]; rfl)
  have counts : selectionSize (rows state).elements
      (fun a => (state.assignment a).val<(selfcoreNativeSourceRestFrames remaining degree).length+1)=
      selectionSize (rows state).elements (fun a => (state.assignment a).val<remaining.length+1) := by
    rw [selfcore_native_source_rest_frames_length]
  have guards : standaloneValidHeaderSelfcoreReverseGuard (selfcoreNativeSourceRestFrames (level::remaining) degree)
      (selectionSize (rows state).elements
        (fun a => (state.assignment a).val<(selfcoreNativeSourceRestFrames remaining degree).length+1))=
    standaloneValidHeaderSelfcoreReverseGuard (selfcoreLiteralMLevelFrame level::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (rows state).elements (fun a => (state.assignment a).val<remaining.length+1)) := by
    rw [selfcore_native_source_rest_frames_complete_parent_schedule,
      selfcore_native_ACTUAL_parent_aligned_previous_child_shot_guard_exact,counts]
  let qualified := markedSubtypeLabels matrices
    (fun _ => standaloneValidHeaderSelfcoreReverseGuard (selfcoreNativeSourceRestFrames (level::remaining) degree)
      (selectionSize (rows state).elements
        (fun a => (state.assignment a).val<(selfcoreNativeSourceRestFrames remaining degree).length+1))=true)
    (fun _ => standaloneValidHeaderSelfcoreReverseGuard (selfcoreLiteralMLevelFrame level::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (rows state).elements (fun a => (state.assignment a).val<remaining.length+1))=true)
    (fun _ => Iff.of_eq (congrArg (fun bit : Bool => bit=true) guards.symm))
  exact {
    forward := fun choice => ⟨tag.forward choice.fst,qualified.forward choice.snd⟩
    backward := fun choice => ⟨tag.backward choice.fst,qualified.backward choice.snd⟩
    left_inverse := by
      rintro ⟨assignment,matrix⟩
      exact (congrArg (fun a => (⟨a,qualified.backward (qualified.forward matrix)⟩ : sourceChoice level remaining state degree))
        (tag.left_inverse assignment)).trans
        (congrArg (fun m => (⟨assignment,m⟩ : sourceChoice level remaining state degree)) (qualified.left_inverse matrix))
    right_inverse := by
      rintro ⟨assignment,matrix⟩
      exact (congrArg (fun a => (⟨a,qualified.forward (qualified.backward matrix)⟩ : selfcoreLiteralNativeChainChoice level remaining state))
        (tag.right_inverse assignment)).trans
        (congrArg (fun m => (⟨assignment,m⟩ : selfcoreLiteralNativeChainChoice level remaining state)) (qualified.right_inverse matrix)) }

public noncomputable def tailBody (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2)) (degree : Nat)
    (choice : sourceChoice level remaining state degree) : Type :=
  let d := (selfcoreNativeSourceRestFrames remaining degree).length+1
  let first := sourceAssignment (level::remaining) state degree
  let old := selfcorePhysicalReverseRetainedRows (rows state) d first
  SelfcorePhysicalTaggedReverseBody (selfcoreNativeSourceRestFrames remaining degree) _
    (sumListing old (finListing (selfcoreLiteralMLevelKey level).1))
    (Sum.elim (selfcorePhysicalReverseRetainedAssignment d first) choice.fst)
    (selfcoreNativeSourceHeadDegree remaining degree)

public noncomputable def tailBodyLabels (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2)) (degree : Nat)
    (choice : sourceChoice level remaining state degree) :
  LabelIso (tailBody level remaining state degree choice)
    (SelfcoreActualNativeSourceBody remaining
      (selfcoreLiteralNativeChainAdvance level remaining state ((shiftChoiceLabels level remaining state degree).forward choice)) degree) := by
  let d := (selfcoreNativeSourceRestFrames remaining degree).length+1
  let first := sourceAssignment (level::remaining) state degree
  let nativeChoice := (shiftChoiceLabels level remaining state degree).forward choice
  let next := selfcoreLiteralNativeChainAdvance level remaining state nativeChoice
  let oldLabels : LabelIso {a : {a : state.carrier // state.returned.graph.val (some a) none} // (first a).val<d}
      {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1} :=
    markedSubtypeLabels (⟨id,id,fun _ => rfl,fun _ => rfl⟩)
      (fun a => (first a).val<d) (fun a => (state.assignment a).val<remaining.length+1)
      (fun a => by
        change (state.assignment a).val<remaining.length+1 ↔
          (state.assignment a).val<(selfcoreNativeSourceRestFrames remaining degree).length+1
        rw [selfcore_native_source_rest_frames_length])
  let merged : LabelIso
      (Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} // (first a).val<d}
        (Fin (selfcoreLiteralMLevelKey level).1))
      (Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1}
        (Fin (selfcoreLiteralMLevelKey level).1)) := {
    forward := fun a => match a with | .inl a => .inl (oldLabels.forward a) | .inr a => .inr a
    backward := fun a => match a with | .inl a => .inl (oldLabels.backward a) | .inr a => .inr a
    left_inverse := by intro a; cases a <;> simp only [oldLabels.left_inverse]
    right_inverse := by intro a; cases a <;> simp only [oldLabels.right_inverse] }
  let labels := merged.trans (selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state nativeChoice)
  let tags := Sum.elim (selfcorePhysicalReverseRetainedAssignment d first) choice.fst
  have assignments : ∀ a,(sourceAssignment remaining next degree) (labels.forward a)=tags a := by
    intro a
    apply Fin.ext
    change (next.assignment (labels.forward a)).val=(tags a).val
    have exactTags := selfcore_actual_M_SOURCE_ordered_ALL_next_shooter_assignments_exact
      level remaining state nativeChoice (merged.forward a)
    have values := congrArg (fun tag : Fin (remaining.length+1) => tag.val) exactTags
    cases a with
    | inl a => exact values
    | inr a => exact values
  exact selfcorePhysicalWHOLETaggedBodyRowLabels (selfcoreNativeSourceRestFrames remaining degree)
    (sumListing (selfcorePhysicalReverseRetainedRows (rows state) d first) (finListing (selfcoreLiteralMLevelKey level).1))
    (rows next) labels tags (sourceAssignment remaining next degree) assignments
    (selfcoreNativeSourceHeadDegree remaining degree)

public noncomputable def sourceBodySplit (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2)) (degree : Nat) :
  LabelIso (SelfcoreActualNativeSourceBody (level::remaining) state degree)
    ((choice : sourceChoice level remaining state degree) × tailBody level remaining state degree choice) where
  forward := fun body => ⟨⟨body.snd.fst,body.fst⟩,body.snd.snd⟩
  backward := fun body => ⟨body.fst.snd,⟨body.fst.fst,body.snd⟩⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def selfcoreSourceNativeWholeChainStepLabels (level : SelfcoreLiteralMLevel)
    (remaining : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (remaining.length+2)) (degree : Nat) :
  LabelIso (SelfcoreActualNativeSourceBody (level::remaining) state degree)
    ((choice : selfcoreLiteralNativeChainChoice level remaining state) ×
      SelfcoreActualNativeSourceBody remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) degree) :=
  (sourceBodySplit level remaining state degree).trans
    ((sigmaFiberwiseLabels _ _ (tailBodyLabels level remaining state degree)).trans
      (dependentSigmaReindexLabels (shiftChoiceLabels level remaining state degree)
        (fun choice => SelfcoreActualNativeSourceBody remaining
          (selfcoreLiteralNativeChainAdvance level remaining state choice) degree)))

noncomputable def selfcoreSourceNativeWHOLEChainMatrixLabels :
    (levels : List SelfcoreLiteralMLevel) → (state : SelfcoreNativeChainState (levels.length+1)) → (degree : Nat) →
    LabelIso (SelfcoreActualNativeSourceBody levels state degree) (SelfcoreLiteralNativeWholeMatrixCode levels state degree)
  | [],state,degree => selfcoreSourceNativeWholeChainEmptyLabels state degree
  | level::remaining,state,degree => by
    let step := selfcoreSourceNativeWholeChainStepLabels level remaining state degree
    let recursive := sigmaFiberwiseLabels _ _
      (fun choice => selfcoreSourceNativeWHOLEChainMatrixLabels remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) degree)
    let flatten : LabelIso
        ((choice : selfcoreLiteralNativeChainChoice level remaining state) ×
          SelfcoreLiteralNativeWholeMatrixCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) degree)
        (SelfcoreLiteralNativeWholeMatrixCode (level::remaining) state degree) := {
      forward := fun body => ⟨⟨body.fst,body.snd.fst⟩,body.snd.snd⟩
      backward := fun body => ⟨body.fst.fst,⟨body.fst.snd,body.snd⟩⟩
      left_inverse := fun _ => rfl
      right_inverse := fun _ => rfl }
    exact step.trans (recursive.trans flatten)
termination_by structural levels => levels

theorem selfcore_source_native_WHOLE_chain_ALL_first_tags_and_matrix_cells_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2)) (degree : Nat)
    (source : SelfcoreActualNativeSourceBody (level::remaining) state degree) :
  let native := (selfcoreSourceNativeWHOLEChainMatrixLabels (level::remaining) state degree).forward source
  (∀ a,(native.fst.fst.fst a).val=(source.snd.fst a).val) ∧
    ∀ row target,native.fst.fst.snd.val.val row target=source.fst.val.val row target := by
  constructor
  · intro a; rfl
  · intro row target; rfl

noncomputable def SelfcoreLiteralNativeSeedWholeMatrixCode {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (degree : Nat) : Type :=
  (assignment : {a : seed.carrier // seed.returned.graph.val (some a) none} → Fin (levels.length+1)) ×
    SelfcoreLiteralNativeWholeMatrixCode levels (selfcoreNativeSeedRetag seed (levels.length+1) assignment) degree

public noncomputable def seedAssignmentLabels {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (degree : Nat) :
  LabelIso ({a : seed.carrier // seed.returned.graph.val (some a) none} →
      Fin ((selfcoreNativeSourceRestFrames levels degree).length+1))
    ({a : seed.carrier // seed.returned.graph.val (some a) none} → Fin (levels.length+1)) where
  forward := fun assignment a => ⟨(assignment a).val,by
    rw [← selfcore_native_source_rest_frames_length levels degree]; exact (assignment a).isLt⟩
  backward := fun assignment a => ⟨(assignment a).val,by
    rw [selfcore_native_source_rest_frames_length]; exact (assignment a).isLt⟩
  left_inverse := fun _ => by funext a; exact Fin.ext rfl
  right_inverse := fun _ => by funext a; exact Fin.ext rfl

public noncomputable def normalizedSeedLabels {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (degree : Nat) :
  LabelIso (SelfcoreNativeSeedAlignedWholeSourceCode levels seed degree)
    (SelfcoreNativeSeedWholeSourceCode seed (selfcoreNativeSourceRestFrames levels degree)
      (selfcoreNativeSourceHeadDegree levels degree)) := by
  cases levels with
  | nil => exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  | cons level remaining =>
    rw [selfcore_native_source_rest_frames_complete_parent_schedule]
    exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩

noncomputable def selfcoreSourceNativeWHOLESeedChainMatrixLabels {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (degree : Nat) :
  LabelIso (SelfcoreNativeSeedAlignedWholeSourceCode levels seed degree)
    (SelfcoreLiteralNativeSeedWholeMatrixCode levels seed degree) := by
  let assignments := seedAssignmentLabels levels seed degree
  let physical := fun assignment => selfcorePhysicalWHOLETaggedBodyRowLabels
    (selfcoreNativeSourceRestFrames levels degree) (rows seed)
    (rows (selfcoreNativeSeedRetag seed (levels.length+1) (assignments.forward assignment)))
    (⟨id,id,fun _ => rfl,fun _ => rfl⟩) assignment
    (sourceAssignment levels (selfcoreNativeSeedRetag seed (levels.length+1) (assignments.forward assignment)) degree)
    (fun _ => Fin.ext rfl) (selfcoreNativeSourceHeadDegree levels degree)
  let normalized := normalizedSeedLabels levels seed degree
  let rowFrames := sigmaFiberwiseLabels _ _ physical
  let reindex := dependentSigmaReindexLabels assignments
    (fun assignment => SelfcoreActualNativeSourceBody levels
      (selfcoreNativeSeedRetag seed (levels.length+1) assignment) degree)
  let native := sigmaFiberwiseLabels _ _ (fun assignment => selfcoreSourceNativeWHOLEChainMatrixLabels levels
    (selfcoreNativeSeedRetag seed (levels.length+1) assignment) degree)
  exact normalized.trans (rowFrames.trans (reindex.trans native))

noncomputable def selfcoreLiteralNativeSeedWholeMatrixCodeListing {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (degree : Nat) :
    FiniteListing (SelfcoreLiteralNativeSeedWholeMatrixCode levels seed degree) := by
  let labels := selfcoreSourceNativeWHOLESeedChainMatrixLabels levels seed degree
  let source := selfcoreNativeSeedAlignedWholeSourceCodeListing levels seed degree
  exact listingFromCover (source.elements.map labels.forward) (fun code =>
    List.mem_map.mpr ⟨labels.backward code,source.complete _,labels.right_inverse code⟩)

theorem selfcore_actual_NATIVE_WHOLE_seed_chain_final_A_literal_raw_fsum_count {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts)
    (terminalTail : List Nat) (degree : Nat) :
  (finiteCardinality ⟨selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed degree⟩ : Int)=
    standaloneValidHeaderSelfcoreFsumRaw
      (selfcoreNativeChainSourceHistory levels ((rows seed).elements.length::terminalTail))
      (selfcoreNativeChainSourceDegrees levels degree) := by
  let labels := selfcoreSourceNativeWHOLESeedChainMatrixLabels levels seed degree
  have count := cardinality_bijection ⟨selfcoreNativeSeedAlignedWholeSourceCodeListing levels seed degree⟩
    ⟨selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed degree⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (congrArg (fun n : Nat => (n : Int)) count.symm).trans
    (selfcore_actual_NATIVE_seed_WHOLE_literal_parent_schedule_fsum_count levels seed terminalTail degree)

theorem selfcore_actual_NATIVE_WHOLE_seed_chain_final_A_literal_packed_fsum_count {parts : Nat}
    (n : Nat) (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts)
    (terminalTail : List Nat) (degree : Nat)
    (budget : (rows seed).elements.length+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
  (finiteCardinality ⟨selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed degree⟩ : Int)=
    standaloneValidHeaderSelfcoreFsumPacked (n+1)
      (selfcoreNativeChainSourceHistory levels ((rows seed).elements.length::terminalTail))
      (selfcoreNativeChainSourceDegrees levels degree) := by
  let labels := selfcoreSourceNativeWHOLESeedChainMatrixLabels levels seed degree
  have count := cardinality_bijection ⟨selfcoreNativeSeedAlignedWholeSourceCodeListing levels seed degree⟩
    ⟨selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed degree⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (congrArg (fun k : Nat => (k : Int)) count.symm).trans
    (selfcore_actual_NATIVE_seed_WHOLE_literal_parent_schedule_packed_count n levels seed terminalTail degree budget)

noncomputable def selfcoreLiteralSOURCE_NATIVE_WHOLESeedChainMatrixLabels {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts)
    (terminalTail : List Nat) (degree : Nat) :
  LabelIso (SelfcorePhysicalReverseCode
      (selfcoreNativeChainParentAlignedSchedule levels ((rows seed).elements.length::terminalTail) degree)
      (Fin 0) (finListing 0) (fun a => Fin.elim0 a))
    (SelfcoreLiteralNativeSeedWholeMatrixCode levels seed degree) :=
  (selfcoreNativeSeedAlignedWHOLESourceLabels levels seed terminalTail degree).trans
    (selfcoreSourceNativeWHOLESeedChainMatrixLabels levels seed degree)

end ReducibleFlow.Formal

