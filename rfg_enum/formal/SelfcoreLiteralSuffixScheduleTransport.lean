module
public import SelfcoreLiteralCrossFrameChoiceRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_literal_equal_suffix_source_schedules_length
    (first second : List SelfcoreLiteralMLevel)
    (schedule : first.map selfcoreLiteralMLevelFrame=second.map selfcoreLiteralMLevelFrame) :
    first.length=second.length := by
  have sizes := congrArg List.length schedule
  simpa only [List.length_map] using sizes

theorem selfcore_counted_M_return_step_Fin_cast_source_schedule_eq
    {Q C : Type} {h child r : Q} {childDifferent : child≠h} {returnDifferent : h≠r} {returnNotChild : r≠child}
    {targets : FiniteListing Q} {body : FiniteListing C} {point : C}
    {primitive : FlatMarkedWholeIsGraph Q h child r} {returned : SelfcoreTowerReturnGraph C point}
    {d e : Nat} (sizes : d=e)
    {assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1)}
    {previous nextPrevious : List (List Nat × Nat)} (schedule : previous=nextPrevious)
    {accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true}
    {nextAccepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::nextPrevious)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (Fin.cast (congrArg (fun n => n+1) sizes) (assignment a)).val<e))=true}
    {matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)}
    {nextMatrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none}
      (fun a => ¬ (Fin.cast (congrArg (fun n => n+1) sizes) (assignment a)).val<e)}
    (cells : matrix.val=nextMatrix.val) :
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val=
      (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned e
        (fun a => Fin.cast (congrArg (fun n => n+1) sizes) (assignment a)) nextPrevious nextAccepted nextMatrix).graph.val := by
  cases sizes
  cases schedule
  have matrices : matrix=nextMatrix := Subtype.ext cells
  cases matrices
  rfl

noncomputable def selfcoreLiteralSuffixStateRetag
    (first second : List SelfcoreLiteralMLevel) (lengths : first.length=second.length)
    (state : SelfcoreNativeChainState (first.length+2)) : SelfcoreNativeChainState (second.length+2) :=
  ⟨state.carrier,state.vertices,state.point,state.mark,state.returned,
    fun a => Fin.cast (congrArg (fun n => n+2) lengths) (state.assignment a)⟩

section
variable (level : SelfcoreLiteralMLevel) (first second : List SelfcoreLiteralMLevel)
  (schedule : first.map selfcoreLiteralMLevelFrame=second.map selfcoreLiteralMLevelFrame)
  (state : SelfcoreNativeChainState (first.length+2))

noncomputable def selfcoreLiteralSuffixChoiceLabels :
    LabelIso (selfcoreLiteralNativeChainChoice level first state)
      (selfcoreLiteralNativeChainChoice level second
        (selfcoreLiteralSuffixStateRetag first second
          (selfcore_literal_equal_suffix_source_schedules_length first second schedule) state)) := by
  have lengths := selfcore_literal_equal_suffix_source_schedules_length first second schedule
  let next := selfcoreLiteralSuffixStateRetag first second lengths state
  have guardForward : standaloneValidHeaderSelfcoreReverseGuard
      (selfcoreLiteralMLevelFrame level::first.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<first.length+1))=
    standaloneValidHeaderSelfcoreReverseGuard
      (selfcoreLiteralMLevelFrame level::second.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)).elements
        (fun a => (next.assignment a).val<second.length+1)) := by
    change standaloneValidHeaderSelfcoreReverseGuard _ _=
      standaloneValidHeaderSelfcoreReverseGuard _
        (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
          (fun a => (state.assignment a).val<second.length+1))
    have populations := congrArg (fun n =>
      selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<n+1)) lengths
    rw [schedule]
    exact congrArg (standaloneValidHeaderSelfcoreReverseGuard (selfcoreLiteralMLevelFrame level::second.map selfcoreLiteralMLevelFrame)) populations
  refine {
    forward := fun code => ⟨fun a => Fin.cast (congrArg (fun n => n+1) lengths) (code.fst a),
      ⟨⟨code.snd.val.val,code.snd.val.property.1,?_⟩,?_⟩⟩
    backward := fun code => ⟨fun a => Fin.cast (congrArg (fun n => n+1) lengths.symm) (code.fst a),
      ⟨⟨code.snd.val.val,code.snd.val.property.1,?_⟩,?_⟩⟩
    left_inverse := ?_
    right_inverse := ?_ }
  · intro a required
    apply code.snd.val.property.2 a
    change ¬ (state.assignment a).val<second.length+1 at required
    have cutoff := congrArg (fun n => (state.assignment a).val<n+1) lengths
    exact fun small => required ((Iff.of_eq cutoff).mp small)
  · exact guardForward ▸ code.snd.property
  · intro a required
    apply code.snd.val.property.2 a
    change ¬ (state.assignment a).val<second.length+1
    have cutoff := congrArg (fun n => (state.assignment a).val<n+1) lengths
    exact fun small => required ((Iff.of_eq cutoff).mpr small)
  · exact guardForward.symm ▸ code.snd.property
  · intro code
    apply Sigma.ext
    · funext a; exact Fin.ext rfl
    · apply heq_of_eq
      apply Subtype.ext
      apply Subtype.ext
      rfl
  · intro code
    apply Sigma.ext
    · funext a; exact Fin.ext rfl
    · apply heq_of_eq
      apply Subtype.ext
      apply Subtype.ext
      rfl

theorem selfcore_literal_suffix_reindex_ALL_assignment_and_raw_matrix_values
    (code : selfcoreLiteralNativeChainChoice level first state) :
    (∀ a,((selfcoreLiteralSuffixStateRetag first second
      (selfcore_literal_equal_suffix_source_schedules_length first second schedule) state).assignment a).val=
      (state.assignment a).val) ∧
    (∀ a,(((selfcoreLiteralSuffixChoiceLabels level first second schedule state).forward code).fst a).val=(code.fst a).val) ∧
    ((selfcoreLiteralSuffixChoiceLabels level first second schedule state).forward code).snd.val.val=code.snd.val.val :=
  ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem selfcore_literal_suffix_reindex_ENTIRE_actual_advance_graph
    (code : selfcoreLiteralNativeChainChoice level first state) :
    (selfcoreLiteralNativeChainAdvance level first state code).returned.graph.val=
      (selfcoreLiteralNativeChainAdvance level second
        (selfcoreLiteralSuffixStateRetag first second
          (selfcore_literal_equal_suffix_source_schedules_length first second schedule) state)
        ((selfcoreLiteralSuffixChoiceLabels level first second schedule state).forward code)).returned.graph.val := by
  have lengths := selfcore_literal_equal_suffix_source_schedules_length first second schedule
  simp only [selfcoreLiteralNativeChainAdvance,selfcoreLiteralSuffixStateRetag,selfcoreLiteralSuffixChoiceLabels]
  exact selfcore_counted_M_return_step_Fin_cast_source_schedule_eq (congrArg (fun n => n+1) lengths) schedule rfl

theorem selfcore_literal_suffix_reindex_ALL_actual_next_minimum_values
    (code : selfcoreLiteralNativeChainChoice level first state)
    (a : {a : (selfcoreLiteralNativeChainAdvance level first state code).carrier //
      (selfcoreLiteralNativeChainAdvance level first state code).returned.graph.val (some a) none})
    (b : {b : (selfcoreLiteralNativeChainAdvance level second
      (selfcoreLiteralSuffixStateRetag first second (selfcore_literal_equal_suffix_source_schedules_length first second schedule) state)
      ((selfcoreLiteralSuffixChoiceLabels level first second schedule state).forward code)).carrier //
      (selfcoreLiteralNativeChainAdvance level second
        (selfcoreLiteralSuffixStateRetag first second (selfcore_literal_equal_suffix_source_schedules_length first second schedule) state)
        ((selfcoreLiteralSuffixChoiceLabels level first second schedule state).forward code)).returned.graph.val (some b) none})
    (same : a.val=b.val) :
    ((selfcoreLiteralNativeChainAdvance level first state code).assignment a).val=
      ((selfcoreLiteralNativeChainAdvance level second
        (selfcoreLiteralSuffixStateRetag first second (selfcore_literal_equal_suffix_source_schedules_length first second schedule) state)
        ((selfcoreLiteralSuffixChoiceLabels level first second schedule state).forward code)).assignment b).val := by
  let lengths := selfcore_literal_equal_suffix_source_schedules_length first second schedule
  let next := selfcoreLiteralSuffixStateRetag first second lengths state
  let shifted := (selfcoreLiteralSuffixChoiceLabels level first second schedule state).forward code
  let firstRows := selfcoreLiteralMNextTaggedShooterLabels level first state code
  let secondRows := selfcoreLiteralMNextTaggedShooterLabels level second next shifted
  generalize position : firstRows.backward a=slot
  have recovered := firstRows.right_inverse a
  rw [position] at recovered
  cases slot with
  | inl current =>
    have physical : (firstRows.forward (.inl current)).val=(secondRows.forward (.inl current)).val := by
      apply Subtype.ext
      rfl
    have matched : b=secondRows.forward (.inl current) :=
      Subtype.ext (same.symm.trans ((congrArg Subtype.val recovered).symm.trans physical))
    have firstTag := selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level first state code (.inl current)
    have secondTag := selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level second next shifted (.inl current)
    rw [← recovered,matched]
    exact (congrArg Fin.val firstTag).trans (congrArg Fin.val secondTag).symm
  | inr retained =>
    have inNext : (next.assignment retained.val).val<second.length+1 :=
      (Iff.of_eq (congrArg (fun n => (state.assignment retained.val).val<n+1) lengths)).mp retained.property
    let nextRetained := (⟨retained.val,inNext⟩ : {a : {a : next.carrier // next.returned.graph.val (some a) none} // (next.assignment a).val<second.length+1})
    have physical : (firstRows.forward (.inr retained)).val=(secondRows.forward (.inr nextRetained)).val := by
      apply Subtype.ext
      rfl
    have matched : b=secondRows.forward (.inr nextRetained) :=
      Subtype.ext (same.symm.trans ((congrArg Subtype.val recovered).symm.trans physical))
    have firstTag := selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level first state code (.inr retained)
    have secondTag := selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level second next shifted (.inr nextRetained)
    rw [← recovered,matched]
    exact (congrArg Fin.val firstTag).trans (congrArg Fin.val secondTag).symm

noncomputable def selfcoreLiteralSuffixAdvanceCastBack
    (code : selfcoreLiteralNativeChainChoice level first state) : SelfcoreNativeChainState (first.length+1) :=
  let lengths := selfcore_literal_equal_suffix_source_schedules_length first second schedule
  let next := selfcoreLiteralSuffixStateRetag first second lengths state
  let shifted := (selfcoreLiteralSuffixChoiceLabels level first second schedule state).forward code
  let out := selfcoreLiteralNativeChainAdvance level second next shifted
  selfcoreNativeSeedRetag out (first.length+1)
    (fun a => Fin.cast (congrArg (fun n => n+1) lengths.symm) (out.assignment a))

noncomputable def selfcoreLiteralSuffixActualAdvanceTaggedIso
    (code : selfcoreLiteralNativeChainChoice level first state) :
    SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainAdvance level first state code)
      (selfcoreLiteralSuffixAdvanceCastBack level first second schedule state code) := by
  have graphs := selfcore_literal_suffix_reindex_ENTIRE_actual_advance_graph level first second schedule state code
  let graph : GraphIso (selfcoreLiteralNativeChainAdvance level first state code).returned.graph.val
      (selfcoreLiteralSuffixAdvanceCastBack level first second schedule state code).returned.graph.val :=
    ⟨id,id,fun _ => rfl,fun _ => rfl,fun a b => Iff.of_eq (congrFun (congrFun graphs a) b)⟩
  have fresh : graph.forward none=none := rfl
  refine ⟨graph,fresh,rfl,rfl,?_⟩
  intro a
  apply Fin.ext
  have coordinates := selfcore_return_iso_shooter_ALL_forward_physical_coordinates graph fresh a
  have values : a.val=((selfcoreReturnIsoShooterLabels graph fresh).forward a).val :=
    Option.some.inj coordinates
  exact (selfcore_literal_suffix_reindex_ALL_actual_next_minimum_values level first second schedule state code a
    ((selfcoreReturnIsoShooterLabels graph fresh).forward a) values).symm

end
end ReducibleFlow.Formal

