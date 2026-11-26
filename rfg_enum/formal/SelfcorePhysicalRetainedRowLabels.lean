module
public import SelfcoreActualGuardedParentChoicePort

@[expose] public section

/-! Retained source/native physical rows preserve BOTH carrier maps and the
actual reduced assignment. This is the complete continuation boundary, not
just equality of histogram counts. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcorePhysicalRetainedRowLabels {S R : Type}
    (labels : LabelIso S R) (d : Nat)
    (first : S → Fin (d+1)) (second : R → Fin (d+1))
    (assignments : ∀ a,second (labels.forward a)=first a) :
  LabelIso {a : S // (first a).val<d} {a : R // (second a).val<d} :=
  markedSubtypeLabels labels _ _ (fun a => by rw [assignments a])

theorem selfcore_physical_retained_ALL_reduced_assignments_exact {S R : Type}
    (labels : LabelIso S R) (d : Nat)
    (first : S → Fin (d+1)) (second : R → Fin (d+1))
    (assignments : ∀ a,second (labels.forward a)=first a) (a : {a : S // (first a).val<d}) :
  selfcorePhysicalReverseRetainedAssignment d second
      ((selfcorePhysicalRetainedRowLabels labels d first second assignments).forward a)=
    selfcorePhysicalReverseRetainedAssignment d first a := by
  apply Fin.ext
  change (second (labels.forward a.val)).val=(first a.val).val
  exact congrArg (fun tag : Fin (d+1) => tag.val) (assignments a.val)

noncomputable def selfcoreLiteralMSourceNativeRetainedRowLabels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let tags := Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst
  LabelIso {a : Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} //
        (state.assignment a).val<remaining.length+1} (Fin (selfcoreLiteralMLevelKey level).1) // (tags a).val<remaining.length}
    {a : {a : next.carrier // next.returned.graph.val (some a) none} // (next.assignment a).val<remaining.length} := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  exact selfcorePhysicalRetainedRowLabels (selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice)
    remaining.length (Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst)
    next.assignment (selfcore_actual_M_SOURCE_ordered_ALL_next_shooter_assignments_exact level remaining state choice)

theorem selfcore_actual_M_SOURCE_NATIVE_ALL_retained_continuation_assignments_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (a : {a : Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} //
        (state.assignment a).val<remaining.length+1} (Fin (selfcoreLiteralMLevelKey level).1) //
      (Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst a).val<remaining.length}) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  selfcorePhysicalReverseRetainedAssignment remaining.length next.assignment
      ((selfcoreLiteralMSourceNativeRetainedRowLabels level remaining state choice).forward a)=
    selfcorePhysicalReverseRetainedAssignment remaining.length
      (Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst) a := by
  exact selfcore_physical_retained_ALL_reduced_assignments_exact
    (selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice) remaining.length _ _
    (selfcore_actual_M_SOURCE_ordered_ALL_next_shooter_assignments_exact level remaining state choice) a

end ReducibleFlow.Formal

