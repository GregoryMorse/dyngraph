module
public import SelfcorePhysicalTaggedReverseCodes

@[expose] public section

/-! Source descendant/current row order transports losslessly to ACTUAL
native shooter rows. Parent target slots keep their incidence orientation. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreExitMatrixRowRelabel {S R T : Type}
    (labels : LabelIso S R) (first : S → Prop) (second : R → Prop)
    (required : ∀ a,second (labels.forward a) ↔ first a) :
    LabelIso (ExitLiftEdges T S first) (ExitLiftEdges T R second) where
  forward := fun matrix => ⟨fun a t => matrix.val (labels.backward a) t,by
    constructor
    · intro t
      obtain ⟨a,edge⟩ := matrix.property.1 t
      exact ⟨labels.forward a,by simpa only [labels.left_inverse] using edge⟩
    · intro a mandatory
      have old : first (labels.backward a) := (required (labels.backward a)).mp
        (by simpa only [labels.right_inverse] using mandatory)
      exact matrix.property.2 (labels.backward a) old⟩
  backward := fun matrix => ⟨fun a t => matrix.val (labels.forward a) t,by
    constructor
    · intro t
      obtain ⟨a,edge⟩ := matrix.property.1 t
      exact ⟨labels.backward a,by simpa only [labels.right_inverse] using edge⟩
    · intro a mandatory
      exact matrix.property.2 (labels.forward a) ((required a).mpr mandatory)⟩
  left_inverse := fun matrix => Subtype.ext (by funext a t; simp only [labels.left_inverse])
  right_inverse := fun matrix => Subtype.ext (by funext a t; simp only [labels.right_inverse])

noncomputable def selfcoreLiteralMSourceOrderedNextShooterLabels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  LabelIso (Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} //
      (state.assignment a).val<remaining.length+1} (Fin (selfcoreLiteralMLevelKey level).1))
    {a : next.carrier // next.returned.graph.val (some a) none} := by
  let labels := selfcoreLiteralMNextTaggedShooterLabels level remaining state choice
  let swap := fun a : Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} //
      (state.assignment a).val<remaining.length+1} (Fin (selfcoreLiteralMLevelKey level).1) =>
    match a with | .inl a => Sum.inr a | .inr a => Sum.inl a
  let backSwap := fun a : Sum (Fin (selfcoreLiteralMLevelKey level).1)
      {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1} =>
    match a with | .inl a => Sum.inr a | .inr a => Sum.inl a
  exact {
    forward := fun a => labels.forward (swap a)
    backward := fun a => backSwap (labels.backward a)
    left_inverse := fun a => by rw [labels.left_inverse]; cases a <;> rfl
    right_inverse := fun a => by
      change labels.forward (swap (backSwap (labels.backward a)))=a
      have roundtrip : ∀ v,swap (backSwap v)=v := by intro v; cases v <;> rfl
      rw [roundtrip,labels.right_inverse] }

theorem selfcore_actual_M_SOURCE_ordered_ALL_next_shooter_assignments_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (source : Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} //
      (state.assignment a).val<remaining.length+1} (Fin (selfcoreLiteralMLevelKey level).1)) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  next.assignment ((selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice).forward source)=
    Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst source := by
  cases source with
  | inl a => exact selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level remaining state choice (.inr a)
  | inr a => exact selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments level remaining state choice (.inl a)

noncomputable def selfcoreLiteralMSourceOrderedNextMatrixLabels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (targets cut : Nat) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  LabelIso (ExitLiftEdges (Fin targets)
    (Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1}
      (Fin (selfcoreLiteralMLevelKey level).1))
    (fun a => ¬ (Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst a).val<cut))
    (ExitLiftEdges (Fin targets) {a : next.carrier // next.returned.graph.val (some a) none}
      (fun a => ¬ (next.assignment a).val<cut)) := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let labels := selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice
  exact selfcoreExitMatrixRowRelabel labels _ _ (fun a => by
    rw [selfcore_actual_M_SOURCE_ordered_ALL_next_shooter_assignments_exact])

theorem selfcore_actual_M_SOURCE_matrix_ALL_native_row_target_cells_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (targets cut : Nat)
    (matrix : ExitLiftEdges (Fin targets)
      (Sum {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1}
        (Fin (selfcoreLiteralMLevelKey level).1))
      (fun a => ¬ (Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst a).val<cut)) :
  ∀ source target,
    ((selfcoreLiteralMSourceOrderedNextMatrixLabels level remaining state choice targets cut).forward matrix).val
      ((selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice).forward source) target=
      matrix.val source target := by
  intro source target
  change matrix.val ((selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice).backward
    ((selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice).forward source)) target=matrix.val source target
  rw [(selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice).left_inverse]

theorem selfcore_actual_M_SOURCE_optional_mandatory_row_populations_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (cut : Nat) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let sourceRows := sumListing (subtypeListing
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (fun a => (state.assignment a).val<remaining.length+1)) (finListing (selfcoreLiteralMLevelKey level).1)
  let nativeRows := subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)
  let tags := Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst
  selectionSize sourceRows.elements (fun a => (tags a).val<cut)=
    selectionSize nativeRows.elements (fun a => (next.assignment a).val<cut) ∧
  selectionSize sourceRows.elements (fun a => ¬ (tags a).val<cut)=
    selectionSize nativeRows.elements (fun a => ¬ (next.assignment a).val<cut) := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let sourceRows := sumListing (subtypeListing
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (fun a => (state.assignment a).val<remaining.length+1)) (finListing (selfcoreLiteralMLevelKey level).1)
  let nativeRows := subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)
  let tags := Sum.elim (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) choice.fst
  let labels := selfcoreLiteralMSourceOrderedNextShooterLabels level remaining state choice
  constructor
  · exact selection_size_marked_relabel sourceRows nativeRows labels _ _ (fun a => by
      rw [selfcore_actual_M_SOURCE_ordered_ALL_next_shooter_assignments_exact])
  · exact selection_size_marked_relabel sourceRows nativeRows labels _ _ (fun a => by
      rw [selfcore_actual_M_SOURCE_ordered_ALL_next_shooter_assignments_exact])

end ReducibleFlow.Formal

