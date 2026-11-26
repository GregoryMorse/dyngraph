module
public import SelfcoreOriginalAncestorValidity

@[expose] public section

/-! Counted M transports the actual recursive child body, original minimum
assignment and mandatory incidence rows along a fresh-fixing return iso. -/
namespace ReducibleFlow.Formal
open Classical
public theorem portPrivate_SelfcoreCountedMChildBodyTransport_someImage {C : Type} {D : Type}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) (a : C) :
    ∃ b,iso.forward (some a)=some b := by
  cases seen : iso.forward (some a) with
  | none =>
    have impossible : (some a : Option C)=none := iso_injective iso (seen.trans fresh.symm)
    cases impossible
  | some b => exact ⟨b,rfl⟩

public theorem portPrivate_SelfcoreCountedMChildBodyTransport_backwardFresh {C : Type} {D : Type}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) : iso.backward none=none :=
  (congrArg iso.backward fresh).symm.trans (iso.left_inverse none)

noncomputable def selfcoreReturnIsoWholeBodyLabels {C : Type} {D : Type}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) : LabelIso C D where
  forward := fun a => Classical.choose (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso fresh a)
  backward := fun b => Classical.choose (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso.symm (portPrivate_SelfcoreCountedMChildBodyTransport_backwardFresh iso fresh) b)
  left_inverse := by
    intro a
    apply Option.some.inj
    exact (Classical.choose_spec (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso.symm (portPrivate_SelfcoreCountedMChildBodyTransport_backwardFresh iso fresh)
      (Classical.choose (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso fresh a)))).symm.trans
      ((congrArg iso.backward (Classical.choose_spec (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso fresh a))).symm.trans (iso.left_inverse (some a)))
  right_inverse := by
    intro b
    apply Option.some.inj
    exact (Classical.choose_spec (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso fresh
      (Classical.choose (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso.symm (portPrivate_SelfcoreCountedMChildBodyTransport_backwardFresh iso fresh) b)))).symm.trans
      ((congrArg iso.forward (Classical.choose_spec (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso.symm (portPrivate_SelfcoreCountedMChildBodyTransport_backwardFresh iso fresh) b))).symm.trans (iso.right_inverse (some b)))

theorem selfcore_return_iso_WHOLE_body_ALL_forward_coordinates {C D : Type}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) (a : C) :
    iso.forward (some a)=some ((selfcoreReturnIsoWholeBodyLabels iso fresh).forward a) :=
  Classical.choose_spec (portPrivate_SelfcoreCountedMChildBodyTransport_someImage iso fresh a)

theorem selfcore_return_iso_WHOLE_body_ALL_shooter_coordinates {C D : Type}
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none) (a : {a : C // E (some a) none}) :
    ((selfcoreReturnIsoShooterLabels iso fresh).forward a).val=
      (selfcoreReturnIsoWholeBodyLabels iso fresh).forward a.val := by
  have first := selfcore_return_iso_shooter_ALL_forward_physical_coordinates iso fresh a
  have second := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso fresh a.val
  exact Option.some.inj (first.symm.trans second)

/-- Relabel child rows, leaving the outgoing target slots in their literal order. -/
def selfcoreCountedMChildIncidenceLabels {R S T : Type} (rows : LabelIso R S) (required : R → Prop) :
    LabelIso (ExitLiftEdges T R required) (ExitLiftEdges T S (fun a => required (rows.backward a))) where
  forward := fun matrix => ⟨fun a b => matrix.val (rows.backward a) b,by
    constructor
    · intro b
      obtain ⟨a,edge⟩ := matrix.property.1 b
      exact ⟨rows.forward a,by simpa only [rows.left_inverse] using edge⟩
    · intro a needed
      exact matrix.property.2 (rows.backward a) needed⟩
  backward := fun matrix => ⟨fun a b => matrix.val (rows.forward a) b,by
    constructor
    · intro b
      obtain ⟨a,edge⟩ := matrix.property.1 b
      exact ⟨rows.backward a,by simpa only [rows.right_inverse] using edge⟩
    · intro a needed
      exact matrix.property.2 (rows.forward a) (by simpa only [rows.left_inverse] using needed)⟩
  left_inverse := by
    intro matrix
    apply Subtype.ext
    funext a b
    exact congrArg (fun a => matrix.val a b) (rows.left_inverse a)
  right_inverse := by
    intro matrix
    apply Subtype.ext
    funext a b
    exact congrArg (fun a => matrix.val a b) (rows.right_inverse a)

theorem selfcore_counted_M_child_incidence_ALL_row_target_cells {R S T : Type}
    (rows : LabelIso R S) (required : R → Prop) (matrix : ExitLiftEdges T R required) (a : R) (b : T) :
    ((selfcoreCountedMChildIncidenceLabels rows required).forward matrix).val (rows.forward a) b ↔ matrix.val a b := by
  change matrix.val (rows.backward (rows.forward a)) b ↔ matrix.val a b
  rw [rows.left_inverse]

section
variable {Q C D : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d))
    (newBody : FiniteListing D) (newPoint : D) (newReturn : SelfcoreTowerReturnGraph D newPoint)
    (iso : GraphIso returned.graph.val newReturn.graph.val) (fresh : iso.forward none=none)
    (root : iso.forward (some point)=some newPoint)

noncomputable def selfcoreCountedMChildMinimumAssignment
    (source : {a : D // newReturn.graph.val (some a) none}) : Fin (d+1) :=
  assignment ((selfcoreReturnIsoShooterLabels iso fresh).backward source)

include accepted in
theorem selfcore_counted_M_child_transport_actual_reverse_guard :
    standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing newBody (fun a => newReturn.graph.val (some a) none)).elements
        (fun a => (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh a).val<d))=true := by
  have same := selection_size_marked_relabel
    (subtypeListing body (fun a => returned.graph.val (some a) none))
    (subtypeListing newBody (fun a => newReturn.graph.val (some a) none))
    (selfcoreReturnIsoShooterLabels iso fresh)
    (fun a => (assignment a).val<d)
    (fun a => (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh a).val<d)
    (by intro a; change (assignment ((selfcoreReturnIsoShooterLabels iso fresh).backward ((selfcoreReturnIsoShooterLabels iso fresh).forward a))).val<d ↔ _; rw [LabelIso.left_inverse])
  rw [← same]
  exact accepted

noncomputable def selfcoreCountedMChildRelabeledMatrix :=
  (selfcoreCountedMChildIncidenceLabels (selfcoreReturnIsoShooterLabels iso fresh)
    (fun a => ¬ (assignment a).val<d)).forward matrix

noncomputable def selfcoreCountedMChildRelabeledReturnStep :=
  selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
    targets newBody newPoint primitive newReturn d
    (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh) previous
    (selfcore_counted_M_child_transport_actual_reverse_guard h child r targets body point primitive returned d assignment previous accepted newBody newPoint newReturn iso fresh)
    (selfcoreCountedMChildRelabeledMatrix h child r targets point primitive returned d assignment matrix newPoint newReturn iso fresh)

noncomputable def selfcoreCountedMChildRelabeledPhysicalGraph :=
  selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild
    targets newBody newPoint primitive newReturn d
    (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh) previous
    (selfcore_counted_M_child_transport_actual_reverse_guard h child r targets body point primitive returned d assignment previous accepted newBody newPoint newReturn iso fresh)
    (selfcoreCountedMChildRelabeledMatrix h child r targets point primitive returned d assignment matrix newPoint newReturn iso fresh)

include root in
public theorem bodyPoint : (selfcoreReturnIsoWholeBodyLabels iso fresh).forward point=newPoint := by
  have coordinates := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso fresh point
  exact Option.some.inj (coordinates.symm.trans root)

noncomputable def selfcoreCountedMChildExpandedCarrierLabels :
    LabelIso (SelfcoreNativeOneChildCarrier Q child C) (SelfcoreNativeOneChildCarrier Q child D) :=
  let labels := selfcoreReturnIsoWholeBodyLabels iso fresh
  {forward := fun a => match a with | .inl q => .inl q | .inr a => .inr (labels.forward a)
   backward := fun a => match a with | .inl q => .inl q | .inr a => .inr (labels.backward a)
   left_inverse := by intro a; cases a with
     | inl q => rfl
     | inr a => exact congrArg Sum.inr (labels.left_inverse a)
   right_inverse := by intro a; cases a with
     | inl q => rfl
     | inr a => exact congrArg Sum.inr (labels.right_inverse a)}

include root in
theorem selfcore_counted_M_child_expanded_ALL_entries (q : Q) :
    (selfcoreCountedMChildExpandedCarrierLabels child point returned newPoint newReturn iso fresh).forward
      (selfcoreNativeOneChildEntry child point q)=selfcoreNativeOneChildEntry child newPoint q := by
  by_cases atChild : q=child
  · subst q
    simp only [selfcoreNativeOneChildEntry]
    exact congrArg Sum.inr (bodyPoint point returned newPoint newReturn iso fresh root)
  · simp only [selfcoreNativeOneChildEntry,dite_eq_right atChild]
    rfl

theorem selfcore_counted_M_child_expanded_ALL_labels (a : SelfcoreNativeOneChildCarrier Q child C) :
    selfcoreNativeOneChildLabel child
      ((selfcoreCountedMChildExpandedCarrierLabels child point returned newPoint newReturn iso fresh).forward a)=
    selfcoreNativeOneChildLabel child a := by
  cases a <;> rfl

theorem selfcore_counted_M_child_transport_ALL_minimum_tags
    (source : {a : C // returned.graph.val (some a) none}) :
    selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh
      ((selfcoreReturnIsoShooterLabels iso fresh).forward source)=assignment source := by
  change assignment ((selfcoreReturnIsoShooterLabels iso fresh).backward ((selfcoreReturnIsoShooterLabels iso fresh).forward source))=_
  rw [LabelIso.left_inverse]

/-- The recursive child transport preserves every internal physical edge. -/
theorem selfcore_counted_M_child_transport_ALL_internal_return_edges (a b : C) :
    returned.graph.val (some a) (some b) ↔
      newReturn.graph.val
        (some ((selfcoreReturnIsoWholeBodyLabels iso fresh).forward a))
        (some ((selfcoreReturnIsoWholeBodyLabels iso fresh).forward b)) := by
  have edge := iso.edge_iff (some a) (some b)
  rw [selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso fresh a,
      selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso fresh b] at edge
  exact edge

/-- No target-column permutation accompanies this recursive body substitution. -/
theorem selfcore_counted_M_child_transport_ALL_literal_matrix_cells
    (source : {a : C // returned.graph.val (some a) none})
    (target : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2) :
    (selfcoreCountedMChildRelabeledMatrix h child r targets point primitive returned d assignment matrix newPoint newReturn iso fresh).val
      ((selfcoreReturnIsoShooterLabels iso fresh).forward source) target ↔ matrix.val source target :=
  selfcore_counted_M_child_incidence_ALL_row_target_cells
    (selfcoreReturnIsoShooterLabels iso fresh) (fun a => ¬ (assignment a).val<d) matrix source target

end
end ReducibleFlow.Formal

