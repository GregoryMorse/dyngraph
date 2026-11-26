module
public import SelfcoreMSourcePinnedFinLabels

@[expose] public section

/-! Lossless physical and numeric source coordinates for the actual pinned M
primitive. Target slots remain outgoing targets; rows remain child shooters. -/
namespace ReducibleFlow.Formal
open Classical

section
variable {Q : Type} (vertices : FiniteListing Q) (h child r : Q)
  (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
  (primitive : FlatMarkedWholeIsGraph Q h child r)

public noncomputable abbrev pinnedLabels := selfcoreMSourcePinnedFinLabels vertices h child r
  childDifferent returnDifferent returnNotChild
public noncomputable abbrev pinnedPrimitive := selfcoreMSourcePinnedFinPrimitive vertices h child r
  childDifferent returnDifferent returnNotChild primitive
public noncomputable abbrev pinnedSize := (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3

noncomputable def selfcoreMSourcePhysicalTargetLabels :
    LabelIso (SelfcoreTowerExitTarget primitive.val.val.val (some r) child)
      (SelfcoreTowerExitTarget (pinnedPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
        (some (⟨2,by (try dsimp only [pinnedSize]); omega⟩ : Fin (pinnedSize vertices h child r))) ⟨1,by (try dsimp only [pinnedSize]); omega⟩) := by
  let labels := pinnedLabels vertices h child r childDifferent returnDifferent returnNotChild
  have roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild
  have backChild : labels.backward (⟨1,by (try dsimp only [pinnedSize]); omega⟩ : Fin (pinnedSize vertices h child r))=child :=
    (congrArg labels.backward roles.2.1).symm.trans (labels.left_inverse child)
  refine markedSubtypeLabels labels _ _ ?_
  intro a
  change (primitive.val.val.val (labels.backward ⟨1,by (try dsimp only [pinnedSize]); omega⟩) (labels.backward (labels.forward a)) ∧
    some (⟨2,by (try dsimp only [pinnedSize]); omega⟩ : Fin (pinnedSize vertices h child r))≠some (labels.forward a)) ↔
    primitive.val.val.val child a ∧ some r≠some a
  rw [backChild,labels.left_inverse]
  constructor
  · rintro ⟨edge,different⟩
    refine ⟨edge,?_⟩
    intro same
    exact different (congrArg some ((roles.2.2).symm.trans (congrArg labels.forward (Option.some.inj same))))
  · rintro ⟨edge,different⟩
    refine ⟨edge,?_⟩
    intro same
    exact different (congrArg some (label_iso_injective labels (roles.2.2.trans (Option.some.inj same))))

noncomputable def selfcoreMSourcePhysicalCurrentLabels :
    LabelIso {a : Q // a≠child ∧ primitive.val.val.val a r}
      {a : Fin (pinnedSize vertices h child r) // a≠⟨1,by (try dsimp only [pinnedSize]); omega⟩ ∧
        (pinnedPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val a ⟨2,by (try dsimp only [pinnedSize]); omega⟩} := by
  let labels := pinnedLabels vertices h child r childDifferent returnDifferent returnNotChild
  have roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild
  have backReturn : labels.backward (⟨2,by (try dsimp only [pinnedSize]); omega⟩ : Fin (pinnedSize vertices h child r))=r :=
    (congrArg labels.backward roles.2.2).symm.trans (labels.left_inverse r)
  refine markedSubtypeLabels labels _ _ ?_
  intro a
  change (labels.forward a≠(⟨1,by (try dsimp only [pinnedSize]); omega⟩ : Fin (pinnedSize vertices h child r)) ∧
    primitive.val.val.val (labels.backward (labels.forward a)) (labels.backward ⟨2,by (try dsimp only [pinnedSize]); omega⟩)) ↔
    a≠child ∧ primitive.val.val.val a r
  rw [labels.left_inverse,backReturn,← roles.2.1]
  exact and_congr ⟨fun different same => different (congrArg labels.forward same),
    fun different same => different (label_iso_injective labels same)⟩ Iff.rfl

noncomputable def selfcoreMSourceTargetCoordinates :
    LabelIso (Fin (flatMarkedPhysicalMSourceKey vertices primitive.val.val.val child r).2.2)
      (Fin (flatMarkedPhysicalMSourceKey (finListing (pinnedSize vertices h child r))
        (pinnedPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
        ⟨1,by (try dsimp only [pinnedSize]); omega⟩ ⟨2,by (try dsimp only [pinnedSize]); omega⟩).2.2) :=
  (selfcorePrimitiveMOutgoingTargetLabels vertices primitive.val.val.val child r).trans
    ((selfcoreMSourcePhysicalTargetLabels vertices h child r childDifferent returnDifferent returnNotChild primitive).trans
      (selfcorePrimitiveMOutgoingTargetLabels (finListing (pinnedSize vertices h child r))
        (pinnedPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
        ⟨1,by (try dsimp only [pinnedSize]); omega⟩ ⟨2,by (try dsimp only [pinnedSize]); omega⟩).symm)

noncomputable def selfcoreMSourceCurrentCoordinates :
    LabelIso (Fin (flatMarkedPhysicalMSourceKey vertices primitive.val.val.val child r).1)
      (Fin (flatMarkedPhysicalMSourceKey (finListing (pinnedSize vertices h child r))
        (pinnedPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
        ⟨1,by (try dsimp only [pinnedSize]); omega⟩ ⟨2,by (try dsimp only [pinnedSize]); omega⟩).1) :=
  (selfcorePrimitiveMCurrentShooterLabels vertices primitive.val.val.val child r).trans
    ((selfcoreMSourcePhysicalCurrentLabels vertices h child r childDifferent returnDifferent returnNotChild primitive).trans
      (selfcorePrimitiveMCurrentShooterLabels (finListing (pinnedSize vertices h child r))
        (pinnedPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
        ⟨1,by (try dsimp only [pinnedSize]); omega⟩ ⟨2,by (try dsimp only [pinnedSize]); omega⟩).symm)

theorem selfcore_M_source_target_coordinates_ALL_physical_targets
    (target : Fin (flatMarkedPhysicalMSourceKey vertices primitive.val.val.val child r).2.2) :
    ((selfcorePrimitiveMOutgoingTargetLabels (finListing (pinnedSize vertices h child r))
      (pinnedPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
      ⟨1,by (try dsimp only [pinnedSize]); omega⟩ ⟨2,by (try dsimp only [pinnedSize]); omega⟩).forward
      ((selfcoreMSourceTargetCoordinates vertices h child r childDifferent returnDifferent returnNotChild primitive).forward target)).val=
    (pinnedLabels vertices h child r childDifferent returnDifferent returnNotChild).forward
      ((selfcorePrimitiveMOutgoingTargetLabels vertices primitive.val.val.val child r).forward target).val := by
  simp only [selfcoreMSourceTargetCoordinates,LabelIso.trans,LabelIso.symm]
  rw [LabelIso.right_inverse]
  rfl

theorem selfcore_M_source_current_coordinates_ALL_physical_shooters
    (source : Fin (flatMarkedPhysicalMSourceKey vertices primitive.val.val.val child r).1) :
    ((selfcorePrimitiveMCurrentShooterLabels (finListing (pinnedSize vertices h child r))
      (pinnedPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
      ⟨1,by (try dsimp only [pinnedSize]); omega⟩ ⟨2,by (try dsimp only [pinnedSize]); omega⟩).forward
      ((selfcoreMSourceCurrentCoordinates vertices h child r childDifferent returnDifferent returnNotChild primitive).forward source)).val=
    (pinnedLabels vertices h child r childDifferent returnDifferent returnNotChild).forward
      ((selfcorePrimitiveMCurrentShooterLabels vertices primitive.val.val.val child r).forward source).val := by
  simp only [selfcoreMSourceCurrentCoordinates,LabelIso.trans,LabelIso.symm]
  rw [LabelIso.right_inverse]
  rfl

end

/-- Relabel target columns only; physical child-shooter rows and their mandatory
predicate are retained. Both coverage clauses survive the actual permutation. -/
def selfcoreMSourceIncidenceTargetLabels {R S C : Type} (targets : LabelIso R S)
    (required : C → Prop) : LabelIso (ExitLiftEdges R C required) (ExitLiftEdges S C required) where
  forward := fun matrix => ⟨fun a b => matrix.val a (targets.backward b),
    (fun b => matrix.property.1 (targets.backward b)),by
      intro a needed
      obtain ⟨b,edge⟩ := matrix.property.2 a needed
      exact ⟨targets.forward b,by simpa only [targets.left_inverse] using edge⟩⟩
  backward := fun matrix => ⟨fun a b => matrix.val a (targets.forward b),
    (fun b => matrix.property.1 (targets.forward b)),by
      intro a needed
      obtain ⟨b,edge⟩ := matrix.property.2 a needed
      exact ⟨targets.backward b,by simpa only [targets.right_inverse] using edge⟩⟩
  left_inverse := by
    intro matrix
    apply Subtype.ext
    funext a b
    exact congrArg (matrix.val a) (targets.left_inverse b)
  right_inverse := by
    intro matrix
    apply Subtype.ext
    funext a b
    exact congrArg (matrix.val a) (targets.right_inverse b)

theorem selfcore_M_source_incidence_ALL_child_target_cells {R S C : Type}
    (targets : LabelIso R S) (required : C → Prop) (matrix : ExitLiftEdges R C required)
    (source : C) (target : R) :
    ((selfcoreMSourceIncidenceTargetLabels targets required).forward matrix).val source (targets.forward target) ↔
      matrix.val source target := by
  change matrix.val source (targets.backward (targets.forward target)) ↔ matrix.val source target
  rw [targets.left_inverse]

section
variable {Q C : Type} (vertices : FiniteListing Q) (h child r : Q)
  (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
  (primitive : FlatMarkedWholeIsGraph Q h child r) (required : C → Prop)

noncomputable def selfcoreMSourcePinnedIncidenceLabels :=
  selfcoreMSourceIncidenceTargetLabels
    (selfcoreMSourceTargetCoordinates vertices h child r childDifferent returnDifferent returnNotChild primitive) required

theorem selfcore_M_source_pinned_incidence_BOTH_inverses :
    (∀ matrix, (selfcoreMSourcePinnedIncidenceLabels vertices h child r childDifferent returnDifferent returnNotChild primitive required).backward
      ((selfcoreMSourcePinnedIncidenceLabels vertices h child r childDifferent returnDifferent returnNotChild primitive required).forward matrix)=matrix) ∧
    (∀ matrix, (selfcoreMSourcePinnedIncidenceLabels vertices h child r childDifferent returnDifferent returnNotChild primitive required).forward
      ((selfcoreMSourcePinnedIncidenceLabels vertices h child r childDifferent returnDifferent returnNotChild primitive required).backward matrix)=matrix) :=
  ⟨(selfcoreMSourcePinnedIncidenceLabels vertices h child r childDifferent returnDifferent returnNotChild primitive required).left_inverse,
    (selfcoreMSourcePinnedIncidenceLabels vertices h child r childDifferent returnDifferent returnNotChild primitive required).right_inverse⟩

theorem selfcore_M_source_pinned_incidence_ALL_child_target_cells
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey vertices primitive.val.val.val child r).2.2) C required)
    (source : C) (target : Fin (flatMarkedPhysicalMSourceKey vertices primitive.val.val.val child r).2.2) :
    ((selfcoreMSourcePinnedIncidenceLabels vertices h child r childDifferent returnDifferent returnNotChild primitive required).forward matrix).val source
      ((selfcoreMSourceTargetCoordinates vertices h child r childDifferent returnDifferent returnNotChild primitive).forward target) ↔
    matrix.val source target :=
  selfcore_M_source_incidence_ALL_child_target_cells _ required matrix source target

end

end ReducibleFlow.Formal

