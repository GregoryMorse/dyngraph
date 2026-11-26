module
public import EquivariantSections

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {J : Type w}

theorem dependent_values_heq {fiber : I → Type z} (data : ∀ i, fiber i)
    {a b : I} (same : a = b) : HEq (data a) (data b) := by
  cases same
  rfl

def dependentPiPullback (labels : LabelIso I J) (fiber : J → Type z)
    (data : ∀ j, fiber j) : ∀ i, fiber (labels.forward i) := fun i => data (labels.forward i)

def dependentPiPushforward (labels : LabelIso I J) (fiber : J → Type z)
    (data : ∀ i, fiber (labels.forward i)) : ∀ j, fiber j :=
  fun j => (labels.right_inverse j) ▸ data (labels.backward j)

theorem dependent_pi_pushforward_at_forward (labels : LabelIso I J) (fiber : J → Type z)
    (data : ∀ i, fiber (labels.forward i)) (i : I) :
    dependentPiPushforward labels fiber data (labels.forward i) = data i := by
  exact eq_of_heq ((eqRec_heq (labels.right_inverse (labels.forward i))
    (data (labels.backward (labels.forward i)))).trans
      (dependent_values_heq data (labels.left_inverse i)))

theorem dependent_pi_push_pull (labels : LabelIso I J) (fiber : J → Type z) (data : ∀ j, fiber j) :
    dependentPiPushforward labels fiber (dependentPiPullback labels fiber data) = data := by
  funext j
  exact eq_of_heq ((eqRec_heq (labels.right_inverse j) (data (labels.forward (labels.backward j)))).trans
    (dependent_values_heq data (labels.right_inverse j)))

theorem dependent_pi_pull_push (labels : LabelIso I J) (fiber : J → Type z)
    (data : ∀ i, fiber (labels.forward i)) :
    dependentPiPullback labels fiber (dependentPiPushforward labels fiber data) = data :=
  funext (dependent_pi_pushforward_at_forward labels fiber data)

def reindexedSectionStep (labels : LabelIso I J) (first : LabelIso I I) (second : LabelIso J J)
    (commutes : ∀ i, labels.forward (first.forward i) = second.forward (labels.forward i))
    (fiber : J → Type z) (step : ∀ j, fiber j → fiber (second.forward j))
    (i : I) (x : fiber (labels.forward i)) : fiber (labels.forward (first.forward i)) :=
  (commutes i).symm ▸ step (labels.forward i) x

def pullbackEquivariantSection (labels : LabelIso I J) (first : LabelIso I I) (second : LabelIso J J)
    (commutes : ∀ i, labels.forward (first.forward i) = second.forward (labels.forward i))
    (fiber : J → Type z) (step : ∀ j, fiber j → fiber (second.forward j))
    (data : EquivariantSection second fiber step) :
    EquivariantSection first (fun i => fiber (labels.forward i))
      (reindexedSectionStep labels first second commutes fiber step) := by
  refine ⟨dependentPiPullback labels fiber data.val, ?_⟩
  intro i
  exact eq_of_heq ((eqRec_heq (commutes i).symm (step (labels.forward i) (data.val (labels.forward i)))).trans
    ((heq_of_eq (data.property (labels.forward i))).trans
      (dependent_values_heq data.val (commutes i).symm)))

def pushforwardEquivariantSection (labels : LabelIso I J) (first : LabelIso I I) (second : LabelIso J J)
    (commutes : ∀ i, labels.forward (first.forward i) = second.forward (labels.forward i))
    (fiber : J → Type z) (step : ∀ j, fiber j → fiber (second.forward j))
    (data : EquivariantSection first (fun i => fiber (labels.forward i))
      (reindexedSectionStep labels first second commutes fiber step)) :
    EquivariantSection second fiber step := by
  refine ⟨dependentPiPushforward labels fiber data.val, ?_⟩
  intro j
  obtain ⟨i, rfl⟩ : ∃ i, labels.forward i = j := ⟨labels.backward j, labels.right_inverse j⟩
  rw [dependent_pi_pushforward_at_forward]
  have source : HEq (step (labels.forward i) (data.val i)) (data.val (first.forward i)) :=
    (eqRec_heq (commutes i).symm (step (labels.forward i) (data.val i))).symm.trans
      (heq_of_eq (data.property i))
  have target : HEq (dependentPiPushforward labels fiber data.val (second.forward (labels.forward i)))
      (data.val (first.forward i)) :=
    (dependent_values_heq (dependentPiPushforward labels fiber data.val) (commutes i).symm).trans
      (heq_of_eq (dependent_pi_pushforward_at_forward labels fiber data.val (first.forward i)))
  exact eq_of_heq (source.trans target.symm)

def equivariantSectionReindexLabels (labels : LabelIso I J) (first : LabelIso I I) (second : LabelIso J J)
    (commutes : ∀ i, labels.forward (first.forward i) = second.forward (labels.forward i))
    (fiber : J → Type z) (step : ∀ j, fiber j → fiber (second.forward j)) :
    LabelIso (EquivariantSection second fiber step)
      (EquivariantSection first (fun i => fiber (labels.forward i))
        (reindexedSectionStep labels first second commutes fiber step)) where
  forward := pullbackEquivariantSection labels first second commutes fiber step
  backward := pushforwardEquivariantSection labels first second commutes fiber step
  left_inverse data := Subtype.ext (dependent_pi_push_pull labels fiber data.val)
  right_inverse data := Subtype.ext (dependent_pi_pull_push labels fiber data.val)

def transportEquivariantSection (permutation : LabelIso I I) (source target : I → Type z)
    (sourceStep : ∀ i, source i → source (permutation.forward i))
    (targetStep : ∀ i, target i → target (permutation.forward i))
    (labels : ∀ i, LabelIso (source i) (target i))
    (commutes : ∀ i x, targetStep i ((labels i).forward x) =
      (labels (permutation.forward i)).forward (sourceStep i x))
    (data : EquivariantSection permutation source sourceStep) :
    EquivariantSection permutation target targetStep := by
  refine ⟨fun i => (labels i).forward (data.val i), ?_⟩
  intro i
  rw [commutes, data.property]

def inverseTransportEquivariantSection (permutation : LabelIso I I) (source target : I → Type z)
    (sourceStep : ∀ i, source i → source (permutation.forward i))
    (targetStep : ∀ i, target i → target (permutation.forward i))
    (labels : ∀ i, LabelIso (source i) (target i))
    (commutes : ∀ i x, targetStep i ((labels i).forward x) =
      (labels (permutation.forward i)).forward (sourceStep i x))
    (data : EquivariantSection permutation target targetStep) :
    EquivariantSection permutation source sourceStep := by
  refine ⟨fun i => (labels i).backward (data.val i), ?_⟩
  intro i
  apply label_iso_injective (labels (permutation.forward i))
  rw [← commutes, (labels i).right_inverse, data.property, (labels (permutation.forward i)).right_inverse]

def equivariantSectionFiberLabels (permutation : LabelIso I I) (source target : I → Type z)
    (sourceStep : ∀ i, source i → source (permutation.forward i))
    (targetStep : ∀ i, target i → target (permutation.forward i))
    (labels : ∀ i, LabelIso (source i) (target i))
    (commutes : ∀ i x, targetStep i ((labels i).forward x) =
      (labels (permutation.forward i)).forward (sourceStep i x)) :
    LabelIso (EquivariantSection permutation source sourceStep) (EquivariantSection permutation target targetStep) where
  forward := transportEquivariantSection permutation source target sourceStep targetStep labels commutes
  backward := inverseTransportEquivariantSection permutation source target sourceStep targetStep labels commutes
  left_inverse data := Subtype.ext (funext (fun i => (labels i).left_inverse (data.val i)))
  right_inverse data := Subtype.ext (funext (fun i => (labels i).right_inverse (data.val i)))

end ReducibleFlow.Formal

