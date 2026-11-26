module
public import InvariantPredicateOrbits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def relabelInvariantPredicate (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (predicate : InvariantPredicate first) : InvariantPredicate second :=
  ⟨fun w => predicate.val (labels.backward w), fun w => by
    change predicate.val (labels.backward w) ↔ predicate.val (labels.backward (second.forward w))
    rw [conjugate_backward_commutes labels first second commutes]
    exact predicate.property _⟩

def invariantPredicateRelabelLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    LabelIso (InvariantPredicate first) (InvariantPredicate second) where
  forward := relabelInvariantPredicate labels first second commutes
  backward := relabelInvariantPredicate labels.symm second first
    (conjugate_backward_commutes labels first second commutes)
  left_inverse := by
    intro predicate
    apply Subtype.ext
    funext v
    exact congrArg predicate.val (labels.left_inverse v)
  right_inverse := by
    intro predicate
    apply Subtype.ext
    funext w
    exact congrArg predicate.val (labels.right_inverse w)

theorem invariant_predicate_count_relabel (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    finiteCardinality ⟨invariantPredicateListing source first⟩ = finiteCardinality ⟨invariantPredicateListing target second⟩ := by
  let iso := invariantPredicateRelabelLabels labels first second commutes
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

end ReducibleFlow.Formal

