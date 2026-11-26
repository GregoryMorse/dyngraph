module
public import InvariantPredicateRelabeling
public import PiCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {I : Type u} {B : I → Type w}

def sigmaPermutation (permutations : (i : I) → LabelIso (B i) (B i)) : LabelIso (Sigma B) (Sigma B) where
  forward := fun v => ⟨v.fst, (permutations v.fst).forward v.snd⟩
  backward := fun v => ⟨v.fst, (permutations v.fst).backward v.snd⟩
  left_inverse := fun ⟨i, v⟩ => congrArg (Sigma.mk i) ((permutations i).left_inverse v)
  right_inverse := fun ⟨i, v⟩ => congrArg (Sigma.mk i) ((permutations i).right_inverse v)

def invariantSigmaPredicateLabels (permutations : (i : I) → LabelIso (B i) (B i)) :
    LabelIso (InvariantPredicate (sigmaPermutation permutations)) ((i : I) → InvariantPredicate (permutations i)) where
  forward := fun predicate i => ⟨fun v => predicate.val ⟨i, v⟩, fun v => predicate.property ⟨i, v⟩⟩
  backward := fun predicates => ⟨fun v => (predicates v.fst).val v.snd,
    fun v => (predicates v.fst).property v.snd⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => rfl

def falseInvariantPredicate {i : I} (permutation : LabelIso (B i) (B i)) : InvariantPredicate permutation :=
  ⟨fun _ => False, fun _ => Iff.rfl⟩

theorem invariant_sigma_predicate_count (indices : FiniteListing I) (vertices : (i : I) → FiniteListing (B i))
    (permutations : (i : I) → LabelIso (B i) (B i)) :
    finiteCardinality ⟨invariantPredicateListing (sigmaListing indices vertices) (sigmaPermutation permutations)⟩ =
      (indices.elements.map (fun i => finiteCardinality ⟨invariantPredicateListing (vertices i) (permutations i)⟩)).prod := by
  let fibers := fun i => invariantPredicateListing (vertices i) (permutations i)
  let defaultPredicate := fun i => falseInvariantPredicate (permutations i)
  let all := piListing indices fibers defaultPredicate
  let labels := invariantSigmaPredicateLabels permutations
  exact (cardinality_bijection _ ⟨all⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_pi indices (fun i => ⟨fibers i⟩) defaultPredicate ⟨all⟩)

end ReducibleFlow.Formal

