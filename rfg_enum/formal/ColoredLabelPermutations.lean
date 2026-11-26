module
public import FiberHistogramRelabeling
public import FinitePermutationWords

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

open Classical

abbrev ColoredPermutation (tag : V → I) :=
  {labels : LabelIso V V // ∀ v, tag (labels.forward v) = tag v}

noncomputable def coloredPermutationListing (vertices : FiniteListing V) (tag : V → I) :
    FiniteListing (ColoredPermutation tag) :=
  subtypeListing (labelIsoListing vertices) (fun labels => ∀ v, tag (labels.forward v) = tag v)

def coloredPermutationFiber (tag : V → I) (labels : ColoredPermutation tag) (i : I) :
    LabelIso (TagFiber tag i) (TagFiber tag i) where
  forward := fun v => ⟨labels.val.forward v.val, (labels.property v.val).trans v.property⟩
  backward := fun v => ⟨labels.val.backward v.val,
    ((labels.property (labels.val.backward v.val)).symm.trans
      (congrArg tag (labels.val.right_inverse v.val))).trans v.property⟩
  left_inverse := fun v => Subtype.ext (labels.val.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (labels.val.right_inverse v.val)

def coloredPermutationAssemble (tag : V → I)
    (labels : ∀ i, LabelIso (TagFiber tag i) (TagFiber tag i)) : ColoredPermutation tag :=
  ⟨(tagFiberCoordinates tag).trans ((fiberwiseLabelIso labels).trans (tagFiberCoordinates tag).symm),
    fun v => ((labels (tag v)).forward ⟨v, rfl⟩).property⟩

theorem colored_permutation_assemble_fibers (tag : V → I) (labels : ColoredPermutation tag) :
    coloredPermutationAssemble tag (coloredPermutationFiber tag labels) = labels := by
  apply Subtype.ext
  apply label_iso_ext
  intro v
  rfl

theorem colored_permutation_fibers_assemble (tag : V → I)
    (labels : ∀ i, LabelIso (TagFiber tag i) (TagFiber tag i)) :
    coloredPermutationFiber tag (coloredPermutationAssemble tag labels) = labels := by
  funext i
  apply label_iso_ext
  intro ⟨v, same⟩
  cases same
  rfl

def coloredPermutationFiberLabels (tag : V → I) :
    LabelIso (ColoredPermutation tag) (∀ i, LabelIso (TagFiber tag i) (TagFiber tag i)) where
  forward := coloredPermutationFiber tag
  backward := coloredPermutationAssemble tag
  left_inverse := colored_permutation_assemble_fibers tag
  right_inverse := colored_permutation_fibers_assemble tag

/-- Every color-preserving permutation consists of independent permutations
within the literal color fibers, including empty fibers. -/
theorem colored_permutation_factorial_product (vertices : FiniteListing V) (classes : FiniteListing I)
    (tag : V → I) :
    (coloredPermutationListing vertices tag).elements.length =
      (classes.elements.map (fun i => Factorial (tagFiberListing vertices tag i).elements.length)).prod := by
  let fibers := fun i => labelIsoListing (tagFiberListing vertices tag i)
  let choices := generalPiListing classes fibers
  have counted := cardinality_bijection ⟨coloredPermutationListing vertices tag⟩ ⟨choices⟩
    (coloredPermutationFiberLabels tag).forward (coloredPermutationFiberLabels tag).backward
    (coloredPermutationFiberLabels tag).left_inverse (coloredPermutationFiberLabels tag).right_inverse
  rw [cardinality_pi_general classes (fun i => ⟨fibers i⟩) ⟨choices⟩] at counted
  rw [cardinality_from_listing _ (coloredPermutationListing vertices tag)] at counted
  refine counted.trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  rw [cardinality_from_listing _ (fibers i)]
  exact label_iso_listing_factorial (tagFiberListing vertices tag i)

end ReducibleFlow.Formal

