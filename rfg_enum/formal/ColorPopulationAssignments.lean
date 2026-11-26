module
public import ColoredLabelIsomorphisms
public import SigmaCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

open Classical

/-- Actual assignments of labeled vertices to color classes with the
same population vector as a reference assignment. -/
abbrev ColorPopulationAssignment (vertices : FiniteListing V) (reference : V → I) :=
  {tag : V → I // ∀ i, (tagFiberListing vertices reference i).elements.length =
    (tagFiberListing vertices tag i).elements.length}

noncomputable def colorPopulationAssignmentListing (vertices : FiniteListing V)
    (classes : FiniteListing I) (reference : V → I) :
    FiniteListing (ColorPopulationAssignment vertices reference) :=
  subtypeListing (generalPiListing vertices (fun _ => classes))
    (fun tag => ∀ i, (tagFiberListing vertices reference i).elements.length =
      (tagFiberListing vertices tag i).elements.length)

abbrev ColorPopulationLabeling (vertices : FiniteListing V) (reference : V → I) :=
  Sigma (fun tag : ColorPopulationAssignment vertices reference => ColoredLabelIso reference tag.val)

noncomputable def colorPopulationLabelingListing (vertices : FiniteListing V)
    (classes : FiniteListing I) (reference : V → I) :
    FiniteListing (ColorPopulationLabeling vertices reference) :=
  sigmaListing (colorPopulationAssignmentListing vertices classes reference) (fun tag =>
    coloredLabelIsoListing vertices reference tag.val
      (equalColorSizeLabels vertices vertices reference tag.val tag.property))

def permutationColorPopulation (vertices : FiniteListing V) (reference : V → I)
    (labels : LabelIso V V) : ColorPopulationLabeling vertices reference := by
  let tag := fun v => reference (labels.backward v)
  have compatible : ∀ v, tag (labels.forward v) = reference v := by
    intro v
    exact congrArg reference (labels.left_inverse v)
  let colored : ColoredLabelIso reference tag := ⟨labels, compatible⟩
  exact ⟨⟨tag, colored_label_fiber_sizes vertices vertices reference tag colored⟩, colored⟩

theorem color_population_labeling_ext (vertices : FiniteListing V) (reference : V → I)
    (first second : ColorPopulationLabeling vertices reference)
    (same : first.snd.val = second.snd.val) : first = second := by
  have tags : first.fst = second.fst := by
    apply Subtype.ext
    funext v
    have left := colored_label_inverse_tag reference first.fst.val first.snd v
    have right := colored_label_inverse_tag reference second.fst.val second.snd v
    rw [same] at left
    exact left.symm.trans right
  rcases first with ⟨tag, firstLabels⟩
  rcases second with ⟨other, secondLabels⟩
  dsimp only at tags
  subst other
  apply congrArg (fun labels => Sigma.mk tag labels)
  exact Subtype.ext same

def colorPopulationPermutationLabels (vertices : FiniteListing V) (reference : V → I) :
    LabelIso (LabelIso V V) (ColorPopulationLabeling vertices reference) where
  forward := permutationColorPopulation vertices reference
  backward := fun colored => colored.snd.val
  left_inverse := fun _ => rfl
  right_inverse := fun colored => color_population_labeling_ext vertices reference _ colored rfl

/-- Every population-vector assignment has the same number of compatible
label permutations, namely the product of its class factorials. -/
theorem color_population_assignment_scaled_count (vertices : FiniteListing V)
    (classes : FiniteListing I) (reference : V → I) :
    (colorPopulationAssignmentListing vertices classes reference).elements.length *
      (classes.elements.map (fun i => Factorial (tagFiberListing vertices reference i).elements.length)).prod =
        Factorial vertices.elements.length := by
  let labels := colorPopulationPermutationLabels vertices reference
  have bijection := bijection_listing_length (labelIsoListing vertices)
    (colorPopulationLabelingListing vertices classes reference)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have expand := listSigma_length (colorPopulationAssignmentListing vertices classes reference).elements
    (fun tag => (coloredLabelIsoListing vertices reference tag.val
      (equalColorSizeLabels vertices vertices reference tag.val tag.property)).elements)
  change (colorPopulationLabelingListing vertices classes reference).elements.length = _ at expand
  have each : ∀ tag : ColorPopulationAssignment vertices reference,
      (coloredLabelIsoListing vertices reference tag.val
        (equalColorSizeLabels vertices vertices reference tag.val tag.property)).elements.length =
          (classes.elements.map (fun i => Factorial (tagFiberListing vertices reference i).elements.length)).prod :=
    fun tag => colored_label_factorial_product vertices classes reference tag.val _
  have constant := congrArg List.sum (List.map_congr_left
    (l := (colorPopulationAssignmentListing vertices classes reference).elements) (fun tag _ => each tag))
  have counted := expand.trans (constant.trans (sum_map_constant _ _))
  exact counted.symm.trans (bijection.symm.trans (label_iso_listing_factorial vertices))

theorem color_population_factorial_product_positive (vertices : FiniteListing V)
    (classes : FiniteListing I) (reference : V → I) :
    0 < (classes.elements.map (fun i => Factorial (tagFiberListing vertices reference i).elements.length)).prod := by
  let identity : ColoredPermutation reference := ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  have positive := finite_listing_positive (coloredPermutationListing vertices reference) identity
  rw [colored_permutation_factorial_product vertices classes reference] at positive
  exact positive

/-- The multinomial factorial quotient counts literal class assignments,
including empty classes; its exact divisibility is proved below. -/
theorem color_population_assignment_multinomial (vertices : FiniteListing V)
    (classes : FiniteListing I) (reference : V → I) :
    (colorPopulationAssignmentListing vertices classes reference).elements.length =
      Factorial vertices.elements.length /
        (classes.elements.map (fun i => Factorial (tagFiberListing vertices reference i).elements.length)).prod := by
  rw [← color_population_assignment_scaled_count vertices classes reference]
  exact (Nat.mul_div_cancel _ (color_population_factorial_product_positive vertices classes reference)).symm

theorem color_population_factorial_product_divides (vertices : FiniteListing V)
    (classes : FiniteListing I) (reference : V → I) :
    (classes.elements.map (fun i => Factorial (tagFiberListing vertices reference i).elements.length)).prod ∣
      Factorial vertices.elements.length := by
  rw [← color_population_assignment_scaled_count vertices classes reference]
  exact ⟨(colorPopulationAssignmentListing vertices classes reference).elements.length, Nat.mul_comm _ _⟩

end ReducibleFlow.Formal

