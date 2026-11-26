module
public import FiniteImageWeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {X : Type u} {A : Type w}

noncomputable def finiteTagImageRepresentative (tag : X → A) (image : FiniteTagImage tag) : X :=
  Classical.choose image.property

theorem finite_tag_image_representative_tag (tag : X → A) (image : FiniteTagImage tag) :
    tag (finiteTagImageRepresentative tag image) = image.val :=
  Classical.choose_spec image.property

def finiteTagImageFiberLabels (tag : X → A) :
    LabelIso X (Sigma (fun image : FiniteTagImage tag => TagFiber (finiteTagImageTag tag) image)) where
  forward value := ⟨finiteTagImageTag tag value, ⟨value, rfl⟩⟩
  backward value := value.snd.val
  left_inverse _ := rfl
  right_inverse := by
    rintro ⟨image, ⟨value, same⟩⟩
    cases same
    rfl

theorem finite_tag_image_constant_sum (source : FiniteListing X) (tag : X → A)
    (weight : FiniteTagImage tag → Nat) :
    (source.elements.map (fun value => weight (finiteTagImageTag tag value))).sum =
      ((finiteTagImageListing source tag).elements.map (fun image =>
        (tagFiberListing source (finiteTagImageTag tag) image).elements.length * weight image)).sum := by
  let classes := finiteTagImageListing source tag
  let fibers := fun image => tagFiberListing source (finiteTagImageTag tag) image
  have transported := weighted_sum_relabel source (sigmaListing classes fibers)
    (finiteTagImageFiberLabels tag) (fun value => weight (finiteTagImageTag tag value))
    (fun value => weight value.fst) (fun _ => rfl)
  refine transported.trans ((weighted_sigma_sum classes fibers (fun value => weight value.fst)).trans ?_)
  exact congrArg List.sum (List.map_congr_left (fun image _ =>
    sum_map_constant (fibers image).elements (weight image)))

theorem finite_tag_image_weighted_sum (source : FiniteListing X) (tag : X → A) (weight : X → Nat)
    (constant : ∀ first second, tag first = tag second → weight first = weight second) :
    (source.elements.map weight).sum =
      ((finiteTagImageListing source tag).elements.map (fun image =>
        (tagFiberListing source (finiteTagImageTag tag) image).elements.length *
          weight (finiteTagImageRepresentative tag image))).sum := by
  have values : ∀ value,
      weight value = weight (finiteTagImageRepresentative tag (finiteTagImageTag tag value)) := by
    intro value
    apply constant
    exact (finite_tag_image_representative_tag tag (finiteTagImageTag tag value)).symm
  exact (congrArg List.sum (List.map_congr_left (fun value _ => values value))).trans
    (finite_tag_image_constant_sum source tag (fun image => weight (finiteTagImageRepresentative tag image)))

end ReducibleFlow.Formal

