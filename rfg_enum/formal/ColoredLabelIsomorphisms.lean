module
public import ColoredLabelPermutations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {I : Type z}

open Classical

abbrev ColoredLabelIso (sourceTag : V → I) (targetTag : W → I) :=
  {labels : LabelIso V W // ∀ v, targetTag (labels.forward v) = sourceTag v}

theorem colored_label_inverse_tag (sourceTag : V → I) (targetTag : W → I)
    (labels : ColoredLabelIso sourceTag targetTag) (v : W) :
    sourceTag (labels.val.backward v) = targetTag v :=
  (labels.property (labels.val.backward v)).symm.trans (congrArg targetTag (labels.val.right_inverse v))

def coloredLabelIsoFiber (sourceTag : V → I) (targetTag : W → I)
    (labels : ColoredLabelIso sourceTag targetTag) (i : I) :
    LabelIso (TagFiber sourceTag i) (TagFiber targetTag i) where
  forward := fun v => ⟨labels.val.forward v.val, (labels.property v.val).trans v.property⟩
  backward := fun v => ⟨labels.val.backward v.val,
    (colored_label_inverse_tag sourceTag targetTag labels v.val).trans v.property⟩
  left_inverse := fun v => Subtype.ext (labels.val.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (labels.val.right_inverse v.val)

def coloredLabelIsoAssemble (sourceTag : V → I) (targetTag : W → I)
    (labels : ∀ i, LabelIso (TagFiber sourceTag i) (TagFiber targetTag i)) :
    ColoredLabelIso sourceTag targetTag :=
  ⟨(tagFiberCoordinates sourceTag).trans ((fiberwiseLabelIso labels).trans (tagFiberCoordinates targetTag).symm),
    fun v => ((labels (sourceTag v)).forward ⟨v, rfl⟩).property⟩

noncomputable def equalColorSizeLabels (source : FiniteListing V) (target : FiniteListing W)
    (sourceTag : V → I) (targetTag : W → I)
    (same : ∀ i, (tagFiberListing source sourceTag i).elements.length =
      (tagFiberListing target targetTag i).elements.length) : ColoredLabelIso sourceTag targetTag :=
  coloredLabelIsoAssemble sourceTag targetTag (fun i =>
    equalSizeLabelIso (tagFiberListing source sourceTag i) (tagFiberListing target targetTag i) (same i))

theorem colored_label_fiber_sizes (source : FiniteListing V) (target : FiniteListing W)
    (sourceTag : V → I) (targetTag : W → I) (labels : ColoredLabelIso sourceTag targetTag) (i : I) :
    (tagFiberListing source sourceTag i).elements.length =
      (tagFiberListing target targetTag i).elements.length :=
  bijection_listing_length _ _ (coloredLabelIsoFiber sourceTag targetTag labels i).forward
    (coloredLabelIsoFiber sourceTag targetTag labels i).backward
    (coloredLabelIsoFiber sourceTag targetTag labels i).left_inverse
    (coloredLabelIsoFiber sourceTag targetTag labels i).right_inverse

theorem colored_labels_exist_iff_sizes (source : FiniteListing V) (target : FiniteListing W)
    (sourceTag : V → I) (targetTag : W → I) :
    Nonempty (ColoredLabelIso sourceTag targetTag) ↔
      ∀ i, (tagFiberListing source sourceTag i).elements.length =
        (tagFiberListing target targetTag i).elements.length :=
  ⟨fun ⟨labels⟩ => colored_label_fiber_sizes source target sourceTag targetTag labels,
    fun same => ⟨equalColorSizeLabels source target sourceTag targetTag same⟩⟩

def labelIsoBetweenBaseLabels (base : LabelIso V W) : LabelIso (LabelIso V V) (LabelIso V W) where
  forward := fun labels => labels.trans base
  backward := fun labels => labels.trans base.symm
  left_inverse := by
    intro labels
    apply label_iso_ext
    intro v
    exact base.left_inverse (labels.forward v)
  right_inverse := by
    intro labels
    apply label_iso_ext
    intro v
    exact base.right_inverse (labels.forward v)

noncomputable def labelIsoBetweenListing (source : FiniteListing V) (base : LabelIso V W) :
    FiniteListing (LabelIso V W) :=
  listingFromCover ((labelIsoListing source).elements.map (labelIsoBetweenBaseLabels base).forward)
    (fun labels => List.mem_map.mpr ⟨(labelIsoBetweenBaseLabels base).backward labels,
      (labelIsoListing source).complete _, (labelIsoBetweenBaseLabels base).right_inverse labels⟩)

noncomputable def coloredLabelIsoListing (source : FiniteListing V) (sourceTag : V → I) (targetTag : W → I)
    (base : ColoredLabelIso sourceTag targetTag) : FiniteListing (ColoredLabelIso sourceTag targetTag) :=
  subtypeListing (labelIsoBetweenListing source base.val)
    (fun labels => ∀ v, targetTag (labels.forward v) = sourceTag v)

def coloredLabelIsoBaseLabels (sourceTag : V → I) (targetTag : W → I)
    (base : ColoredLabelIso sourceTag targetTag) :
    LabelIso (ColoredPermutation sourceTag) (ColoredLabelIso sourceTag targetTag) where
  forward := fun labels => ⟨labels.val.trans base.val,
    fun v => (base.property (labels.val.forward v)).trans (labels.property v)⟩
  backward := fun labels => ⟨labels.val.trans base.val.symm,
    fun v => (colored_label_inverse_tag sourceTag targetTag base (labels.val.forward v)).trans (labels.property v)⟩
  left_inverse := by
    intro labels
    apply Subtype.ext
    exact (labelIsoBetweenBaseLabels base.val).left_inverse labels.val
  right_inverse := by
    intro labels
    apply Subtype.ext
    exact (labelIsoBetweenBaseLabels base.val).right_inverse labels.val

/-- A fixed compatible labeling identifies all compatible labelings with
independent permutations within their color fibers. -/
theorem colored_label_factorial_product (source : FiniteListing V) (classes : FiniteListing I)
    (sourceTag : V → I) (targetTag : W → I) (base : ColoredLabelIso sourceTag targetTag) :
    (coloredLabelIsoListing source sourceTag targetTag base).elements.length =
      (classes.elements.map (fun i => Factorial (tagFiberListing source sourceTag i).elements.length)).prod := by
  let labels := coloredLabelIsoBaseLabels sourceTag targetTag base
  have counted := bijection_listing_length (coloredPermutationListing source sourceTag)
    (coloredLabelIsoListing source sourceTag targetTag base) labels.forward labels.backward
    labels.left_inverse labels.right_inverse
  exact counted.symm.trans (colored_permutation_factorial_product source classes sourceTag)

end ReducibleFlow.Formal

