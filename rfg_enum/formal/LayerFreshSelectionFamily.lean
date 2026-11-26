module
public import LayerFreshRegimeClasses
public import LayerFutureSelections

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

abbrev LayerFreshAllowed (plan : LayerPrefixPlan C F) (f : F) : Prop :=
  plan.position (.inr f) = 0 ∧ plan.ret ≠ some f

abbrev LayerFreshVertex (plan : LayerPrefixPlan C F) := {f : F // LayerFreshAllowed plan f}

noncomputable def layerFreshSelectedCount (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) : Nat :=
  selectionSize (layerUnplacedFreeListing frees plan).elements (fun f => selected (.inr f.val))

def layerReplaceFreshPredicate (plan : LayerPrefixPlan C F) (base : Sum C F → Prop)
    (fresh : LayerFreshVertex plan → Prop) : Sum C F → Prop
  | .inl c => base (.inl c)
  | .inr f => (plan.ret = some f ∧ base (.inr f)) ∨ subsetExtension (LayerFreshAllowed plan) fresh f

theorem layer_replace_fresh_mark (plan : LayerPrefixPlan C F) (base : Sum C F → Prop)
    (fresh : LayerFreshVertex plan → Prop) (f : LayerFreshVertex plan) :
    layerReplaceFreshPredicate plan base fresh (.inr f.val) ↔ fresh f := by
  constructor
  · rintro (⟨named, _⟩ | ⟨_, chosen⟩)
    · exact False.elim (f.property.2 named)
    · exact chosen
  · intro chosen
    exact Or.inr ⟨f.property, chosen⟩

theorem layer_replace_fresh_return_mark (plan : LayerPrefixPlan C F) (base : Sum C F → Prop)
    (fresh : LayerFreshVertex plan → Prop) (f : F) (named : plan.ret = some f) :
    layerReplaceFreshPredicate plan base fresh (.inr f) ↔ base (.inr f) := by
  constructor
  · rintro (⟨_, chosen⟩ | ⟨allowed, _⟩)
    · exact chosen
    · exact False.elim (allowed.2 named)
  · intro chosen
    exact Or.inl ⟨named, chosen⟩

theorem layer_replace_fresh_count (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : Sum C F → Prop) (fresh : LayerFreshVertex plan → Prop) :
    layerFreshSelectedCount frees plan (layerReplaceFreshPredicate plan base fresh) =
      selectionSize (layerUnplacedFreeListing frees plan).elements fresh := by
  unfold layerFreshSelectedCount
  have flags : (fun f : LayerFreshVertex plan => layerReplaceFreshPredicate plan base fresh (.inr f.val)) = fresh :=
    funext (fun f => propext (layer_replace_fresh_mark plan base fresh f))
  rw [flags]

theorem layer_replace_fresh_selection_spec (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan)
    (fresh : {chosen : LayerFreshVertex plan → Prop //
      selectionSize (layerUnplacedFreeListing frees plan).elements chosen =
        layerFreshSelectedCount frees plan base.val}) :
    LayerNextSelectionSpec plan (layerReplaceFreshPredicate plan base.val fresh.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro node chosen
    cases node with
    | inl c => exact base.property.1 (.inl c) chosen
    | inr f =>
      rcases chosen with ⟨_, hit⟩ | ⟨allowed, _⟩
      · exact base.property.1 (.inr f) hit
      · exact allowed.1
  · intro a c edge chosen
    exact base.property.2.1 a c edge chosen
  · obtain ⟨node, chosen⟩ := base.property.2.2
    cases node with
    | inl c => exact ⟨.inl c, chosen⟩
    | inr f =>
      by_cases named : plan.ret = some f
      · exact ⟨.inr f, Or.inl ⟨named, chosen⟩⟩
      · have allowed : LayerFreshAllowed plan f := ⟨base.property.1 (.inr f) chosen, named⟩
        have positive : 0 < layerFreshSelectedCount frees plan base.val :=
          (selection_size_positive_iff_exists (layerUnplacedFreeListing frees plan)
            (fun f => base.val (.inr f.val))).mpr ⟨⟨f, allowed⟩, chosen⟩
        have newPositive : 0 < selectionSize (layerUnplacedFreeListing frees plan).elements fresh.val := by
          rw [fresh.property]
          exact positive
        obtain ⟨g, hit⟩ := (selection_size_positive_iff_exists
          (layerUnplacedFreeListing frees plan) fresh.val).mp newPositive
        exact ⟨.inr g.val, (layer_replace_fresh_mark plan base.val fresh.val g).mpr hit⟩

noncomputable def layerReplaceFreshSelection (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan)
    (fresh : {chosen : LayerFreshVertex plan → Prop //
      selectionSize (layerUnplacedFreeListing frees plan).elements chosen =
        layerFreshSelectedCount frees plan base.val}) : LayerNextSelection plan :=
  ⟨layerReplaceFreshPredicate plan base.val fresh.val, layer_replace_fresh_selection_spec frees plan base fresh⟩

def LayerFreshSelectionFamilySpec (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base actual : LayerNextSelection plan) : Prop :=
  (∀ c, actual.val (.inl c) ↔ base.val (.inl c)) ∧
    (∀ f, plan.ret = some f → (actual.val (.inr f) ↔ base.val (.inr f))) ∧
      layerFreshSelectedCount frees plan actual.val = layerFreshSelectedCount frees plan base.val

abbrev LayerFreshSelectionFamily (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) :=
  {actual : LayerNextSelection plan // LayerFreshSelectionFamilySpec frees plan base actual}

noncomputable def layerFreshSelectionFamilyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (base : LayerNextSelection plan) :
    FiniteListing (LayerFreshSelectionFamily frees plan base) :=
  subtypeListing (layerNextSelectionListing cones frees plan) (LayerFreshSelectionFamilySpec frees plan base)

noncomputable def layerFreshSubsetToSelection (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan)
    (fresh : {chosen : LayerFreshVertex plan → Prop //
      selectionSize (layerUnplacedFreeListing frees plan).elements chosen =
        layerFreshSelectedCount frees plan base.val}) : LayerFreshSelectionFamily frees plan base :=
  ⟨layerReplaceFreshSelection frees plan base fresh, fun _ => Iff.rfl,
    layer_replace_fresh_return_mark plan base.val fresh.val,
    (layer_replace_fresh_count frees plan base.val fresh.val).trans fresh.property⟩

def layerFreshSelectionToSubset (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) :
    {chosen : LayerFreshVertex plan → Prop //
      selectionSize (layerUnplacedFreeListing frees plan).elements chosen =
        layerFreshSelectedCount frees plan base.val} :=
  ⟨fun f => actual.val.val (.inr f.val), actual.property.2.2⟩

theorem layer_fresh_selection_subset_inverse (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan)
    (fresh : {chosen : LayerFreshVertex plan → Prop //
      selectionSize (layerUnplacedFreeListing frees plan).elements chosen =
        layerFreshSelectedCount frees plan base.val}) :
    layerFreshSelectionToSubset frees plan base (layerFreshSubsetToSelection frees plan base fresh) = fresh := by
  apply Subtype.ext
  funext f
  exact propext (layer_replace_fresh_mark plan base.val fresh.val f)

theorem layer_fresh_subset_selection_inverse (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base : LayerNextSelection plan) (actual : LayerFreshSelectionFamily frees plan base) :
    layerFreshSubsetToSelection frees plan base (layerFreshSelectionToSubset frees plan base actual) = actual := by
  apply Subtype.ext
  apply Subtype.ext
  funext node
  apply propext
  cases node with
  | inl c => exact (actual.property.1 c).symm
  | inr f =>
    by_cases named : plan.ret = some f
    · exact (layer_replace_fresh_return_mark plan base.val _ f named).trans
        (actual.property.2.1 f named).symm
    · constructor
      · rintro (⟨returnNode, _⟩ | ⟨_, chosen⟩)
        · exact False.elim (named returnNode)
        · exact chosen
      · intro chosen
        exact Or.inr ⟨⟨actual.val.property.1 (.inr f) chosen, named⟩, chosen⟩

noncomputable def layerFreshSelectionSubsetLabels (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (base : LayerNextSelection plan) :
    LabelIso {chosen : LayerFreshVertex plan → Prop //
      selectionSize (layerUnplacedFreeListing frees plan).elements chosen =
        layerFreshSelectedCount frees plan base.val}
      (LayerFreshSelectionFamily frees plan base) where
  forward := layerFreshSubsetToSelection frees plan base
  backward := layerFreshSelectionToSubset frees plan base
  left_inverse := layer_fresh_selection_subset_inverse frees plan base
  right_inverse := layer_fresh_subset_selection_inverse frees plan base

/-- The full literal next-selection fiber, at fixed cone and return
choices and fixed k_f, has exactly binomial(u,k_f) members. -/
theorem layer_fresh_selection_family_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (base : LayerNextSelection plan) :
    finiteCardinality ⟨layerFreshSelectionFamilyListing cones frees plan base⟩ =
      Binomial (selectionSize frees.elements (LayerFreshAllowed plan))
        (layerFreshSelectedCount frees plan base.val) := by
  let labels := layerFreshSelectionSubsetLabels frees plan base
  rw [cardinality_bijection _ ⟨subsetSizeListing (layerUnplacedFreeListing frees plan)
      (layerFreshSelectedCount frees plan base.val)⟩
    labels.backward labels.forward labels.right_inverse labels.left_inverse,
    finite_subset_size_count]
  change Binomial (subtypeListing frees (LayerFreshAllowed plan)).elements.length _ = _
  rw [selection_size_listing]

end ReducibleFlow.Formal

