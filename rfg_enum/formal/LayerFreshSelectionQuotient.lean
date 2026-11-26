module
public import LayerFreshSelectionFactors
public import FiniteImageWeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerSelectionReturnBit (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) : Bool :=
  decide (∃ f, plan.ret = some f ∧ selected (.inr f))

theorem layer_selection_return_bit_at (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (f : F) (named : plan.ret = some f) :
    layerSelectionReturnBit plan selected = true ↔ selected (.inr f) := by
  unfold layerSelectionReturnBit
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨g, returnNode, chosen⟩
    have same : g = f := Option.some.inj (returnNode.symm.trans named)
    exact same ▸ chosen
  · intro chosen
    exact ⟨f, named, chosen⟩

/-- All literal cone choices and the separate return choice remain in
the key. Only ordinary fresh-free labels are replaced by their count. -/
noncomputable def layerFreshSelectionKey (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) : ((C → Prop) × Bool) × Nat :=
  ((fun c => selected.val (.inl c), layerSelectionReturnBit plan selected.val),
    layerFreshSelectedCount frees plan selected.val)

theorem layer_fresh_selection_key_eq_iff_family (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (base actual : LayerNextSelection plan) :
    layerFreshSelectionKey frees plan base = layerFreshSelectionKey frees plan actual ↔
      LayerFreshSelectionFamilySpec frees plan base actual := by
  constructor
  · intro same
    have cones := congrArg (fun tag => tag.fst.fst) same
    have returnBit := congrArg (fun tag => tag.fst.snd) same
    have count := congrArg Prod.snd same
    refine ⟨fun c => ?_, ?_, count.symm⟩
    · exact (Iff.of_eq (congrFun cones c)).symm
    · intro f named
      exact (layer_selection_return_bit_at plan actual.val f named).symm.trans
        ((Iff.of_eq (congrArg (fun bit => bit = true) returnBit)).symm.trans
          (layer_selection_return_bit_at plan base.val f named))
  · rintro ⟨cones, returns, count⟩
    apply Prod.ext
    · apply Prod.ext
      · exact funext (fun c => propext (cones c).symm)
      · apply Bool.eq_iff_iff.mpr
        change decide (∃ f, plan.ret = some f ∧ base.val (.inr f)) = true ↔
          decide (∃ f, plan.ret = some f ∧ actual.val (.inr f)) = true
        rw [decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨fun ⟨f, named, chosen⟩ => ⟨f, named, (returns f named).mpr chosen⟩,
          fun ⟨f, named, chosen⟩ => ⟨f, named, (returns f named).mp chosen⟩⟩
    · exact count.symm

abbrev LayerFreshSelectionClass (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :=
  FiniteTagImage (layerFreshSelectionKey frees plan)

noncomputable def layerFreshSelectionClassTag (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) : LayerFreshSelectionClass frees plan :=
  finiteTagImageTag (layerFreshSelectionKey frees plan) selected

noncomputable def layerFreshSelectionClassListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerFreshSelectionClass frees plan) :=
  finiteTagImageListing (layerNextSelectionListing cones frees plan) (layerFreshSelectionKey frees plan)

noncomputable def layerFreshSelectionClassSample (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (classIndex : LayerFreshSelectionClass frees plan) : LayerNextSelection plan :=
  Classical.choose classIndex.property

theorem layer_fresh_selection_class_sample (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (classIndex : LayerFreshSelectionClass frees plan) :
    layerFreshSelectionKey frees plan (layerFreshSelectionClassSample frees plan classIndex) = classIndex.val :=
  Classical.choose_spec classIndex.property

noncomputable def layerFreshSelectionFiberLabels (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (classIndex : LayerFreshSelectionClass frees plan) :
    LabelIso (TagFiber (layerFreshSelectionClassTag frees plan) classIndex)
      (LayerFreshSelectionFamily frees plan (layerFreshSelectionClassSample frees plan classIndex)) where
  forward actual := ⟨actual.val, (layer_fresh_selection_key_eq_iff_family frees plan _ actual.val).mp
    ((layer_fresh_selection_class_sample frees plan classIndex).trans
      (congrArg Subtype.val actual.property).symm)⟩
  backward actual := ⟨actual.val, Subtype.ext
    (((layer_fresh_selection_key_eq_iff_family frees plan _ actual.val).mpr actual.property).symm.trans
      (layer_fresh_selection_class_sample frees plan classIndex))⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_fresh_selection_class_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (classIndex : LayerFreshSelectionClass frees plan) :
    finiteCardinality ⟨tagFiberListing (layerNextSelectionListing cones frees plan)
      (layerFreshSelectionClassTag frees plan) classIndex⟩ =
      Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd := by
  let labels := layerFreshSelectionFiberLabels frees plan classIndex
  rw [cardinality_bijection _ ⟨layerFreshSelectionFamilyListing cones frees plan
      (layerFreshSelectionClassSample frees plan classIndex)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse,
    layer_fresh_selection_family_count cones frees plan (layerFreshSelectionClassSample frees plan classIndex)]
  have count : layerFreshSelectedCount frees plan (layerFreshSelectionClassSample frees plan classIndex).val =
      classIndex.val.snd := congrArg Prod.snd (layer_fresh_selection_class_sample frees plan classIndex)
  rw [count]

noncomputable local instance (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :
    DecidableEq (LayerFreshSelectionClass frees plan) := Classical.typeDecidableEq _

theorem layer_fresh_selection_class_multiplicity (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (classIndex : LayerFreshSelectionClass frees plan) :
    ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
      if layerFreshSelectionClassTag frees plan selected = classIndex then (1 : Int) else 0)).sum =
      (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) := by
  rw [sum_map_indicator_filter_integer, Int.mul_one]
  change (selectionSize (layerNextSelectionListing cones frees plan).elements
    (fun selected => layerFreshSelectionClassTag frees plan selected = classIndex) : Int) = _
  rw [← selection_size_listing]
  have count := layer_fresh_selection_class_count cones frees plan classIndex
  rw [cardinality_from_listing _ (tagFiberListing (layerNextSelectionListing cones frees plan)
    (layerFreshSelectionClassTag frees plan) classIndex)] at count
  exact congrArg (fun n : Nat => (n : Int)) count

theorem layer_fresh_selection_class_plain_constant (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool)
    (first second : LayerNextSelection plan)
    (same : layerFreshSelectionClassTag frees plan first = layerFreshSelectionClassTag frees plan second) :
    layerFuturePlainSignedStep cones frees layers plan first old key =
      layerFuturePlainSignedStep cones frees layers plan second old key :=
  layer_fresh_selection_plain_step cones frees layers plan first
    ⟨second, (layer_fresh_selection_key_eq_iff_family frees plan first second).mp (congrArg Subtype.val same)⟩
    old idle key

theorem layer_fresh_selection_class_refined_constant (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) (first second : LayerNextSelection plan)
    (same : layerFreshSelectionClassTag frees plan first = layerFreshSelectionClassTag frees plan second) :
    layerFutureRefinedSignedStep cones frees layers plan first old key histogram =
      layerFutureRefinedSignedStep cones frees layers plan second old key histogram :=
  layer_fresh_selection_refined_step cones frees layers plan first
    ⟨second, (layer_fresh_selection_key_eq_iff_family frees plan first second).mp (congrArg Subtype.val same)⟩
    old idle key histogram

end ReducibleFlow.Formal

