module
public import LayerPrefixTargetSplit
public import LayerConfigurationTargetTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

abbrev LayerGoodPrefixConfiguration (plan : LayerPrefixPlan C F) :=
  {config : LayerIncomingConfiguration (layerPrefixProfile plan) //
    LayerConfigurationGood (layerPrefixProfile plan) config}

abbrev LayerGoodNextConfiguration (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) :=
  {config : LayerIncomingConfiguration (LayerNextProfiles plan selected) //
    LayerConfigurationGood (LayerNextProfiles plan selected) config}

/-- Restrict a genuine next-prefix edge configuration to the old targets
and to the new targets. The reverse map takes their disjoint union. -/
noncomputable def layerPrefixConfigurationExtensionLabels (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (unplaced : ∀ v, selected v → plan.position v = 0)
    (ready : LayerNextFocusReady plan selected) :
    LabelIso (LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready))
      (LayerGoodPrefixConfiguration plan × LayerGoodNextConfiguration plan selected) :=
  (layerGoodConfigurationTargetLabels (layerPrefixTargetSplitLabels plan selected unplaced ready)
    (layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready))
    (layerSplitIncomingProfile plan selected)
    (layer_split_incoming_profile_at_forward plan selected unplaced ready)).trans
      (layerGoodConfigurationSumLabels (layerPrefixProfile plan) (LayerNextProfiles plan selected))

theorem layer_prefix_configuration_extension_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected) :
    finiteCardinality ⟨layerGoodConfigurationListing
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)) frees
      (layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready))⟩ =
      finiteCardinality ⟨layerGoodConfigurationListing (layerPlacedNodeListing cones frees plan) frees
        (layerPrefixProfile plan)⟩ *
      finiteCardinality ⟨layerGoodConfigurationListing (layerNextTargetListing cones frees selected) frees
        (LayerNextProfiles plan selected)⟩ := by
  let old := layerGoodConfigurationListing (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
  let fresh := layerGoodConfigurationListing (layerNextTargetListing cones frees selected) frees
    (LayerNextProfiles plan selected)
  let labels := layerPrefixConfigurationExtensionLabels plan selected unplaced ready
  have count := cardinality_bijection
    ⟨layerGoodConfigurationListing
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)) frees
      (layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready))⟩
    ⟨productListing old fresh⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse
  exact count.trans (cardinality_product ⟨old⟩ ⟨fresh⟩ ⟨productListing old fresh⟩)

theorem layer_prefix_configuration_extension_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (weight : LayerGoodPrefixConfiguration plan × LayerGoodNextConfiguration plan selected → Int) :
    ((layerGoodConfigurationListing
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)) frees
      (layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready))).elements.map
        (fun config => weight ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config))).sum =
      ((productListing
        (layerGoodConfigurationListing (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan))
        (layerGoodConfigurationListing (layerNextTargetListing cones frees selected) frees
          (LayerNextProfiles plan selected))).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (layerPrefixConfigurationExtensionLabels plan selected unplaced ready)
    _ weight (fun _ => rfl)

noncomputable def layerPrefixExtensionRestriction (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) :
    LayerGoodPrefixConfiguration plan :=
  ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst

abbrev LayerFixedPrefixExtension (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (history : LayerGoodPrefixConfiguration plan) :=
  {config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready) //
    layerPrefixExtensionRestriction plan selected unplaced ready config = history}

/-- A fixed actual old edge history has exactly the new-column family of
extensions. No invariance assumption about compressed DP states is used. -/
noncomputable def layerFixedPrefixExtensionLabels (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (history : LayerGoodPrefixConfiguration plan) :
    LabelIso (LayerFixedPrefixExtension plan selected unplaced ready history)
      (LayerGoodNextConfiguration plan selected) where
  forward := fun extension =>
    ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward extension.val).snd
  backward := fun fresh =>
    ⟨(layerPrefixConfigurationExtensionLabels plan selected unplaced ready).backward (history, fresh), by
      change ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).backward (history, fresh))).fst = history
      rw [(layerPrefixConfigurationExtensionLabels plan selected unplaced ready).right_inverse]⟩
  left_inverse := by
    intro extension
    apply Subtype.ext
    change (layerPrefixConfigurationExtensionLabels plan selected unplaced ready).backward
      (history, ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward extension.val).snd) =
      extension.val
    have pair :
        (history, ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward extension.val).snd) =
          (layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward extension.val :=
      Prod.ext extension.property.symm rfl
    rw [pair, (layerPrefixConfigurationExtensionLabels plan selected unplaced ready).left_inverse]
  right_inverse := by
    intro fresh
    change ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward
      ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).backward (history, fresh))).snd = fresh
    rw [(layerPrefixConfigurationExtensionLabels plan selected unplaced ready).right_inverse]

noncomputable def layerFixedPrefixExtensionListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (history : LayerGoodPrefixConfiguration plan) :
    FiniteListing (LayerFixedPrefixExtension plan selected unplaced ready history) :=
  subtypeListing
    (layerGoodConfigurationListing
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)) frees
      (layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready)))
    (fun config => layerPrefixExtensionRestriction plan selected unplaced ready config = history)

theorem layer_fixed_prefix_extension_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (history : LayerGoodPrefixConfiguration plan) :
    finiteCardinality ⟨layerFixedPrefixExtensionListing cones frees plan selected unplaced ready history⟩ =
      finiteCardinality ⟨layerGoodConfigurationListing (layerNextTargetListing cones frees selected) frees
        (LayerNextProfiles plan selected)⟩ :=
  cardinality_bijection _ _ (layerFixedPrefixExtensionLabels plan selected unplaced ready history).forward
    (layerFixedPrefixExtensionLabels plan selected unplaced ready history).backward
    (layerFixedPrefixExtensionLabels plan selected unplaced ready history).left_inverse
    (layerFixedPrefixExtensionLabels plan selected unplaced ready history).right_inverse

theorem layer_fixed_prefix_extension_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (history : LayerGoodPrefixConfiguration plan)
    (weight : LayerGoodNextConfiguration plan selected → Int) :
    ((layerFixedPrefixExtensionListing cones frees plan selected unplaced ready history).elements.map
      (fun extension => weight ((layerFixedPrefixExtensionLabels plan selected unplaced ready history).forward extension))).sum =
      ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected) frees
        (LayerNextProfiles plan selected)).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (layerFixedPrefixExtensionLabels plan selected unplaced ready history)
    _ weight (fun _ => rfl)

end ReducibleFlow.Formal

