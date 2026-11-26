module
public import LayerPrefixSourceEligibility

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

theorem layer_no_previous_column_impossible (profile : LayerIncomingProfile C F)
    (later : profile.first = false) (noForcedPrevious : ¬ LayerForcedPrevious profile)
    (noPreviousFree : ∀ f, ¬ profile.previousFrees f) (bits : LayerIncomingBits F) :
    ¬ LayerColumnGood profile bits := by
  intro good
  rw [LayerColumnGood, later] at good
  simp only [Bool.false_eq_true, if_false] at good
  rcases good.1 with forced | chosen
  · exact noForcedPrevious forced
  · obtain ⟨f, _, previous⟩ := chosen
    exact noPreviousFree f previous

theorem layer_no_previous_column_signed_zero (profile : LayerIncomingProfile C F)
    (later : profile.first = false) (noForcedPrevious : ¬ LayerForcedPrevious profile)
    (noPreviousFree : ∀ f, ¬ profile.previousFrees f) (bits : LayerIncomingBits F) :
    (layerIncomingRegimeListing.elements.map (layerIncomingRegimeWeight profile bits)).sum = 0 := by
  rw [layer_incoming_regime_indicator,
    if_neg (layer_no_previous_column_impossible profile later noForcedPrevious noPreviousFree bits)]

theorem layer_no_previous_target_signed_zero (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (target : V)
    (later : (profiles target).first = false)
    (noForcedPrevious : ¬ LayerForcedPrevious (profiles target))
    (noPreviousFree : ∀ f, ¬ (profiles target).previousFrees f)
    (weight : LayerIncomingConfiguration profiles → Int) :
    ((layerEnabledRegimeAssignmentListing vertices profiles).elements.map (fun regimes =>
      layerRegimeAssignmentSign vertices regimes.val *
        ((layerRegimeConfigurationListing vertices frees profiles regimes.val).elements.map
          (fun config => weight config.val)).sum)).sum = 0 := by
  rw [layer_enabled_regime_weighted_sieve]
  have empty : (layerGoodConfigurationListing vertices frees profiles).elements = [] := by
    cases shape : (layerGoodConfigurationListing vertices frees profiles).elements with
    | nil => rfl
    | cons config rest =>
      exact False.elim (layer_no_previous_column_impossible (profiles target) later
        noForcedPrevious noPreviousFree (config.val target).val (config.property target))
  rw [empty]
  rfl

def layerRootOnlyConfiguration (profiles : V → LayerIncomingProfile C F) :
    LayerIncomingConfiguration profiles :=
  fun _ => ⟨⟨true, fun _ => False⟩, fun _ impossible => False.elim impossible⟩

theorem layer_root_only_configuration_good (profiles : V → LayerIncomingProfile C F)
    (first : ∀ v, (profiles v).first = true) (noForced : ∀ v c, ¬ (profiles v).forced c) :
    LayerConfigurationGood profiles (layerRootOnlyConfiguration profiles) := by
  intro v
  change (if (profiles v).first then LayerOnlyRootIncoming (profiles v)
    (layerRootOnlyConfiguration profiles v).val else _) 
  rw [first v]
  exact ⟨rfl, noForced v, fun _ impossible => impossible⟩

theorem layer_first_configuration_unique (profiles : V → LayerIncomingProfile C F)
    (first : ∀ v, (profiles v).first = true) (config : LayerIncomingConfiguration profiles)
    (good : LayerConfigurationGood profiles config) :
    config = layerRootOnlyConfiguration profiles := by
  funext v
  apply Subtype.ext
  apply layer_incoming_bits_ext
  · have atTarget := good v
    rw [LayerColumnGood, first v] at atTarget
    exact atTarget.1
  · funext f
    apply propext
    have atTarget := good v
    rw [LayerColumnGood, first v] at atTarget
    exact ⟨fun edge => False.elim (atTarget.2.2 f edge), False.elim⟩

def layerFirstConfigurationLabels (profiles : V → LayerIncomingProfile C F)
    (first : ∀ v, (profiles v).first = true) (noForced : ∀ v c, ¬ (profiles v).forced c) :
    LabelIso {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} Unit where
  forward := fun _ => ()
  backward := fun _ => ⟨layerRootOnlyConfiguration profiles, layer_root_only_configuration_good profiles first noForced⟩
  left_inverse := fun config => Subtype.ext (layer_first_configuration_unique profiles first config.val config.property).symm
  right_inverse := fun value => by cases value; rfl

theorem layer_first_configuration_count (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (first : ∀ v, (profiles v).first = true)
    (noForced : ∀ v c, ¬ (profiles v).forced c) :
    finiteCardinality ⟨layerGoodConfigurationListing vertices frees profiles⟩ = 1 := by
  let labels := layerFirstConfigurationLabels profiles first noForced
  rw [cardinality_bijection _ ⟨unitListing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact cardinality_from_listing _ unitListing

theorem layer_prefix_depth_one_first (plan : LayerPrefixPlan C F) (depthOne : plan.depth = 1)
    (target : LayerPlacedNode plan) : (layerPrefixProfile plan target).first = true := by
  have bounded := plan.bounded target.val
  rw [depthOne] at bounded
  have active := target.property
  have rank : plan.position target.val = 1 := by omega
  simp [layerPrefixProfile, rank]

/-- A genuine one-layer prefix has exactly its root-fed configuration;
no first-layer signed-regime or incoming-free multiplicity is missing. -/
theorem layer_prefix_depth_one_configuration_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (depthOne : plan.depth = 1) :
    finiteCardinality ⟨layerGoodConfigurationListing (layerPlacedNodeListing cones frees plan) frees
      (layerPrefixProfile plan)⟩ = 1 :=
  layer_first_configuration_count (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
    (layer_prefix_depth_one_first plan depthOne)
    (fun target => layer_prefix_first_no_forced plan target (layer_prefix_depth_one_first plan depthOne target))

theorem layer_first_direct_size (vertices : FiniteListing V) (profiles : V → LayerIncomingProfile C F)
    (first : ∀ v, (profiles v).first = true) (config : LayerIncomingConfiguration profiles)
    (good : LayerConfigurationGood profiles config) :
    selectionSize vertices.elements (fun v => (config v).val.direct = true) = vertices.elements.length := by
  rw [layer_first_configuration_unique profiles first config good]
  simp [selectionSize, layerRootOnlyConfiguration]

theorem layer_first_free_indegree_zero (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (first : ∀ v, (profiles v).first = true) (config : LayerIncomingConfiguration profiles)
    (good : LayerConfigurationGood profiles config) (target : V) :
    selectionSize frees.elements (config target).val.freeSources = 0 := by
  rw [← selection_size_listing]
  have empty : (subtypeListing frees (config target).val.freeSources).elements = [] := by
    cases shape : (subtypeListing frees (config target).val.freeSources).elements with
    | nil => rfl
    | cons source rest =>
      have atTarget := good target
      rw [LayerColumnGood, first target] at atTarget
      exact False.elim (atTarget.2.2 source.val source.property)
  rw [empty]
  rfl

theorem layer_first_configuration_weighted_sum (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (first : ∀ v, (profiles v).first = true)
    (noForced : ∀ v c, ¬ (profiles v).forced c)
    (weight : LayerIncomingConfiguration profiles → Int) :
    ((layerGoodConfigurationListing vertices frees profiles).elements.map
      (fun config => weight config.val)).sum = weight (layerRootOnlyConfiguration profiles) := by
  have relabeled := weighted_sum_relabel_integer
    (layerGoodConfigurationListing vertices frees profiles) unitListing
    (layerFirstConfigurationLabels profiles first noForced)
    (fun config => weight config.val) (fun _ => weight (layerRootOnlyConfiguration profiles))
    (fun config => congrArg weight (layer_first_configuration_unique profiles first config.val config.property))
  simpa only [unitListing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] using relabeled

end ReducibleFlow.Formal

