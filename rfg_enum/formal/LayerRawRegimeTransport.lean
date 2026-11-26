module
public import LayerCohortNextLabels
public import AnchorKernelAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {C : Type u} {F : Type w} {G : Type z}

open Classical

/-- Every signed regime, including the negative singleton branch, is
preserved under an exact free-source profile correspondence. -/
theorem layer_free_regime_enabled_transport (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) (regime : LayerIncomingRegime) :
    LayerIncomingRegimeEnabled second regime ↔ LayerIncomingRegimeEnabled first regime := by
  cases regime <;> simp only [LayerIncomingRegimeEnabled, same.firstLayer,
    layer_free_transport_forced_previous labels first second same,
    layer_free_transport_singleton labels first second same]

theorem layer_free_regime_matches_transport (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) (bits : LayerIncomingBits F)
    (regime : LayerIncomingRegime) :
    LayerIncomingRegimeMatches second (transportLayerFreeBits labels bits) regime ↔
      LayerIncomingRegimeMatches first bits regime := by
  cases regime with
  | first => exact layer_free_transport_only_root labels first second same bits
  | unconstrained _ => rfl
  | pinned direct =>
    change (bits.direct = direct ∧
      ∀ g, second.previousFrees g → ¬ (transportLayerFreeBits labels bits).freeSources g) ↔
        (bits.direct = direct ∧ ∀ f, first.previousFrees f → ¬ bits.freeSources f)
    rw [layer_no_chosen_previous_iff, layer_no_chosen_previous_iff,
      layer_free_transport_chosen_previous labels first second same bits]
  | singleton =>
    change (bits.direct = false ∧ ∀ g, ¬ (transportLayerFreeBits labels bits).freeSources g) ↔
      (bits.direct = false ∧ ∀ f, ¬ bits.freeSources f)
    rw [layer_free_transport_no_sources]

/-- Unlike the accepted-configuration bijection, this map is defined on
all eligible columns, before signed-sieve cancellation. -/
noncomputable def layerRawCohortConfigurationLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node) :
    LabelIso (LayerIncomingConfiguration (LayerNextProfiles first firstSelected))
      (LayerIncomingConfiguration (LayerNextProfiles second secondSelected)) :=
  (layerFreeConfigurationLabels labels (LayerNextProfiles first firstSelected)
    (fun target => LayerNextProfiles second secondSelected
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))
    (fun target => layer_cohort_next_profile_match labels first second same target.val)).trans
      (layerIncomingConfigurationTargetLabels
        (layerSelectedFreeLabels labels firstSelected secondSelected marks)
        (fun target => LayerNextProfiles second secondSelected
          ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))
        (LayerNextProfiles second secondSelected) (fun _ => rfl))

theorem layer_raw_cohort_configuration_column (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected))
    (target : {node : Sum C F // firstSelected node}) :
    (((layerRawCohortConfigurationLabels labels first second same firstSelected secondSelected marks).forward config)
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target)).val =
        transportLayerFreeBits labels (config target).val := by
  change transportLayerFreeBits labels (config
    ((layerSelectedFreeLabels labels firstSelected secondSelected marks).backward
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target))).val = _
  rw [(layerSelectedFreeLabels labels firstSelected secondSelected marks).left_inverse]

/-- Regime compatibility transports termwise; no positivity or
acceptance condition on the signed branch is imposed. -/
theorem layer_raw_cohort_configuration_compatible (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (firstRegimes : {node : Sum C F // firstSelected node} → LayerIncomingRegime)
    (secondRegimes : {node : Sum C G // secondSelected node} → LayerIncomingRegime)
    (regimes : ∀ target, secondRegimes
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target) = firstRegimes target)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected)) :
    LayerRegimeConfigurationCompatible (LayerNextProfiles second secondSelected) secondRegimes
      ((layerRawCohortConfigurationLabels labels first second same firstSelected secondSelected marks).forward config) ↔
        LayerRegimeConfigurationCompatible (LayerNextProfiles first firstSelected) firstRegimes config := by
  let targets := layerSelectedFreeLabels labels firstSelected secondSelected marks
  have each : ∀ target, (LayerIncomingRegimeEnabled
      (LayerNextProfiles second secondSelected (targets.forward target)) (secondRegimes (targets.forward target)) ∧
      LayerIncomingRegimeMatches (LayerNextProfiles second secondSelected (targets.forward target))
        (((layerRawCohortConfigurationLabels labels first second same firstSelected secondSelected marks).forward config)
          (targets.forward target)).val (secondRegimes (targets.forward target))) ↔
      (LayerIncomingRegimeEnabled (LayerNextProfiles first firstSelected target) (firstRegimes target) ∧
        LayerIncomingRegimeMatches (LayerNextProfiles first firstSelected target) (config target).val
          (firstRegimes target)) := by
    intro target
    rw [regimes target, layer_raw_cohort_configuration_column]
    exact and_congr
      (layer_free_regime_enabled_transport labels _ _ (layer_cohort_next_profile_match labels first second same target.val) _)
      (layer_free_regime_matches_transport labels _ _ (layer_cohort_next_profile_match labels first second same target.val) _ _)
  constructor
  · intro compatible target
    exact (each target).mp (compatible (targets.forward target))
  · intro compatible target
    have transported := (each (targets.backward target)).mpr (compatible (targets.backward target))
    rw [targets.right_inverse] at transported
    exact transported

noncomputable def layerRawRegimeConfigurationLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (firstRegimes : {node : Sum C F // firstSelected node} → LayerIncomingRegime)
    (secondRegimes : {node : Sum C G // secondSelected node} → LayerIncomingRegime)
    (regimes : ∀ target, secondRegimes
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target) = firstRegimes target) :
    LabelIso {config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected) //
      LayerRegimeConfigurationCompatible (LayerNextProfiles first firstSelected) firstRegimes config}
      {config : LayerIncomingConfiguration (LayerNextProfiles second secondSelected) //
        LayerRegimeConfigurationCompatible (LayerNextProfiles second secondSelected) secondRegimes config} :=
  markedSubtypeLabels
    (layerRawCohortConfigurationLabels labels first second same firstSelected secondSelected marks) _ _
    (layer_raw_cohort_configuration_compatible labels first second same firstSelected secondSelected marks
      firstRegimes secondRegimes regimes)

theorem layer_raw_regime_sign_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (firstRegimes : {node : Sum C F // firstSelected node} → LayerIncomingRegime)
    (secondRegimes : {node : Sum C G // secondSelected node} → LayerIncomingRegime)
    (regimes : ∀ target, secondRegimes
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target) = firstRegimes target) :
    layerRegimeAssignmentSign (layerNextTargetListing cones firstFrees firstSelected) firstRegimes =
      layerRegimeAssignmentSign (layerNextTargetListing cones secondFrees secondSelected) secondRegimes :=
  weighted_product_relabel_integer _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks) _ _
    (fun target => congrArg layerIncomingRegimeSign (regimes target).symm)

end ReducibleFlow.Formal


