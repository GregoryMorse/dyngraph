module
public import LayerFreshRegimeLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Keep every cone and virtual-return regime fixed, while assigning
the four U0/U1/P0/P1 codes to selected ordinary fresh targets. -/
noncomputable def layerFreshRegimes (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    {node : Sum C F // selected.val node} → LayerIncomingRegime
  | ⟨.inl c, chosen⟩ => base ⟨.inl c, chosen⟩
  | ⟨.inr f, chosen⟩ =>
    if ordinary : plan.ret ≠ some f then layerFreeRegime (codes ⟨f, chosen, ordinary⟩)
    else base ⟨.inr f, chosen⟩

theorem layer_fresh_regimes_fresh (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (f : LayerRegimeFreshVertex plan selected) :
    layerFreshRegimes plan selected base codes ⟨.inr f.val, f.property.1⟩ = layerFreeRegime (codes f) := by
  simp only [layerFreshRegimes, dif_pos f.property.2]

/-- The literal four-code replacement is an enabled assignment at every
noninitial layer. The first-layer rule is deliberately separate. -/
theorem layer_fresh_regimes_enabled (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) (layerFreshRegimes plan selected base codes) := by
  rintro ⟨node, chosen⟩
  cases node with
  | inl c => exact enabled ⟨.inl c, chosen⟩
  | inr f =>
    by_cases ordinary : plan.ret ≠ some f
    · rw [layerFreshRegimes, dif_pos ordinary]
      apply layer_free_regime_enabled
      · change decide (plan.depth = 0) = false
        exact decide_eq_false later
      · intro c hit
        exact hit
    · simpa only [layerFreshRegimes, dif_neg ordinary] using enabled ⟨.inr f, chosen⟩

theorem layer_fresh_regimes_transport (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second)
    (target : {node : Sum C F // selected.val node}) :
    layerFreshRegimes plan selected base second
      ((layerSelectedFreeLabels (layerFreshRegimeLabels frees plan selected first second same)
        selected.val selected.val (layer_fresh_regime_labels_mark frees plan selected first second same)).forward target) =
      layerFreshRegimes plan selected base first target := by
  rcases target with ⟨node, chosen⟩
  cases node with
  | inl c => rfl
  | inr f =>
    by_cases ordinary : plan.ret ≠ some f
    · have carried := layer_fresh_regime_labels_inside frees plan selected first second same f ⟨chosen, ordinary⟩
      change (if h : plan.ret ≠ some ((layerFreshRegimeLabels frees plan selected first second same).forward f)
        then layerFreeRegime (second ⟨_, carried.1, h⟩) else base _) =
        if h : plan.ret ≠ some f then layerFreeRegime (first ⟨f, chosen, h⟩) else base _
      rw [dif_pos carried.2, dif_pos ordinary]
      exact congrArg layerFreeRegime
        (layer_fresh_regime_labels_code frees plan selected first second same ⟨f, chosen, ordinary⟩)
    · have fixed := layer_fresh_regime_labels_outside frees plan selected first second same f
        (fun inside => ordinary inside.2)
      change layerFreshRegimes plan selected base second
        ⟨.inr ((layerFreshRegimeLabels frees plan selected first second same).forward f), _⟩ = _
      simp only [layerFreshRegimes, fixed, dif_neg ordinary]

/-- A fixed four-class histogram preserves the entire signed plain
continuation, not merely the one-step edge count. -/
theorem layer_fresh_plain_regime_branch_constant (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerPlainRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base first) old key =
      layerPlainRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base second) old key :=
  layer_plain_regime_branch_transport cones frees frees
    (layerFreshRegimeLabels frees plan selected first second same) layers plan plan
    (layer_fresh_regime_labels_state frees plan selected first second same) selected selected
    (layer_fresh_regime_labels_mark frees plan selected first second same)
    (layerFreshRegimes plan selected base first) (layerFreshRegimes plan selected base second)
    (layer_fresh_regimes_transport frees plan selected base first second same) old old
    (layer_fresh_regime_labels_values frees plan selected first second same old idle) key

theorem layer_fresh_refined_regime_branch_constant (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (first second : LayerRegimeFreshVertex plan selected → Bool × Bool)
    (same : colorPopulationVector (layerRegimeFreshListing frees plan selected) first =
      colorPopulationVector (layerRegimeFreshListing frees plan selected) second)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base first) old key histogram =
      layerRefinedRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base second) old key histogram :=
  layer_refined_regime_branch_transport cones frees frees
    (layerFreshRegimeLabels frees plan selected first second same) layers plan plan
    (layer_fresh_regime_labels_state frees plan selected first second same) selected selected
    (layer_fresh_regime_labels_mark frees plan selected first second same)
    (layerFreshRegimes plan selected base first) (layerFreshRegimes plan selected base second)
    (layer_fresh_regimes_transport frees plan selected base first second same) old old
    (layer_fresh_regime_labels_values frees plan selected first second same old idle) key histogram

end ReducibleFlow.Formal

