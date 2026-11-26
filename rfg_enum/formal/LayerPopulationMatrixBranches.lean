module
public import LayerRegimeBranchMatrices

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Descent of the complete Boolean matrix branch to fresh regime populations.
The value on an unrepresented population vector is zero. -/
noncomputable def layerFreshPlainPopulationMatrixBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (counts : ColorPopulationVector (layerRegimeFreshListing frees plan selected) (Bool × Bool)) : Int :=
  fiberConstantIntegerValue (colorPopulationVector (layerRegimeFreshListing frees plan selected))
    (fun codes => layerPlainRegimeMatrixBranch cones frees layers plan selected
      (layerFreshRegimes plan selected base codes) old key) counts

noncomputable def layerFreshRefinedPopulationMatrixBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (counts : ColorPopulationVector (layerRegimeFreshListing frees plan selected) (Bool × Bool)) : Int :=
  fiberConstantIntegerValue (colorPopulationVector (layerRegimeFreshListing frees plan selected))
    (fun codes => layerRefinedRegimeMatrixBranch cones frees layers plan selected
      (layerFreshRegimes plan selected base codes) old key histogram) counts

/-- Equality holds at every bounded count vector, not just vectors with
nonzero multinomial weight. No cancellation of different regimes is used. -/
theorem layer_fresh_plain_population_matrix_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (old : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (counts : ColorPopulationVector (layerRegimeFreshListing frees plan selected) (Bool × Bool)) :
    layerFreshPlainPopulationBranch cones frees layers plan selected base old key counts =
      layerFreshPlainPopulationMatrixBranch cones frees layers plan selected base old key counts := by
  unfold layerFreshPlainPopulationBranch layerFreshPlainPopulationMatrixBranch
  apply congrArg (fun weight => fiberConstantIntegerValue
    (colorPopulationVector (layerRegimeFreshListing frees plan selected)) weight counts)
  funext codes
  exact layer_plain_regime_branch_matrix cones frees layers plan selected
    (layerFreshRegimes plan selected base codes)
    (layer_fresh_regimes_enabled plan selected base enabled later codes) old key

theorem layer_fresh_refined_population_matrix_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (old : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat)
    (counts : ColorPopulationVector (layerRegimeFreshListing frees plan selected) (Bool × Bool)) :
    layerFreshRefinedPopulationBranch cones frees layers plan selected base old key histogram counts =
      layerFreshRefinedPopulationMatrixBranch cones frees layers plan selected base old key histogram counts := by
  unfold layerFreshRefinedPopulationBranch layerFreshRefinedPopulationMatrixBranch
  apply congrArg (fun weight => fiberConstantIntegerValue
    (colorPopulationVector (layerRegimeFreshListing frees plan selected)) weight counts)
  funext codes
  exact layer_refined_regime_branch_matrix cones frees layers plan selected
    (layerFreshRegimes plan selected base codes)
    (layer_fresh_regimes_enabled plan selected base enabled later codes) old key histogram

theorem layer_fresh_plain_population_matrix_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    layerFreshPlainPopulationMatrixBranch cones frees layers plan selected base old key
      (colorPopulationVector (layerRegimeFreshListing frees plan selected) codes) =
      layerPlainRegimeMatrixBranch cones frees layers plan selected
        (layerFreshRegimes plan selected base codes) old key := by
  rw [← layer_fresh_plain_population_matrix_exact cones frees layers plan selected base enabled later]
  exact (layer_fresh_plain_population_branch_realization cones frees layers plan selected base old idle key codes).trans
    (layer_plain_regime_branch_matrix cones frees layers plan selected (layerFreshRegimes plan selected base codes)
      (layer_fresh_regimes_enabled plan selected base enabled later codes) old key)

theorem layer_fresh_refined_population_matrix_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) base)
    (later : plan.depth ≠ 0) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    layerFreshRefinedPopulationMatrixBranch cones frees layers plan selected base old key histogram
      (colorPopulationVector (layerRegimeFreshListing frees plan selected) codes) =
      layerRefinedRegimeMatrixBranch cones frees layers plan selected
        (layerFreshRegimes plan selected base codes) old key histogram := by
  rw [← layer_fresh_refined_population_matrix_exact cones frees layers plan selected base enabled later]
  exact (layer_fresh_refined_population_branch_realization cones frees layers plan selected base old idle key histogram codes).trans
    (layer_refined_regime_branch_matrix cones frees layers plan selected (layerFreshRegimes plan selected base codes)
      (layer_fresh_regimes_enabled plan selected base enabled later codes) old key histogram)

end ReducibleFlow.Formal

