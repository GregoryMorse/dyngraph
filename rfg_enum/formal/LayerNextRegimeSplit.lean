module
public import LayerNonFreshRegimes
public import AnchorMassVectorAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerNextRegimeAssemble (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (later : plan.depth ≠ 0)
    (pair : LayerNonFreshEnabledAssignment plan selected × (LayerRegimeFreshVertex plan selected → Bool × Bool)) :
    {regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime //
      LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes} :=
  ⟨layerFreshRegimes plan selected (layerNonFreshBase plan selected pair.fst) pair.snd,
    layer_fresh_regimes_enabled plan selected _ (layer_non_fresh_base_enabled plan selected pair.fst later) later pair.snd⟩

def layerNextRegimeDecode (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime //
      LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes}) :
    LayerNonFreshEnabledAssignment plan selected × (LayerRegimeFreshVertex plan selected → Bool × Bool) :=
  (layerRestrictNonFreshAssignment plan selected regimes,
    fun f => layerFreeRegimeCode (regimes.val ⟨.inr f.val, f.property.1⟩))

theorem layer_next_regime_decode_assemble (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (later : plan.depth ≠ 0)
    (pair : LayerNonFreshEnabledAssignment plan selected × (LayerRegimeFreshVertex plan selected → Bool × Bool)) :
    layerNextRegimeDecode plan selected (layerNextRegimeAssemble plan selected later pair) = pair := by
  apply Prod.ext
  · funext target
    apply Subtype.ext
    exact layer_non_fresh_regimes_at plan selected pair.fst pair.snd target
  · funext f
    change layerFreeRegimeCode
      (layerFreshRegimes plan selected (layerNonFreshBase plan selected pair.fst) pair.snd
        ⟨.inr f.val, f.property.1⟩) = pair.snd f
    rw [layer_fresh_regimes_fresh]
    exact layer_free_regime_code_inverse (pair.snd f)

theorem layer_next_regime_assemble_decode (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (later : plan.depth ≠ 0)
    (regimes : {regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime //
      LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes}) :
    layerNextRegimeAssemble plan selected later (layerNextRegimeDecode plan selected regimes) = regimes := by
  apply Subtype.ext
  funext target
  rcases target with ⟨node, chosen⟩
  cases node with
  | inl _ => rfl
  | inr f =>
    by_cases ordinary : plan.ret ≠ some f
    · change (if h : plan.ret ≠ some f then
        layerFreeRegime (layerFreeRegimeCode (regimes.val ⟨.inr f, chosen⟩)) else _) =
        regimes.val ⟨.inr f, chosen⟩
      rw [dif_pos ordinary]
      exact layer_next_free_regime_inverse plan selected later regimes ⟨f, chosen, ordinary⟩
    · have named : plan.ret = some f := Classical.byContradiction ordinary
      change layerFreshRegimes plan selected
        (layerNonFreshBase plan selected (layerRestrictNonFreshAssignment plan selected regimes)) _ ⟨.inr f, chosen⟩ = _
      simp only [layerFreshRegimes, dif_neg ordinary, layerNonFreshBase, dif_pos named, layerRestrictNonFreshAssignment]

/-- Literal inverse maps between every enabled regime assignment and
fixed cone/virtual-return cells times the four ordinary-fresh codes. -/
noncomputable def layerNextRegimeSplitLabels (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (later : plan.depth ≠ 0) :
    LabelIso
      (LayerNonFreshEnabledAssignment plan selected × (LayerRegimeFreshVertex plan selected → Bool × Bool))
      {regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime //
        LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes} where
  forward := layerNextRegimeAssemble plan selected later
  backward := layerNextRegimeDecode plan selected
  left_inverse := layer_next_regime_decode_assemble plan selected later
  right_inverse := layer_next_regime_assemble_decode plan selected later

/-- The full enabled enumeration, not a shortlist of boundary regimes,
is a product before the fresh populations are grouped. -/
theorem layer_next_enabled_regime_product_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (weight : ({node : Sum C F // selected.val node} → LayerIncomingRegime) → Int) :
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes => weight regimes.val)).sum =
      ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
        ((generalPiListing (layerRegimeFreshListing frees plan selected)
          (fun _ => productListing boolListing boolListing)).elements.map (fun codes =>
            weight (layerFreshRegimes plan selected (layerNonFreshBase plan selected fixed) codes))).sum)).sum := by
  have relabeled := weighted_sum_relabel_integer
    (productListing (layerNonFreshEnabledAssignmentListing cones frees plan selected)
      (generalPiListing (layerRegimeFreshListing frees plan selected) (fun _ => productListing boolListing boolListing)))
    (layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val))
    (layerNextRegimeSplitLabels plan selected later)
    (fun pair => weight (layerFreshRegimes plan selected (layerNonFreshBase plan selected pair.fst) pair.snd))
    (fun regimes => weight regimes.val) (fun _ => rfl)
  exact relabeled.symm.trans (weighted_product_sum_integer
    (layerNonFreshEnabledAssignmentListing cones frees plan selected)
    (generalPiListing (layerRegimeFreshListing frees plan selected) (fun _ => productListing boolListing boolListing)) _)

end ReducibleFlow.Formal


