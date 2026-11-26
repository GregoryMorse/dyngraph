module
public import LayerFreshRegimePopulation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Selected cones and the selected virtual return are exactly the
targets whose regimes are not absorbed by the ordinary-fresh histogram. -/
def LayerNonFreshTargetSpec (plan : LayerPrefixPlan C F) : Sum C F → Prop
  | .inl _ => True
  | .inr f => plan.ret = some f

abbrev LayerNonFreshTarget (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :=
  {target : {node : Sum C F // selected.val node} // LayerNonFreshTargetSpec plan target.val}

noncomputable def layerNonFreshTargetListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    FiniteListing (LayerNonFreshTarget plan selected) :=
  subtypeListing (layerNextTargetListing cones frees selected.val)
    (fun target => LayerNonFreshTargetSpec plan target.val)

abbrev LayerNonFreshEnabledAssignment (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :=
  ∀ target : LayerNonFreshTarget plan selected,
    {regime : LayerIncomingRegime // LayerIncomingRegimeEnabled
      (LayerNextProfiles plan selected.val target.val) regime}

noncomputable def layerNonFreshEnabledAssignmentListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    FiniteListing (LayerNonFreshEnabledAssignment plan selected) :=
  generalPiListing (layerNonFreshTargetListing cones frees plan selected) (fun target =>
    subtypeListing layerIncomingRegimeListing
      (LayerIncomingRegimeEnabled (LayerNextProfiles plan selected.val target.val)))

noncomputable def layerNonFreshBase (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (fixed : LayerNonFreshEnabledAssignment plan selected) :
    {node : Sum C F // selected.val node} → LayerIncomingRegime
  | ⟨.inl c, chosen⟩ => (fixed ⟨⟨.inl c, chosen⟩, True.intro⟩).val
  | ⟨.inr f, chosen⟩ =>
    if named : plan.ret = some f then (fixed ⟨⟨.inr f, chosen⟩, named⟩).val
    else .unconstrained false

theorem layer_non_fresh_base_at (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (fixed : LayerNonFreshEnabledAssignment plan selected) (target : LayerNonFreshTarget plan selected) :
    layerNonFreshBase plan selected fixed target.val = (fixed target).val := by
  rcases target with ⟨⟨node, chosen⟩, retained⟩
  cases node with
  | inl _ => rfl
  | inr f =>
    change plan.ret = some f at retained
    simp only [layerNonFreshBase, dif_pos retained]

theorem layer_non_fresh_base_enabled (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (fixed : LayerNonFreshEnabledAssignment plan selected) (later : plan.depth ≠ 0) :
    LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) (layerNonFreshBase plan selected fixed) := by
  rintro ⟨node, chosen⟩
  cases node with
  | inl c => exact (fixed ⟨⟨.inl c, chosen⟩, True.intro⟩).property
  | inr f =>
    by_cases named : plan.ret = some f
    · simpa only [layerNonFreshBase, dif_pos named] using (fixed ⟨⟨.inr f, chosen⟩, named⟩).property
    · change LayerIncomingRegimeEnabled (LayerNextProfiles plan selected.val ⟨.inr f, chosen⟩)
        (if named : plan.ret = some f then _ else .unconstrained false)
      rw [dif_neg named]
      change decide (plan.depth = 0) = false
      exact decide_eq_false later

theorem layer_non_fresh_regimes_at (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (fixed : LayerNonFreshEnabledAssignment plan selected)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) (target : LayerNonFreshTarget plan selected) :
    layerFreshRegimes plan selected (layerNonFreshBase plan selected fixed) codes target.val = (fixed target).val := by
  rcases target with ⟨⟨node, chosen⟩, retained⟩
  cases node with
  | inl _ => rfl
  | inr f =>
    change plan.ret = some f at retained
    have notOrdinary : ¬ plan.ret ≠ some f := fun ordinary => ordinary retained
    simp only [layerFreshRegimes, dif_neg notOrdinary, layerNonFreshBase, dif_pos retained]

def layerRestrictNonFreshAssignment (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime //
      LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes}) :
    LayerNonFreshEnabledAssignment plan selected :=
  fun target => ⟨regimes.val target.val, regimes.property target.val⟩

theorem layer_next_free_regime_inverse (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (later : plan.depth ≠ 0)
    (regimes : {regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime //
      LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes})
    (f : LayerRegimeFreshVertex plan selected) :
    layerFreeRegime (layerFreeRegimeCode (regimes.val ⟨.inr f.val, f.property.1⟩)) =
      regimes.val ⟨.inr f.val, f.property.1⟩ := by
  apply layer_free_regime_enabled_inverse (LayerNextProfiles plan selected.val ⟨.inr f.val, f.property.1⟩)
  · change decide (plan.depth = 0) = false
    exact decide_eq_false later
  · intro c hit
    exact hit
  · exact regimes.property ⟨.inr f.val, f.property.1⟩

end ReducibleFlow.Formal


