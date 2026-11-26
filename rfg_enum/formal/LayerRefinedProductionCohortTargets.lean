module
public import LayerRefinedProductionPrefixSourceRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def LayerRefinedProductionCohortOpen : LayerPlacementCohort → LayerIncomingRegime → Prop
  | .unplaced, _ => False
  | .previous, regime => layerRegimePreviousOpen regime
  | .older, regime => layerRegimeOlderOpen regime

abbrev LayerRefinedProductionCohortTarget (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (cohort : LayerPlacementCohort) :=
  {target : {v : Sum C F // selected v} //
    LevelPhysicalNode plan.ret target.val ∧ LayerRefinedProductionCohortOpen cohort (regimes target)}

noncomputable def layerRefinedProductionCohortTargetListing (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (cohort : LayerPlacementCohort) :
    FiniteListing (LayerRefinedProductionCohortTarget plan selected regimes cohort) :=
  subtypeListing (layerNextTargetListing cones frees selected) _

noncomputable def layerRefinedProductionCohortReturnEligible (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) : Bool :=
  decide (∃ ret, plan.ret = some ret ∧ ∃ chosen : selected (.inr ret),
    LayerRefinedProductionCohortOpen cohort (regimes ⟨.inr ret, chosen⟩))

theorem layer_refined_production_older_position (plan : LayerPrefixPlan C F) (source : F)
    (older : layerPlacementCohort plan (.inr source) = .older) :
    0 < plan.position (.inr source) ∧ plan.position (.inr source) < plan.depth := by
  have nonempty : layerPlacementCohort plan (.inr source) ≠ .unplaced := by rw [older]; decide
  have active := (layer_placement_cohort_active plan (.inr source)).mp nonempty
  have notPrevious : layerPlacementCohort plan (.inr source) ≠ .previous := by rw [older]; decide
  have different : plan.position (.inr source) ≠ plan.depth :=
    fun same => notPrevious ((layer_placement_cohort_previous plan (.inr source)).mpr ⟨active, same⟩)
  have bound := plan.bounded (.inr source)
  exact ⟨active, by omega⟩

theorem layer_refined_production_cohort_source_allowed (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source})
    (target : {v : Sum C F // selected v}) :
    LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes source.val target ↔
      LayerRefinedProductionCohortOpen cohort (regimes target) := by
  cases cohort with
  | unplaced => exact False.elim (active rfl)
  | previous =>
    have previous := (layer_placement_cohort_previous plan (.inr source.val)).mp source.property.2
    exact layer_next_previous_source_allowed plan selected regimes source.val previous.1 previous.2 source.property.1 target
  | older =>
    have older := layer_refined_production_older_position plan source.val source.property.2
    exact layer_next_older_source_allowed plan selected regimes source.val older.1 older.2 source.property.1 target

def layerRefinedProductionCohortTargetLabels (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source}) :
    LabelIso
      {target : LayerCurrentSourceTargets plan selected regimes source.val //
        LayerCurrentSourcePhysical plan selected regimes source.val target}
      (LayerRefinedProductionCohortTarget plan selected regimes cohort) where
  forward := fun target => ⟨target.val.val, target.property,
    (layer_refined_production_cohort_source_allowed plan selected regimes cohort active source target.val.val).mp
      target.val.property⟩
  backward := fun target => ⟨⟨target.val,
    (layer_refined_production_cohort_source_allowed plan selected regimes cohort active source target.val).mpr
      target.property.2⟩, target.property.1⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_refined_production_cohort_target_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source}) :
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes source.val)
      (LayerCurrentSourcePhysical plan selected regimes source.val)).elements.length =
    (layerRefinedProductionCohortTargetListing cones frees plan selected regimes cohort).elements.length :=
  bijection_listing_length _ _
    (layerRefinedProductionCohortTargetLabels plan selected regimes cohort active source).forward
    (layerRefinedProductionCohortTargetLabels plan selected regimes cohort active source).backward
    (layerRefinedProductionCohortTargetLabels plan selected regimes cohort active source).left_inverse
    (layerRefinedProductionCohortTargetLabels plan selected regimes cohort active source).right_inverse

theorem layer_refined_production_cohort_return_eligible (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source}) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes source.val) =
      layerRefinedProductionCohortReturnEligible plan selected regimes cohort := by
  apply Bool.eq_iff_iff.mpr
  rw [layer_current_source_return_eligible, layerRefinedProductionCohortReturnEligible, decide_eq_true_eq]
  constructor
  · rintro ⟨ret, named, chosen, allowed⟩
    exact ⟨ret, named, chosen,
      (layer_refined_production_cohort_source_allowed plan selected regimes cohort active source ⟨.inr ret, chosen⟩).mp allowed⟩
  · rintro ⟨ret, named, chosen, openTarget⟩
    exact ⟨ret, named, chosen,
      (layer_refined_production_cohort_source_allowed plan selected regimes cohort active source ⟨.inr ret, chosen⟩).mpr openTarget⟩

/-- Suppressing a second return shot loses no actual source row. The
existing one-shot invariant forces the already marked return to have
been placed, and a legal next selection cannot select it again. -/
theorem layer_refined_production_cohort_old_shot_eligible (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source})
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected.val regimes source.val) =
      layerRefinedProductionReturnEligible (layerRefinedProductionTrackedSourceTag value source.val).snd
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort) := by
  have same := layer_refined_production_cohort_return_eligible plan selected.val regimes cohort active source
  cases shot : (layerRefinedProductionTrackedSourceTag value source.val).snd with
  | false => simp [layerRefinedProductionReturnEligible, same]
  | true =>
    have nonzero : value.returnShots source.val ≠ 0 := of_decide_eq_true shot
    have no := layer_refined_production_old_shot_return_guard plan selected regimes value returns
      source.val source.val nonzero
    have cohortNo : layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort = false :=
      same.symm.trans no
    simp [layerRefinedProductionReturnEligible, no, cohortNo]

end ReducibleFlow.Formal

