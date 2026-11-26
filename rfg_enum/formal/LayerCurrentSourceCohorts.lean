module
public import LayerCurrentDegreeTagSum
public import FiberColorPopulationMatrices

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_source_cohort_active (plan : LayerPrefixPlan C F) (f g : F)
    (same : layerFreeCohortTag plan f = layerFreeCohortTag plan g) :
    (0 < plan.position (.inr f)) ↔ 0 < plan.position (.inr g) := by
  have cohorts := congrArg Prod.fst same
  change layerPlacementCohort plan (.inr f) = layerPlacementCohort plan (.inr g) at cohorts
  rw [← layer_placement_cohort_active plan (.inr f),
    ← layer_placement_cohort_active plan (.inr g), cohorts]

theorem layer_source_cohort_previous (plan : LayerPrefixPlan C F) (f g : F)
    (same : layerFreeCohortTag plan f = layerFreeCohortTag plan g) :
    (0 < plan.position (.inr f) ∧ plan.position (.inr f) = plan.depth) ↔
      (0 < plan.position (.inr g) ∧ plan.position (.inr g) = plan.depth) := by
  have cohorts := congrArg Prod.fst same
  change layerPlacementCohort plan (.inr f) = layerPlacementCohort plan (.inr g) at cohorts
  rw [← layer_placement_cohort_previous plan (.inr f),
    ← layer_placement_cohort_previous plan (.inr g), cohorts]

theorem layer_source_cohort_return (plan : LayerPrefixPlan C F) (f g : F)
    (same : layerFreeCohortTag plan f = layerFreeCohortTag plan g) :
    plan.ret = some f ↔ plan.ret = some g := by
  have returns := Bool.eq_iff_iff.mp (congrArg Prod.snd same)
  simpa only [layerFreeCohortTag, decide_eq_true_eq] using returns

/-- Cohort and return-marker equality determine the literal allowed
target set for every regime, including zero-emitting source classes. -/
theorem layer_current_source_allowed_cohort (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f g : F)
    (same : layerFreeCohortTag plan f = layerFreeCohortTag plan g)
    (target : {v : Sum C F // selected v}) :
    LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target ↔
      LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes g target := by
  have eligible : (LayerNextProfiles plan selected target).eligibleFrees f ↔
      (LayerNextProfiles plan selected target).eligibleFrees g :=
    and_congr (layer_source_cohort_active plan f g same)
      (not_congr (layer_source_cohort_return plan f g same))
  have previous : (LayerNextProfiles plan selected target).previousFrees f ↔
      (LayerNextProfiles plan selected target).previousFrees g :=
    layer_source_cohort_previous plan f g same
  unfold LayerRegimeFreeAllowed
  apply and_congr eligible
  cases regimes target with
  | first => exact Iff.rfl
  | unconstrained direct => exact Iff.rfl
  | pinned direct => exact not_congr previous
  | singleton => exact Iff.rfl

theorem layer_current_source_normal_cohort (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f g : F)
    (same : layerFreeCohortTag plan f = layerFreeCohortTag plan g) :
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements.length =
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes g)
      (LayerCurrentSourcePhysical plan selected regimes g)).elements.length := by
  rw [layer_current_source_normal_target_count, layer_current_source_normal_target_count]
  apply congrArg (selectionSize (layerNextTargetListing cones frees selected).elements)
  funext target
  apply propext
  exact and_congr Iff.rfl (layer_current_source_allowed_cohort plan selected regimes f g same target)

theorem layer_current_source_return_cohort (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f g : F)
    (same : layerFreeCohortTag plan f = layerFreeCohortTag plan g) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) =
      singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes g) := by
  apply Bool.eq_iff_iff.mpr
  rw [layer_current_source_return_eligible, layer_current_source_return_eligible]
  constructor
  · rintro ⟨r, named, chosen, allowed⟩
    exact ⟨r, named, chosen,
      (layer_current_source_allowed_cohort plan selected regimes f g same ⟨.inr r, chosen⟩).mp allowed⟩
  · rintro ⟨r, named, chosen, allowed⟩
    exact ⟨r, named, chosen,
      (layer_current_source_allowed_cohort plan selected regimes f g same ⟨.inr r, chosen⟩).mpr allowed⟩

noncomputable def layerCurrentCohortDegreeLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f g : F)
    (same : layerFreeCohortTag plan f = layerFreeCohortTag plan g) :
    LabelIso (LayerCurrentDegreeCell cones frees plan selected regimes f)
      (LayerCurrentDegreeCell cones frees plan selected regimes g) where
  forward cell := (Fin.cast (congrArg (fun n => n + 1)
    (layer_current_source_normal_cohort cones frees plan selected regimes f g same)) cell.fst, cell.snd)
  backward cell := (Fin.cast (congrArg (fun n => n + 1)
    (layer_current_source_normal_cohort cones frees plan selected regimes f g same).symm) cell.fst, cell.snd)
  left_inverse _ := Prod.ext (Fin.ext rfl) rfl
  right_inverse _ := Prod.ext (Fin.ext rfl) rfl

/-- A cohort-homogeneous cell alphabet preserves the actual binomial
coefficient and optional-return guard, not just its size. -/
theorem layer_current_degree_cell_cohort_coefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f g : F)
    (same : layerFreeCohortTag plan f = layerFreeCohortTag plan g)
    (cell : LayerCurrentDegreeCell cones frees plan selected regimes f) :
    layerCurrentDegreeCellCoefficient cones frees plan selected regimes g
      ((layerCurrentCohortDegreeLabels cones frees plan selected regimes f g same).forward cell) =
      layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell := by
  change (if cell.snd = true → singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes g) = true then
      Binomial (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes g)
        (LayerCurrentSourcePhysical plan selected regimes g)).elements.length cell.fst.val else 0) =
    (if cell.snd = true → singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) = true then
      Binomial (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
        (LayerCurrentSourcePhysical plan selected regimes f)).elements.length cell.fst.val else 0)
  have binomial := congrArg (fun n => Binomial n cell.fst.val)
    (layer_current_source_normal_cohort cones frees plan selected regimes f g same).symm
  rw [binomial, layer_current_source_return_cohort plan selected regimes f g same]

end ReducibleFlow.Formal

