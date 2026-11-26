module
public import LayerRefinedProductionCohortTargets
public import DependentPiLabelTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {C : Type u} {F : Type z}

open Classical

def layerRefinedProductionOutgoingTargetsLabels (labels : LabelIso V W)
    (firstReturn secondReturn : Bool) (sameReturn : firstReturn = secondReturn) :
    LabelIso (LayerOutgoingRow V firstReturn) (LayerOutgoingRow W secondReturn) where
  forward := fun row => ⟨(fun target => row.val.fst (labels.backward target), row.val.snd),
    fun hit => sameReturn.symm.trans (row.property hit)⟩
  backward := fun row => ⟨(fun target => row.val.fst (labels.forward target), row.val.snd),
    fun hit => sameReturn.trans (row.property hit)⟩
  left_inverse := by
    intro row
    apply Subtype.ext
    apply Prod.ext
    · funext target
      change row.val.fst (labels.backward (labels.forward target)) = row.val.fst target
      rw [labels.left_inverse]
    · rfl
  right_inverse := by
    intro row
    apply Subtype.ext
    apply Prod.ext
    · funext target
      change row.val.fst (labels.forward (labels.backward target)) = row.val.fst target
      rw [labels.right_inverse]
    · rfl

theorem layer_refined_production_outgoing_targets_shot (labels : LabelIso V W)
    (firstReturn secondReturn : Bool) (sameReturn : firstReturn = secondReturn)
    (row : LayerOutgoingRow V firstReturn) :
    ((layerRefinedProductionOutgoingTargetsLabels labels firstReturn secondReturn sameReturn).forward row).val.snd =
      row.val.snd := rfl

theorem layer_refined_production_outgoing_targets_degree (first : FiniteListing V)
    (second : FiniteListing W) (labels : LabelIso V W)
    (firstReturn secondReturn : Bool) (sameReturn : firstReturn = secondReturn)
    (row : LayerOutgoingRow V firstReturn) :
    selectionSize first.elements row.val.fst =
      selectionSize second.elements
        ((layerRefinedProductionOutgoingTargetsLabels labels firstReturn secondReturn sameReturn).forward row).val.fst := by
  exact selection_size_marked_relabel first second labels _ _ (fun target => by
    change row.val.fst (labels.backward (labels.forward target)) ↔ row.val.fst target
    rw [labels.left_inverse])

noncomputable def layerRefinedProductionActualCohortRowLabels (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source})
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value) :
    LabelIso (LayerCurrentSourceTargets plan selected.val regimes source.val → Prop)
      (LayerOutgoingRow (LayerRefinedProductionCohortTarget plan selected.val regimes cohort)
        (layerRefinedProductionReturnEligible (layerRefinedProductionTrackedSourceTag value source.val).snd
          (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort))) :=
  (layerCurrentSourceRowLabels plan selected.val regimes source.val).trans
    (layerRefinedProductionOutgoingTargetsLabels
      (layerRefinedProductionCohortTargetLabels plan selected.val regimes cohort active source) _ _
      (layer_refined_production_cohort_old_shot_eligible plan selected regimes cohort active source value returns))

abbrev LayerRefinedProductionActualCohortRows (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) :=
  ∀ source : {source // LayerRefinedProductionCohortSource plan cohort source},
    LayerCurrentSourceTargets plan selected regimes source.val → Prop

noncomputable def layerRefinedProductionActualCohortRowsListing (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (cohort : LayerPlacementCohort) :
    FiniteListing (LayerRefinedProductionActualCohortRows plan selected regimes cohort) :=
  generalPiListing (layerRefinedProductionCohortSourceListing frees plan cohort) (fun source =>
    predicateListing (layerCurrentSourceTargetListing cones frees plan selected regimes source.val).elements
      (layerCurrentSourceTargetListing cones frees plan selected regimes source.val).complete)

noncomputable def layerRefinedProductionActualCohortRowsLabels (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value) :
    LabelIso (LayerRefinedProductionActualCohortRows plan selected.val regimes cohort)
      (LayerRefinedProductionSourceRows (LayerRefinedProductionCohortTarget plan selected.val regimes cohort)
        (fun source : {source // LayerRefinedProductionCohortSource plan cohort source} =>
          layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)) :=
  dependentPiFiberwiseLabels _ _
    (fun source => layerRefinedProductionActualCohortRowLabels plan selected regimes cohort active source value returns)

/-- Literal eligible-edge rows, rather than a guessed cohort row
domain, feed every arbitrary joint continuation on the compiler rows. -/
theorem layer_refined_production_actual_cohort_rows_weighted_sum (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (observe : LayerRefinedProductionSourceRows (LayerRefinedProductionCohortTarget plan selected.val regimes cohort)
      (fun source : {source // LayerRefinedProductionCohortSource plan cohort source} =>
        layerRefinedProductionTrackedSourceTag value source.val)
      (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort) → Int) :
    ((layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes cohort).elements.map
      (fun rows => observe ((layerRefinedProductionActualCohortRowsLabels
        plan selected regimes cohort active value returns).forward rows))).sum =
    ((layerRefinedProductionSourceRowsListing (layerRefinedProductionCohortSourceListing frees plan cohort)
      (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
      (fun source => layerRefinedProductionTrackedSourceTag value source.val)
      (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)).elements.map observe).sum :=
  weighted_sum_relabel_integer _ _
    (layerRefinedProductionActualCohortRowsLabels plan selected regimes cohort active value returns) _ _ (fun _ => rfl)

end ReducibleFlow.Formal


