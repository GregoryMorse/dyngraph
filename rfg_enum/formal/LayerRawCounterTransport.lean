module
public import LayerRawRegimeTransport
public import LayerFutureSignedRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

theorem layer_raw_cohort_configuration_direct_bit (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected))
    (target : {node : Sum C F // firstSelected node}) :
    (((layerRawCohortConfigurationLabels labels first second same firstSelected secondSelected marks).forward config)
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target)).val.direct =
        (config target).val.direct := by
  rw [layer_raw_cohort_configuration_column]
  rfl

theorem layer_raw_cohort_configuration_free_edge (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected))
    (target : {node : Sum C F // firstSelected node}) (f : F) :
    (((layerRawCohortConfigurationLabels labels first second same firstSelected secondSelected marks).forward config)
      ((layerSelectedFreeLabels labels firstSelected secondSelected marks).forward target)).val.freeSources (labels.forward f) ↔
        (config target).val.freeSources f := by
  rw [layer_raw_cohort_configuration_column]
  change (config target).val.freeSources (labels.backward (labels.forward f)) ↔ _
  rw [labels.left_inverse]

theorem layer_raw_cohort_new_direct_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected)) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => (config target).val.direct = true) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => (((layerRawCohortConfigurationLabels labels first second same
        firstSelected secondSelected marks).forward config) target).val.direct = true) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  rw [layer_raw_cohort_configuration_direct_bit]

theorem layer_raw_cohort_new_nonreturn_degree (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected)) (f : F) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => LevelPhysicalNode first.ret target.val ∧ (config target).val.freeSources f) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => LevelPhysicalNode second.ret target.val ∧
        (((layerRawCohortConfigurationLabels labels first second same
          firstSelected secondSelected marks).forward config) target).val.freeSources (labels.forward f)) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  exact and_congr (layer_cohort_physical_target labels first second same target.val)
    (layer_raw_cohort_configuration_free_edge labels first second same firstSelected secondSelected marks config target f)

theorem layer_raw_cohort_new_return_shot_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected)) (f r : F) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => target.val = .inr r ∧ (config target).val.freeSources f) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => target.val = .inr (labels.forward r) ∧
        (((layerRawCohortConfigurationLabels labels first second same
          firstSelected secondSelected marks).forward config) target).val.freeSources (labels.forward f)) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  exact and_congr (layer_cohort_return_target labels target.val r)
    (layer_raw_cohort_configuration_free_edge labels first second same firstSelected secondSelected marks config target f)

theorem layer_raw_cohort_new_return_direct_count (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected)) (r : F) :
    selectionSize (layerNextTargetListing cones firstFrees firstSelected).elements
      (fun target => target.val = .inr r ∧ (config target).val.direct = true) =
    selectionSize (layerNextTargetListing cones secondFrees secondSelected).elements
      (fun target => target.val = .inr (labels.forward r) ∧
        (((layerRawCohortConfigurationLabels labels first second same
          firstSelected secondSelected marks).forward config) target).val.direct = true) := by
  apply selection_size_marked_relabel _ _ (layerSelectedFreeLabels labels firstSelected secondSelected marks)
  intro target
  apply and_congr (layer_cohort_return_target labels target.val r)
  rw [layer_raw_cohort_configuration_direct_bit]

/-- Raw signed branches transport all counters, not only the accepted
branches remaining after cancellation. -/
theorem layer_raw_tracked_next_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : LayerNextSelection first) (secondSelected : LayerNextSelection second)
    (marks : ∀ node, secondSelected.val ((layerFreeNodeLabels labels).forward node) ↔ firstSelected.val node)
    (config : LayerIncomingConfiguration (LayerNextProfiles first firstSelected.val))
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) :
    LayerTrackedValuesMatch labels
      (layerRawTrackedNext cones firstFrees first firstSelected config firstValue)
      (layerRawTrackedNext cones secondFrees second secondSelected
        ((layerRawCohortConfigurationLabels labels first second same firstSelected.val secondSelected.val marks).forward config)
        secondValue) where
  direct := by
    change secondValue.direct + _ = firstValue.direct + _
    rw [values.direct, layer_raw_cohort_new_direct_count cones firstFrees secondFrees labels first second same]
  returnDirect := by
    have retSame := layer_cohort_return_option labels first second same
    change secondValue.returnDirect + _ = firstValue.returnDirect + _
    rw [values.returnDirect]
    apply congrArg (fun count => firstValue.returnDirect + count)
    cases ret : first.ret with
    | none => simp only [ret, retSame, Option.map_none]
    | some r =>
      rw [ret] at retSame
      simp only [Option.map_some] at retSame
      rw [retSame]
      exact (layer_raw_cohort_new_return_direct_count cones firstFrees secondFrees labels first second same
        firstSelected.val secondSelected.val marks config r).symm
  degree := by
    intro f
    change secondValue.degree (labels.forward f) + _ = firstValue.degree f + _
    rw [values.degree]
    exact congrArg (fun degree => firstValue.degree f + degree)
      (layer_raw_cohort_new_nonreturn_degree cones firstFrees secondFrees labels first second same
        firstSelected.val secondSelected.val marks config f).symm
  returnShots := by
    intro f
    have retSame := layer_cohort_return_option labels first second same
    change secondValue.returnShots (labels.forward f) + _ = firstValue.returnShots f + _
    rw [values.returnShots]
    apply congrArg (fun count => firstValue.returnShots f + count)
    cases ret : first.ret with
    | none => simp only [ret, retSame, Option.map_none]
    | some r =>
      rw [ret] at retSame
      simp only [Option.map_some] at retSame
      rw [retSame]
      exact (layer_raw_cohort_new_return_shot_count cones firstFrees secondFrees labels first second same
        firstSelected.val secondSelected.val marks config f r).symm

theorem layer_tracked_match_implies_plain (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) :
    LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue where
  direct := values.direct
  returnDirect := congrArg layerDegreePositiveBit values.returnDirect
  returnIndegree := (layer_tracked_return_indegree_transport firstFrees secondFrees labels _ _ values).symm
  positive := fun f => congrArg layerDegreePositiveBit (values.degree f)

end ReducibleFlow.Formal

