module
public import LayerConePickerGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerPlainPhysicalPickers (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {node : Sum C F // selected node} → LayerIncomingRegime)
    (openRegime : LayerIncomingRegime → Prop) : Nat :=
  selectionSize (layerNextTargetListing cones frees selected).elements
    (fun target => LevelPhysicalNode plan.ret target.val ∧ openRegime (regimes target))

noncomputable def layerPlainReturnPicker (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {node : Sum C F // selected node} → LayerIncomingRegime)
    (openRegime : LayerIncomingRegime → Prop) : Bool :=
  decide (∃ r, plan.ret = some r ∧ ∃ chosen : selected (.inr r), openRegime (regimes ⟨.inr r, chosen⟩))

structure LayerPlainRegimeSummary where
  previousTargets : Nat
  olderTargets : Nat
  previousReturn : Bool
  olderReturn : Bool
  direct : Nat
  returnDirect : Nat
  deriving DecidableEq

noncomputable def layerPlainRegimeSummary (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime) : LayerPlainRegimeSummary where
  previousTargets := layerPlainPhysicalPickers cones frees plan selected.val regimes layerRegimePreviousOpen
  olderTargets := layerPlainPhysicalPickers cones frees plan selected.val regimes layerRegimeOlderOpen
  previousReturn := layerPlainReturnPicker plan selected.val regimes layerRegimePreviousOpen
  olderReturn := layerPlainReturnPicker plan selected.val regimes layerRegimeOlderOpen
  direct := selectionSize (layerNextTargetListing cones frees selected.val).elements
    (fun target => layerRegimeDirectBit (regimes target) = true)
  returnDirect := layerNextReturnRowCount cones frees plan selected
    (fun target => layerRegimeDirectBit (regimes target) = true)

theorem layer_plain_previous_return_picker (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {node : Sum C F // selected node} → LayerIncomingRegime) (f : F)
    (active : 0 < plan.position (.inr f)) (previous : plan.position (.inr f) = plan.depth)
    (ordinary : plan.ret ≠ some f) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) =
      layerPlainReturnPicker plan selected regimes layerRegimePreviousOpen := by
  apply Bool.eq_iff_iff.mpr
  change singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) = true ↔
    layerPlainReturnPicker plan selected regimes layerRegimePreviousOpen = true
  rw [layer_current_source_return_eligible]
  simp only [layerPlainReturnPicker, decide_eq_true_eq]
  constructor
  · rintro ⟨r, named, chosen, allowed⟩
    exact ⟨r, named, chosen,
      (layer_next_previous_source_allowed plan selected regimes f active previous ordinary _).mp allowed⟩
  · rintro ⟨r, named, chosen, allowed⟩
    exact ⟨r, named, chosen,
      (layer_next_previous_source_allowed plan selected regimes f active previous ordinary _).mpr allowed⟩

theorem layer_plain_older_return_picker (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {node : Sum C F // selected node} → LayerIncomingRegime) (f : F)
    (active : 0 < plan.position (.inr f)) (older : plan.position (.inr f) < plan.depth)
    (ordinary : plan.ret ≠ some f) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) =
      layerPlainReturnPicker plan selected regimes layerRegimeOlderOpen := by
  apply Bool.eq_iff_iff.mpr
  change singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) = true ↔
    layerPlainReturnPicker plan selected regimes layerRegimeOlderOpen = true
  rw [layer_current_source_return_eligible]
  simp only [layerPlainReturnPicker, decide_eq_true_eq]
  constructor
  · rintro ⟨r, named, chosen, allowed⟩
    exact ⟨r, named, chosen,
      (layer_next_older_source_allowed plan selected regimes f active older ordinary _).mp allowed⟩
  · rintro ⟨r, named, chosen, allowed⟩
    exact ⟨r, named, chosen,
      (layer_next_older_source_allowed plan selected regimes f active older ordinary _).mpr allowed⟩

theorem layer_plain_absent_source_data (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {node : Sum C F // selected node} → LayerIncomingRegime) (f : F)
    (absent : ∀ target, ¬ LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target) :
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements.length = 0 ∧
      singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) = false := by
  have empty : (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements = [] := by
    cases shape : (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements with
    | nil => rfl
    | cons target rest => exact False.elim (absent target.val.val target.val.property)
  refine ⟨by rw [empty]; rfl, ?_⟩
  apply decide_eq_false
  rintro ⟨target, _⟩
  exact absent target.val target.property

noncomputable def layerPlainSummarySourceData (plan : LayerPrefixPlan C F)
    (summary : LayerPlainRegimeSummary) (f : F) : Nat × Bool :=
  if 0 < plan.position (.inr f) ∧ plan.ret ≠ some f then
    if plan.position (.inr f) = plan.depth then (summary.previousTargets, summary.previousReturn)
    else (summary.olderTargets, summary.olderReturn)
  else (0, false)

/-- All eligible source alphabets are determined by six global statistics.
This includes idle and virtual-return sources, whose alphabets are empty. -/
theorem layer_plain_summary_source_data (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime) (f : F) :
    ((subtypeListing (layerCurrentSourceTargetListing cones frees plan selected.val regimes f)
      (LayerCurrentSourcePhysical plan selected.val regimes f)).elements.length,
      singleReturnEligible (LayerCurrentSourcePhysical plan selected.val regimes f)) =
      layerPlainSummarySourceData plan (layerPlainRegimeSummary cones frees plan selected regimes) f := by
  unfold layerPlainSummarySourceData
  by_cases source : 0 < plan.position (.inr f) ∧ plan.ret ≠ some f
  · rw [if_pos source]
    by_cases previous : plan.position (.inr f) = plan.depth
    · rw [if_pos previous]
      apply Prod.ext
      · exact layer_current_previous_source_normal_count cones frees plan selected.val regimes f
          source.1 previous source.2
      · exact layer_plain_previous_return_picker plan selected.val regimes f source.1 previous source.2
    · rw [if_neg previous]
      have older : plan.position (.inr f) < plan.depth := by
        have bounded := plan.bounded (.inr f)
        omega
      apply Prod.ext
      · exact layer_current_older_source_normal_count cones frees plan selected.val regimes f
          source.1 older source.2
      · exact layer_plain_older_return_picker plan selected.val regimes f source.1 older source.2
  · rw [if_neg source]
    have absent : ∀ target, ¬ LayerRegimeFreeAllowed (LayerNextProfiles plan selected.val) regimes f target :=
      fun target allowed => source ⟨allowed.1.1, allowed.1.2⟩
    obtain ⟨zero, noReturn⟩ := layer_plain_absent_source_data cones frees plan selected.val regimes f absent
    exact Prod.ext zero noReturn

def layerNumericPlainCellCoefficient (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) : Nat :=
  if cell.snd = true → eligible = true then
    (if oldClass then (if cell.fst then 2 ^ targets else 0)
      else (if cell.fst then 2 ^ targets - 1 else 1))
  else 0

theorem layer_plain_summary_coefficient_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (f : F) (cell : Bool × Bool) :
    layerCurrentPlainCellCoefficient cones frees plan selected.val regimes old f cell =
      layerNumericPlainCellCoefficient
        (layerPlainSummarySourceData plan (layerPlainRegimeSummary cones frees plan selected regimes) f).fst
        (layerDegreePositiveBit (old.degree f))
        (layerPlainSummarySourceData plan (layerPlainRegimeSummary cones frees plan selected regimes) f).snd cell := by
  have data := layer_plain_summary_source_data cones frees plan selected regimes f
  have count := congrArg Prod.fst data
  have eligible := congrArg Prod.snd data
  dsimp only at count eligible
  unfold layerCurrentPlainCellCoefficient layerOutgoingCellCoefficient
  rw [count, eligible]
  rfl

def layerPlainSummaryValues (summary : LayerPlainRegimeSummary) (old : LayerTrackedValues F)
    (cells : F → Bool × Bool) : LayerTrackedValues F where
  direct := old.direct + summary.direct
  returnDirect := old.returnDirect + summary.returnDirect
  degree f := bitValue (cells f).fst
  returnShots f := old.returnShots f + bitValue (cells f).snd

theorem layer_plain_summary_values_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (cells : F → Bool × Bool) :
    layerCurrentPlainValues cones frees plan selected regimes old cells =
      layerPlainSummaryValues (layerPlainRegimeSummary cones frees plan selected regimes) old cells := rfl

noncomputable def layerPlainSummaryCellFutureSum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (summary : LayerPlainRegimeSummary) (old : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
    (frees.elements.map (fun f =>
      (layerNumericPlainCellCoefficient (layerPlainSummarySourceData plan summary f).fst
        (layerDegreePositiveBit (old.degree f)) (layerPlainSummarySourceData plan summary f).snd
        (cells f) : Int))).prod *
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerPlainSummaryValues summary old cells) key)).sum

/-- No feasible-regime or future-invariance premise is hidden in this
scalar-statistic descent: coefficients and tracked successors are literal. -/
theorem layer_plain_cells_summary_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
      (frees.elements.map (fun f =>
        (layerCurrentPlainCellCoefficient cones frees plan selected.val regimes old f (cells f) : Int))).prod *
        layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerCurrentPlainValues cones frees plan selected regimes old cells) key)).sum =
      layerPlainSummaryCellFutureSum cones frees layers plan selected
        (layerPlainRegimeSummary cones frees plan selected regimes) old key := by
  unfold layerPlainSummaryCellFutureSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  rw [layer_plain_summary_values_exact]
  apply congrArg (fun coefficient => coefficient *
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerPlainSummaryValues (layerPlainRegimeSummary cones frees plan selected regimes) old cells) key)
  apply congrArg List.prod
  apply List.map_congr_left
  intro f _
  exact congrArg (fun n : Nat => (n : Int))
    (layer_plain_summary_coefficient_exact cones frees plan selected regimes old f (cells f))

theorem layer_plain_regime_branch_summary (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerPlainRegimeBranch cones frees layers plan selected regimes old key =
      layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
        layerPlainSummaryCellFutureSum cones frees layers plan selected
          (layerPlainRegimeSummary cones frees plan selected regimes) old key := by
  unfold layerPlainRegimeBranch
  apply congrArg (fun value => layerRegimeAssignmentSign
    (layerNextTargetListing cones frees selected.val) regimes * value)
  exact (layer_regime_branch_raw_rows cones frees plan selected regimes enabled old
    (fun next => layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected) next key)).trans
      ((layer_current_rows_plain_cells_future_sum cones frees layers plan selected regimes enabled old key).trans
        (layer_plain_cells_summary_sum cones frees layers plan selected regimes old key))


theorem layer_plain_enabled_configuration_summary (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun config =>
        layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerRawTrackedNext cones frees plan selected config.val old) key)).sum =
      layerPlainSummaryCellFutureSum cones frees layers plan selected
        (layerPlainRegimeSummary cones frees plan selected regimes) old key :=
  (layer_regime_branch_raw_rows cones frees plan selected regimes enabled old
    (fun next => layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected) next key)).trans
      ((layer_current_rows_plain_cells_future_sum cones frees layers plan selected regimes enabled old key).trans
        (layer_plain_cells_summary_sum cones frees layers plan selected regimes old key))

/-- Equal global summaries preserve all actual continuation weights
for one selected layer, even when the cone assignments differ. -/
theorem layer_plain_equal_summary_configuration_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (first second : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (firstEnabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) first)
    (secondEnabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) second)
    (same : layerPlainRegimeSummary cones frees plan selected first =
      layerPlainRegimeSummary cones frees plan selected second)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val) first).elements.map (fun config =>
        layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerRawTrackedNext cones frees plan selected config.val old) key)).sum =
    ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val) second).elements.map (fun config =>
        layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerRawTrackedNext cones frees plan selected config.val old) key)).sum := by
  rw [layer_plain_enabled_configuration_summary cones frees layers plan selected first firstEnabled old key,
    layer_plain_enabled_configuration_summary cones frees layers plan selected second secondEnabled old key, same]

end ReducibleFlow.Formal

