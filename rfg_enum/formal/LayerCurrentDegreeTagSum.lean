module
public import LayerRawReturnInvariant
public import LayerCurrentReturnRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

abbrev LayerCurrentDegreeCell (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :=
  Fin ((subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (LayerCurrentSourcePhysical plan selected regimes f)).elements.length + 1) × Bool

noncomputable local instance (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    DecidableEq (LayerCurrentDegreeCell cones frees plan selected regimes f) := Classical.typeDecidableEq _

noncomputable def layerCurrentDegreeCellListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    FiniteListing (LayerCurrentDegreeCell cones frees plan selected regimes f) :=
  productListing (finListing ((subtypeListing
    (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (LayerCurrentSourcePhysical plan selected regimes f)).elements.length + 1)) boolListing

noncomputable def layerCurrentDegreeTag (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (row : LayerCurrentSourceTargets plan selected regimes f → Prop) :
    LayerCurrentDegreeCell cones frees plan selected regimes f :=
  singleReturnSourceDegreeTag (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (LayerCurrentSourcePhysical plan selected regimes f) row

noncomputable def layerCurrentDegreeCellCoefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected regimes f) : Nat :=
  layerOutgoingDegreeCoefficient (subtypeListing
    (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (LayerCurrentSourcePhysical plan selected regimes f))
    (singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f)) cell

theorem layer_current_degree_tag_multiplicity (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected regimes f) :
    ((predicateListing
      (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
      (layerCurrentSourceTargetListing cones frees plan selected regimes f).complete).elements.map
      (fun row => if layerCurrentDegreeTag cones frees plan selected regimes f row = cell
        then (1 : Int) else 0)).sum =
      (layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell : Int) := by
  rw [sum_map_indicator_filter_integer, Int.mul_one]
  change (selectionSize (predicateListing
      (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
      (layerCurrentSourceTargetListing cones frees plan selected regimes f).complete).elements
      (fun row => layerCurrentDegreeTag cones frees plan selected regimes f row = cell) : Int) = _
  rw [← selection_size_listing]
  have count := layer_current_source_degree_tag_count cones frees plan selected regimes f cell
  change finiteCardinality ⟨tagFiberListing (predicateListing
    (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
    (layerCurrentSourceTargetListing cones frees plan selected regimes f).complete)
    (layerCurrentDegreeTag cones frees plan selected regimes f) cell⟩ =
      layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell at count
  rw [cardinality_from_listing _ (tagFiberListing (predicateListing
    (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
    (layerCurrentSourceTargetListing cones frees plan selected regimes f).complete)
    (layerCurrentDegreeTag cones frees plan selected regimes f) cell)] at count
  exact congrArg (fun n : Nat => (n : Int)) count

/-- The literal heterogeneous source-row family is replaced by added
degree/return-bit assignments, with the product of exact binomial cells.
The value may inspect the entire simultaneous assignment. -/
theorem layer_current_rows_degree_tags_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (value : (∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f) → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected)
      (LayerNextProfiles plan selected) regimes).elements.map (fun rows =>
        value (fun f => layerCurrentDegreeTag cones frees plan selected regimes f (rows f)))).sum =
      ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected regimes)).elements.map
        (fun cells => (frees.elements.map (fun f =>
          (layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (cells f) : Int))).prod *
            value cells)).sum := by
  have grouped := weighted_pi_tag_grouping_integer frees
    (fun f => predicateListing
      (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
      (layerCurrentSourceTargetListing cones frees plan selected regimes f).complete)
    (layerCurrentDegreeCellListing cones frees plan selected regimes)
    (layerCurrentDegreeTag cones frees plan selected regimes) (fun _ _ => (1 : Int)) value
  simp only [list_product_ones_integer, Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  apply congrArg (fun coefficient => coefficient * value cells)
  apply congrArg List.prod
  apply List.map_congr_left
  intro f _
  exact layer_current_degree_tag_multiplicity cones frees plan selected regimes f (cells f)

theorem selection_size_unique_bit_indicator (vertices : FiniteListing V) (chosen : V → Prop)
    (unique : ∀ a b, chosen a → chosen b → a = b) :
    selectionSize vertices.elements chosen = bitValue (decide (∃ v, chosen v)) := by
  by_cases present : ∃ v, chosen v
  · have upper := layer_unique_selection_bound vertices chosen unique
    have positive := (selection_size_positive_iff_exists vertices chosen).mpr present
    rw [bit_value_decide, if_pos present]
    omega
  · rw [bit_value_decide, if_neg present]
    apply (selection_size_zero_iff_absent vertices chosen).mpr
    exact fun v hit => present ⟨v, hit⟩

/-- The degree cell's return bit is the exact literal return-edge
increment, not merely a Boolean indicator with an assumed multiplicity. -/
theorem layer_current_source_shot_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (row : LayerCurrentSourceTargets plan selected regimes f → Prop) :
    bitValue (layerCurrentDegreeTag cones frees plan selected regimes f row).snd =
      match plan.ret with
      | none => 0
      | some r => selectionSize (layerNextTargetListing cones frees selected).elements
          (fun target => target.val = .inr r ∧
            subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) row target) := by
  have unique : ∀ a b : LayerCurrentSourceTargets plan selected regimes f,
      (¬ LayerCurrentSourcePhysical plan selected regimes f a ∧ row a) →
      (¬ LayerCurrentSourcePhysical plan selected regimes f b ∧ row b) → a = b :=
    fun a b first second => layer_current_source_unique_return plan selected regimes f a b first.1 second.1
  have bitCount := selection_size_unique_bit_indicator
    (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (fun target => ¬ LayerCurrentSourcePhysical plan selected regimes f target ∧ row target) unique
  change bitValue (decide (∃ target : LayerCurrentSourceTargets plan selected regimes f,
    ¬ LayerCurrentSourcePhysical plan selected regimes f target ∧ row target)) = _
  rw [← bitCount]
  have contained : ∀ target, ¬ LevelPhysicalNode plan.ret target.val ∧
      subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) row target →
      LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target := fun _ hit => hit.2.1
  have count := contained_selection_size (layerNextTargetListing cones frees selected) contained
  have flags : subsetRestriction (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f)
      (fun target => ¬ LevelPhysicalNode plan.ret target.val ∧
        subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) row target) =
      (fun target => ¬ LayerCurrentSourcePhysical plan selected regimes f target ∧ row target) := by
    funext target
    apply propext
    exact ⟨fun hit => ⟨hit.1, hit.2.2⟩, fun hit => ⟨hit.1, target.property, hit.2⟩⟩
  rw [flags] at count
  change selectionSize (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
      (fun target => ¬ LayerCurrentSourcePhysical plan selected regimes f target ∧ row target) =
    selectionSize (layerNextTargetListing cones frees selected).elements
      (fun target => ¬ LevelPhysicalNode plan.ret target.val ∧
        subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) row target) at count
  rw [count]
  cases named : plan.ret with
  | none =>
    apply (selection_size_zero_iff_absent _ _).mpr
    intro target hit
    cases shape : target.val with
    | inl c => exact hit.1 (by simp [LevelPhysicalNode, shape])
    | inr g => exact hit.1 (by simp [LevelPhysicalNode, shape])
  | some r =>
    have marks : (fun target : {v : Sum C F // selected v} =>
        ¬ LevelPhysicalNode (some r) target.val ∧
          subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) row target) =
        (fun target => target.val = .inr r ∧
          subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) row target) := by
      funext target
      cases shape : target.val with
      | inl c => simp [LevelPhysicalNode]
      | inr g => simp [LevelPhysicalNode, eq_comm]
    rw [marks]

noncomputable def layerCurrentRowsConfiguration (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerIncomingConfiguration (LayerNextProfiles plan selected.val) :=
  (freeMatrixToRegimeConfiguration (LayerNextProfiles plan selected.val) regimes enabled
    (layer_next_first_regime_no_forced plan selected.val selected.property.1
      selected.property.2.1 regimes enabled)
    (regimeSourceRowsToMatrix (LayerNextProfiles plan selected.val) regimes rows)).val

noncomputable def layerCurrentDegreeValues (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f) : LayerTrackedValues F where
  direct := old.direct + selectionSize (layerNextTargetListing cones frees selected.val).elements
    (fun target => layerRegimeDirectBit (regimes target) = true)
  returnDirect := old.returnDirect + layerNextReturnRowCount cones frees plan selected
    (fun target => layerRegimeDirectBit (regimes target) = true)
  degree f := old.degree f + (cells f).fst.val
  returnShots f := old.returnShots f + bitValue (cells f).snd

theorem layer_current_degree_values_raw (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) (old : LayerTrackedValues F) :
    layerRawTrackedNext cones frees plan selected (layerCurrentRowsConfiguration plan selected regimes enabled rows) old =
      layerCurrentDegreeValues cones frees plan selected regimes old
        (fun f => layerCurrentDegreeTag cones frees plan selected.val regimes f (rows f)) := by
  apply layer_tracked_values_ext
  · rfl
  · rfl
  · funext f
    exact congrArg (fun n => old.degree f + n)
      (layer_current_source_degree_actual cones frees plan selected.val regimes f (rows f)).symm
  · funext f
    exact congrArg (fun n => old.returnShots f + n)
      (layer_current_source_shot_actual cones frees plan selected.val regimes f (rows f)).symm

/-- Exact simultaneous replacement of all source edge choices in a
signed branch. The arbitrary future may inspect every raw counter. -/
theorem layer_current_rows_future_degree_tags_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (future : LayerTrackedValues F → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
        future (layerRawTrackedNext cones frees plan selected
          (layerCurrentRowsConfiguration plan selected regimes enabled rows) old))).sum =
      ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected.val regimes)).elements.map
        (fun cells => (frees.elements.map (fun f =>
          (layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f) : Int))).prod *
            future (layerCurrentDegreeValues cones frees plan selected regimes old cells))).sum := by
  have updates := congrArg List.sum (List.map_congr_left
    (l := (layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements) (fun rows _ =>
        congrArg future (layer_current_degree_values_raw cones frees plan selected regimes enabled rows old)))
  exact updates.trans (layer_current_rows_degree_tags_sum cones frees plan selected.val regimes
    (fun cells => future (layerCurrentDegreeValues cones frees plan selected regimes old cells)))

theorem layer_next_signed_degree_tags_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (future : LayerTrackedValues F → Int) :
    layerNextSignedRowsSum cones frees plan selected
      (fun config => future (layerRawTrackedNext cones frees plan selected config old)) =
      ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
          ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected.val regimes.val)).elements.map
            (fun cells => (frees.elements.map (fun f =>
              (layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes.val f (cells f) : Int))).prod *
                future (layerCurrentDegreeValues cones frees plan selected regimes.val old cells))).sum)).sum := by
  unfold layerNextSignedRowsSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  apply congrArg (fun rowSum =>
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val * rowSum)
  exact layer_current_rows_future_degree_tags_sum cones frees plan selected regimes.val regimes.property old future

noncomputable def layerNextDegreeTagsSum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (future : LayerTrackedValues F → Int) : Int :=
  ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
    (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
      ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected.val regimes.val)).elements.map
        (fun cells => (frees.elements.map (fun f =>
          (layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes.val f (cells f) : Int))).prod *
            future (layerCurrentDegreeValues cones frees plan selected regimes.val old cells))).sum)).sum

theorem layer_future_plain_degree_tags_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected value key =
      layerNextDegreeTagsSum cones frees plan selected value (fun next =>
        layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected) next key) := by
  unfold layerFuturePlainSignedStep layerNextDegreeTagsSum
  exact layer_next_signed_degree_tags_sum cones frees plan selected value (fun next =>
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected) next key)

theorem layer_future_refined_degree_tags_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected value key histogram =
      layerNextDegreeTagsSum cones frees plan selected value (fun next =>
        layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected) next key histogram) := by
  unfold layerFutureRefinedSignedStep layerNextDegreeTagsSum
  exact layer_next_signed_degree_tags_sum cones frees plan selected value (fun next =>
    layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected) next key histogram)

/-- The complete literal plain successor now uses degree cells instead
of source-to-target edge subsets, retaining every signed regime. -/
theorem layer_future_plain_degree_tags_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan value key =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        layerNextDegreeTagsSum cones frees plan selected value (fun next =>
          layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected) next key))).sum := by
  rw [layer_future_plain_signed_successor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact layer_future_plain_degree_tags_step cones frees layers plan selected value key

theorem layer_future_refined_degree_tags_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan value key histogram =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        layerNextDegreeTagsSum cones frees plan selected value (fun next =>
          layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected) next key histogram))).sum := by
  rw [layer_future_refined_signed_successor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact layer_future_refined_degree_tags_step cones frees layers plan selected value key histogram

end ReducibleFlow.Formal

