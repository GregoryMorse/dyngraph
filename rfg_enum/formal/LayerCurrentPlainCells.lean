module
public import LayerPlainDegreeCompression
public import LayerCurrentDegreeTagSum
public import LayerPlainFutureState
public import PermutationPowers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerCurrentPlainCellCoefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (f : F) (cell : Bool × Bool) : Nat :=
  layerOutgoingCellCoefficient (subtypeListing
    (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (LayerCurrentSourcePhysical plan selected regimes f))
    (layerDegreePositiveBit (old.degree f))
    (singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f)) cell

noncomputable def layerCurrentPlainCellTag (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected regimes f) : Bool × Bool :=
  layerDegreePlainCell (layerDegreePositiveBit (old.degree f)) cell

/-- Canonical zero/one degree values retain every plain future. Return
shots remain exact, so the accumulated return-indegree key is unchanged. -/
noncomputable def layerCurrentPlainValues (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (cells : F → Bool × Bool) : LayerTrackedValues F where
  direct := old.direct + selectionSize (layerNextTargetListing cones frees selected.val).elements
    (fun target => layerRegimeDirectBit (regimes target) = true)
  returnDirect := old.returnDirect + layerNextReturnRowCount cones frees plan selected
    (fun target => layerRegimeDirectBit (regimes target) = true)
  degree f := bitValue (cells f).fst
  returnShots f := old.returnShots f + bitValue (cells f).snd

theorem layer_current_degree_plain_values_match (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f) :
    LayerPlainValuesMatch frees frees (LabelIso.identity F)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells)
      (layerCurrentPlainValues cones frees plan selected regimes old
        (fun f => layerCurrentPlainCellTag cones frees plan selected.val regimes old f (cells f))) where
  direct := rfl
  returnDirect := rfl
  returnIndegree := rfl
  positive := by
    intro f
    change decide (bitValue (layerDegreePlainCell (layerDegreePositiveBit (old.degree f))
      (cells f)).fst ≠ 0) = layerDegreePositiveBit (old.degree f + (cells f).fst.val)
    rw [bit_value_positive_decide, layer_degree_positive_bit_add]
    rfl

theorem layer_current_degree_plain_future_table (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentPlainValues cones frees plan selected regimes old
          (fun f => layerCurrentPlainCellTag cones frees plan selected.val regimes old f (cells f))) key := by
  let same : LayerCohortStateMatch (LabelIso.identity F)
      (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected) :=
    ⟨fun _ => rfl, (fun node => by cases node <;> rfl), fun _ => Iff.rfl, Iff.rfl⟩
  exact layer_plain_future_table_transport cones frees frees (LabelIso.identity F) layers
    _ _ same _ _ (layer_current_degree_plain_values_match cones frees plan selected regimes old cells) key

/-- The degree-cell weighted family compresses to the Boolean alphabet
with its literal physical target counts. No nonzero-support assumption
is required: all impossible cells keep their zero coefficient. -/
theorem layer_current_degree_plain_cells_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (value : (F → Bool × Bool) → Int) :
    ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected regimes)).elements.map
      (fun cells => (frees.elements.map (fun f =>
        (layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (cells f) : Int))).prod *
          value (fun f => layerCurrentPlainCellTag cones frees plan selected regimes old f (cells f)))).sum =
      ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
        (frees.elements.map (fun f =>
          (layerCurrentPlainCellCoefficient cones frees plan selected regimes old f (cells f) : Int))).prod *
            value cells)).sum :=
  layer_degrees_plain_pi_sum frees
    (fun f => {target : LayerCurrentSourceTargets plan selected regimes f //
      LayerCurrentSourcePhysical plan selected regimes f target})
    (fun f => subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f))
    (fun f => layerDegreePositiveBit (old.degree f))
    (fun f => singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f)) value

theorem layer_current_degree_plain_cells_future_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected.val regimes)).elements.map
      (fun cells => (frees.elements.map (fun f =>
        (layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f) : Int))).prod *
          layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerCurrentDegreeValues cones frees plan selected regimes old cells) key)).sum =
      ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
        (frees.elements.map (fun f =>
          (layerCurrentPlainCellCoefficient cones frees plan selected.val regimes old f (cells f) : Int))).prod *
            layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
              (layerCurrentPlainValues cones frees plan selected regimes old cells) key)).sum := by
  have canonical := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected.val regimes)).elements)
    (fun cells _ => congrArg (fun future =>
      (frees.elements.map (fun f =>
        (layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f) : Int))).prod * future)
      (layer_current_degree_plain_future_table cones frees layers plan selected regimes old cells key)))
  exact canonical.trans (layer_current_degree_plain_cells_sum cones frees plan selected.val regimes old
    (fun cells => layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentPlainValues cones frees plan selected regimes old cells) key))

theorem layer_current_rows_plain_cells_future_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
        layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerRawTrackedNext cones frees plan selected
            (layerCurrentRowsConfiguration plan selected regimes enabled rows) old) key)).sum =
      ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
        (frees.elements.map (fun f =>
          (layerCurrentPlainCellCoefficient cones frees plan selected.val regimes old f (cells f) : Int))).prod *
            layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
              (layerCurrentPlainValues cones frees plan selected regimes old cells) key)).sum :=
  (layer_current_rows_future_degree_tags_sum cones frees plan selected regimes enabled old
    (fun next => layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected) next key)).trans
      (layer_current_degree_plain_cells_future_sum cones frees layers plan selected regimes old key)

noncomputable def layerNextPlainCellsSum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
    (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
      layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
        ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
          (frees.elements.map (fun f =>
            (layerCurrentPlainCellCoefficient cones frees plan selected.val regimes.val old f (cells f) : Int))).prod *
              layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
                (layerCurrentPlainValues cones frees plan selected regimes.val old cells) key)).sum)).sum

theorem layer_future_plain_cells_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      layerNextPlainCellsSum cones frees layers plan selected old key := by
  rw [layer_future_plain_degree_tags_step]
  unfold layerNextDegreeTagsSum layerNextPlainCellsSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  apply congrArg (fun weight =>
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val * weight)
  exact layer_current_degree_plain_cells_future_sum cones frees layers plan selected regimes.val old key

/-- Complete signed plain successor in the displayed Boolean cell
alphabet, before grouping fresh selections and regime populations. -/
theorem layer_future_plain_cells_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        layerNextPlainCellsSum cones frees layers plan selected old key)).sum := by
  rw [layer_future_plain_signed_successor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact layer_future_plain_cells_step cones frees layers plan selected old key

end ReducibleFlow.Formal

