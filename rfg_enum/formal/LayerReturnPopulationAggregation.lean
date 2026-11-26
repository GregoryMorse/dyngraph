module
public import LayerReturnSourceSplit
public import DependentPiLabelTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {R : Type w}

open Classical

noncomputable def layerReturnSourceTag (normal : V → Prop) (eligible oldClass : Bool)
    (selected : LayerReturnSourceSubset normal eligible) : Bool × Bool :=
  layerOutgoingRowTag oldClass (returnSourceSubsetToRow normal eligible selected)

noncomputable def layerReturnSourceTagLabels (normal : V → Prop) (eligible oldClass : Bool)
    (cell : Bool × Bool) :
    LabelIso (TagFiber (layerReturnSourceTag normal eligible oldClass) cell)
      (TagFiber (layerOutgoingRowTag (V := {v : V // normal v}) oldClass (eligible := eligible)) cell) :=
  markedSubtypeLabels (layerReturnSourceRowLabels normal eligible) _ _ (fun _ => Iff.rfl)

theorem layer_return_source_tag_count (vertices : FiniteListing V) (normal : V → Prop)
    (eligible oldClass : Bool) (cell : Bool × Bool) :
    finiteCardinality ⟨tagFiberListing (layerReturnSourceSubsetListing vertices normal eligible)
      (layerReturnSourceTag normal eligible oldClass) cell⟩ =
        layerOutgoingCellCoefficient (subtypeListing vertices normal) oldClass eligible cell := by
  let labels := layerReturnSourceTagLabels normal eligible oldClass cell
  rw [cardinality_bijection _
    ⟨tagFiberListing (layerOutgoingRowListing (subtypeListing vertices normal) eligible)
      (layerOutgoingRowTag oldClass) cell⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact layer_outgoing_row_tag_count (subtypeListing vertices normal) oldClass eligible cell

/-- Population aggregation counts literal source-to-target edge subsets,
not a family postulated to have the evaluator's desired cell counts. -/
theorem layer_return_source_population_sum (sources : FiniteListing R) (vertices : FiniteListing V)
    (normal : V → Prop) (eligible oldClass : Bool)
    (value : ColorPopulationVector sources (Bool × Bool) → Int) :
    ((generalPiListing sources (fun _ => layerReturnSourceSubsetListing vertices normal eligible)).elements.map
      (fun choices => value (colorPopulationVector sources
        (fun source => layerReturnSourceTag normal eligible oldClass (choices source))))).sum =
      ((colorPopulationVectorListing sources layerOutgoingCellClasses).elements.map (fun counts =>
        (colorPopulationVectorCoefficient sources layerOutgoingCellClasses counts : Int) *
          ((layerOutgoingCellClasses.elements.map (fun cell =>
            layerOutgoingCellCoefficient (subtypeListing vertices normal) oldClass eligible cell ^
              (counts cell).val)).prod : Int) * value counts)).sum := by
  let labels := dependentPiFiberwiseLabels (fun _ : R => LayerReturnSourceSubset normal eligible)
    (fun _ : R => LayerOutgoingRow {v : V // normal v} eligible)
    (fun _ => layerReturnSourceRowLabels normal eligible)
  have reindexed := weighted_sum_relabel_integer
    (generalPiListing sources (fun _ => layerReturnSourceSubsetListing vertices normal eligible))
    (generalPiListing sources (fun _ => layerOutgoingRowListing (subtypeListing vertices normal) eligible))
    labels
    (fun choices => value (colorPopulationVector sources
      (fun source => layerReturnSourceTag normal eligible oldClass (choices source))))
    (fun choices => value (colorPopulationVector sources
      (fun source => layerOutgoingRowTag oldClass (choices source))))
    (fun _ => rfl)
  exact reindexed.trans (layer_outgoing_rows_population_sum sources (subtypeListing vertices normal)
    oldClass eligible value)

end ReducibleFlow.Formal

