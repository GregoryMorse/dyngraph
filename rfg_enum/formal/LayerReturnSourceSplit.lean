module
public import LayerOutgoingRowAggregation
public import ContainedSubsets
public import FiniteLabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def LayerReturnTargetAllowed (normal : V → Prop) (eligible : Bool) : Option V → Prop
  | none => eligible = true
  | some v => normal v

abbrev LayerReturnSourceSubset (normal : V → Prop) (eligible : Bool) :=
  {selected : Option V → Prop // ∀ v, selected v → LayerReturnTargetAllowed normal eligible v}

noncomputable def layerReturnSourceSubsetListing (vertices : FiniteListing V)
    (normal : V → Prop) (eligible : Bool) : FiniteListing (LayerReturnSourceSubset normal eligible) :=
  let targets := optionListing vertices
  subtypeListing (predicateListing targets.elements targets.complete) _

noncomputable def returnSourceSubsetToRow (normal : V → Prop) (eligible : Bool)
    (selected : LayerReturnSourceSubset normal eligible) :
    LayerOutgoingRow {v : V // normal v} eligible :=
  ⟨(fun v => selected.val (some v.val), decide (selected.val none)),
    fun hit => selected.property none (of_decide_eq_true hit)⟩

def returnSourceRowToSubset (normal : V → Prop) (eligible : Bool)
    (row : LayerOutgoingRow {v : V // normal v} eligible) :
    LayerReturnSourceSubset normal eligible := by
  let selected : Option V → Prop
    | none => row.val.snd = true
    | some v => subsetExtension normal row.val.fst v
  refine ⟨selected, ?_⟩
  intro v hit
  cases v with
  | none => exact row.property hit
  | some v => exact hit.1

theorem return_source_subset_row_inverse (normal : V → Prop) (eligible : Bool)
    (selected : LayerReturnSourceSubset normal eligible) :
    returnSourceRowToSubset normal eligible (returnSourceSubsetToRow normal eligible selected) = selected := by
  apply Subtype.ext
  funext target
  apply propext
  cases target with
  | none =>
    change decide (selected.val none) = true ↔ selected.val none
    simp
  | some v =>
    change (∃ member : normal v, selected.val (some v)) ↔ selected.val (some v)
    exact ⟨fun ⟨_, hit⟩ => hit, fun hit => ⟨selected.property (some v) hit, hit⟩⟩

theorem return_source_row_subset_inverse (normal : V → Prop) (eligible : Bool)
    (row : LayerOutgoingRow {v : V // normal v} eligible) :
    returnSourceSubsetToRow normal eligible (returnSourceRowToSubset normal eligible row) = row := by
  apply Subtype.ext
  apply Prod.ext
  · funext v
    apply propext
    change (∃ member : normal v.val, row.val.fst ⟨v.val, member⟩) ↔ row.val.fst v
    exact ⟨fun ⟨_, hit⟩ => hit, fun hit => ⟨v.property, hit⟩⟩
  · cases bit : row.val.snd <;>
      simp [returnSourceSubsetToRow, returnSourceRowToSubset, bit]

noncomputable def layerReturnSourceRowLabels (normal : V → Prop) (eligible : Bool) :
    LabelIso (LayerReturnSourceSubset normal eligible)
      (LayerOutgoingRow {v : V // normal v} eligible) where
  forward := returnSourceSubsetToRow normal eligible
  backward := returnSourceRowToSubset normal eligible
  left_inverse := return_source_subset_row_inverse normal eligible
  right_inverse := return_source_row_subset_inverse normal eligible

theorem layer_return_source_row_weighted_sum (vertices : FiniteListing V)
    (normal : V → Prop) (eligible : Bool)
    (weight : LayerReturnSourceSubset normal eligible → Int) :
    ((layerReturnSourceSubsetListing vertices normal eligible).elements.map weight).sum =
      ((layerOutgoingRowListing (subtypeListing vertices normal) eligible).elements.map (fun row =>
        weight (returnSourceRowToSubset normal eligible row))).sum := by
  apply weighted_sum_relabel_integer _ _ (layerReturnSourceRowLabels normal eligible)
  intro selected
  change weight selected = weight (returnSourceRowToSubset normal eligible
    (returnSourceSubsetToRow normal eligible selected))
  rw [return_source_subset_row_inverse]

theorem layer_return_source_nonreturn_iff (normal : V → Prop) (eligible : Bool)
    (selected : LayerReturnSourceSubset normal eligible) :
    (∃ v, selected.val (some v)) ↔
      ∃ v : {v : V // normal v}, (returnSourceSubsetToRow normal eligible selected).val.fst v := by
  exact ⟨fun ⟨v, hit⟩ => ⟨⟨v, selected.property (some v) hit⟩, hit⟩,
    fun ⟨v, hit⟩ => ⟨v.val, hit⟩⟩

/-- Non-return emission and the return shot have separate coordinates.
A return-only row never turns a zero non-return class positive. -/
theorem layer_return_source_tag (normal : V → Prop) (eligible oldClass : Bool)
    (selected : LayerReturnSourceSubset normal eligible) :
    layerOutgoingRowTag oldClass (returnSourceSubsetToRow normal eligible selected) =
      (oldClass || decide (∃ v, selected.val (some v)), decide (selected.val none)) := by
  apply Prod.ext
  · simp only [layerOutgoingRowTag, returnSourceSubsetToRow]
    rw [propext (layer_return_source_nonreturn_iff normal eligible selected)]
    rfl
  · rfl

end ReducibleFlow.Formal

