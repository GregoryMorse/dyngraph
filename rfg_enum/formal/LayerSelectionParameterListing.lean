module
public import LayerSelectionParameters

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

abbrev LayerSelectionParameter (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :=
  {key : LayerRawSelectionParameter C // LayerSelectionParameterSpec frees plan key}

abbrev LayerSelectionParameterRecord (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :=
  ((C → Prop) × Bool) × Fin (selectionSize frees.elements (LayerFreshAllowed plan) + 1)

def layerSelectionRecordKey (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (record : LayerSelectionParameterRecord frees plan) : LayerRawSelectionParameter C :=
  (record.fst, record.snd.val)

noncomputable def layerSelectionParameterRecordListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerSelectionParameterRecord frees plan) :=
  productListing (productListing (predicateListing cones.elements cones.complete) boolListing)
    (finListing (selectionSize frees.elements (LayerFreshAllowed plan) + 1))

abbrev LayerValidSelectionRecord (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :=
  {record : LayerSelectionParameterRecord frees plan //
    LayerSelectionParameterSpec frees plan (layerSelectionRecordKey frees plan record)}

noncomputable def layerValidSelectionRecordListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerValidSelectionRecord frees plan) :=
  subtypeListing (layerSelectionParameterRecordListing cones frees plan)
    (fun record => LayerSelectionParameterSpec frees plan (layerSelectionRecordKey frees plan record))

def layerSelectionRecordParameterLabels (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :
    LabelIso (LayerValidSelectionRecord frees plan) (LayerSelectionParameter frees plan) where
  forward record := ⟨layerSelectionRecordKey frees plan record.val, record.property⟩
  backward parameter := ⟨(parameter.val.fst, ⟨parameter.val.snd, Nat.lt_succ_of_le parameter.property.freshBound⟩),
    parameter.property⟩
  left_inverse record := Subtype.ext (by apply Prod.ext; rfl; apply Fin.ext; rfl)
  right_inverse parameter := Subtype.ext rfl

/-- Independent bounded parameter enumeration: cone subsets, one return
bit and k_f in 0..u, filtered by the explicit feasibility guards. It does
not enumerate all subsets of ordinary fresh labels to build the keys. -/
noncomputable def layerSelectionParameterListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerSelectionParameter frees plan) := by
  let records := layerValidSelectionRecordListing cones frees plan
  let labels := layerSelectionRecordParameterLabels frees plan
  exact listingFromCover (records.elements.map labels.forward) (fun parameter =>
    List.mem_map.mpr ⟨labels.backward parameter, records.complete _, labels.right_inverse parameter⟩)

/-- The independent guarded parameter domain and the literal legal
selection image have the same keys, in both directions. -/
def layerSelectionParameterClassLabels (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :
    LabelIso (LayerSelectionParameter frees plan) (LayerFreshSelectionClass frees plan) where
  forward parameter := ⟨parameter.val, (layer_selection_parameter_realized_iff frees plan parameter.val).mpr parameter.property⟩
  backward classIndex := ⟨classIndex.val, (layer_selection_parameter_realized_iff frees plan classIndex.val).mp classIndex.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def layerSelectionParameterSample (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (parameter : LayerSelectionParameter frees plan) : LayerNextSelection plan :=
  layerParameterSelection frees plan parameter.val parameter.property

theorem layer_selection_parameter_sample_tag (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (parameter : LayerSelectionParameter frees plan) :
    layerFreshSelectionClassTag frees plan (layerSelectionParameterSample frees plan parameter) =
      (layerSelectionParameterClassLabels frees plan).forward parameter :=
  Subtype.ext (layer_parameter_selection_key frees plan parameter.val parameter.property)

theorem layer_selection_parameter_sample_key (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (parameter : LayerSelectionParameter frees plan) :
    layerFreshSelectionKey frees plan (layerSelectionParameterSample frees plan parameter) = parameter.val :=
  layer_parameter_selection_key frees plan parameter.val parameter.property

end ReducibleFlow.Formal


