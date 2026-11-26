module
public import LayerRegimeProductSieve
public import FiniteMarkedSelection
public import FiniteLabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q z
variable {C : Type u} {F : Type w} {V : Type q} {W : Type z}

open Classical

def transportLayerIncomingConfiguration (labels : LabelIso V W)
    (sourceProfiles : V → LayerIncomingProfile C F) (targetProfiles : W → LayerIncomingProfile C F)
    (same : ∀ v, targetProfiles (labels.forward v) = sourceProfiles v)
    (config : LayerIncomingConfiguration sourceProfiles) : LayerIncomingConfiguration targetProfiles :=
  fun v => ⟨(config (labels.backward v)).val, by
    have carried := same (labels.backward v)
    rw [labels.right_inverse] at carried
    rw [carried]
    exact (config (labels.backward v)).property⟩

def inverseTransportLayerIncomingConfiguration (labels : LabelIso V W)
    (sourceProfiles : V → LayerIncomingProfile C F) (targetProfiles : W → LayerIncomingProfile C F)
    (same : ∀ v, targetProfiles (labels.forward v) = sourceProfiles v)
    (config : LayerIncomingConfiguration targetProfiles) : LayerIncomingConfiguration sourceProfiles :=
  fun v => ⟨(config (labels.forward v)).val, by
    rw [← same v]
    exact (config (labels.forward v)).property⟩

theorem layer_incoming_configuration_transport_inverse (labels : LabelIso V W)
    (sourceProfiles : V → LayerIncomingProfile C F) (targetProfiles : W → LayerIncomingProfile C F)
    (same : ∀ v, targetProfiles (labels.forward v) = sourceProfiles v)
    (config : LayerIncomingConfiguration sourceProfiles) :
    inverseTransportLayerIncomingConfiguration labels sourceProfiles targetProfiles same
      (transportLayerIncomingConfiguration labels sourceProfiles targetProfiles same config) = config := by
  funext v
  apply Subtype.ext
  change (config (labels.backward (labels.forward v))).val = (config v).val
  rw [labels.left_inverse]

theorem layer_incoming_configuration_inverse_transport (labels : LabelIso V W)
    (sourceProfiles : V → LayerIncomingProfile C F) (targetProfiles : W → LayerIncomingProfile C F)
    (same : ∀ v, targetProfiles (labels.forward v) = sourceProfiles v)
    (config : LayerIncomingConfiguration targetProfiles) :
    transportLayerIncomingConfiguration labels sourceProfiles targetProfiles same
      (inverseTransportLayerIncomingConfiguration labels sourceProfiles targetProfiles same config) = config := by
  funext v
  apply Subtype.ext
  change (config (labels.forward (labels.backward v))).val = (config v).val
  rw [labels.right_inverse]

def layerIncomingConfigurationTargetLabels (labels : LabelIso V W)
    (sourceProfiles : V → LayerIncomingProfile C F) (targetProfiles : W → LayerIncomingProfile C F)
    (same : ∀ v, targetProfiles (labels.forward v) = sourceProfiles v) :
    LabelIso (LayerIncomingConfiguration sourceProfiles) (LayerIncomingConfiguration targetProfiles) where
  forward := transportLayerIncomingConfiguration labels sourceProfiles targetProfiles same
  backward := inverseTransportLayerIncomingConfiguration labels sourceProfiles targetProfiles same
  left_inverse := layer_incoming_configuration_transport_inverse labels sourceProfiles targetProfiles same
  right_inverse := layer_incoming_configuration_inverse_transport labels sourceProfiles targetProfiles same

theorem layer_incoming_configuration_good_transport (labels : LabelIso V W)
    (sourceProfiles : V → LayerIncomingProfile C F) (targetProfiles : W → LayerIncomingProfile C F)
    (same : ∀ v, targetProfiles (labels.forward v) = sourceProfiles v)
    (config : LayerIncomingConfiguration sourceProfiles) :
    LayerConfigurationGood targetProfiles
      (transportLayerIncomingConfiguration labels sourceProfiles targetProfiles same config) ↔
        LayerConfigurationGood sourceProfiles config := by
  constructor
  · intro good v
    have accepted := good (labels.forward v)
    change LayerColumnGood (targetProfiles (labels.forward v)) (config (labels.backward (labels.forward v))).val at accepted
    rw [labels.left_inverse, same v] at accepted
    exact accepted
  · intro good v
    have carried := same (labels.backward v)
    rw [labels.right_inverse] at carried
    change LayerColumnGood (targetProfiles v) (config (labels.backward v)).val
    rw [carried]
    exact good (labels.backward v)

def layerGoodConfigurationTargetLabels (labels : LabelIso V W)
    (sourceProfiles : V → LayerIncomingProfile C F) (targetProfiles : W → LayerIncomingProfile C F)
    (same : ∀ v, targetProfiles (labels.forward v) = sourceProfiles v) :
    LabelIso {config : LayerIncomingConfiguration sourceProfiles // LayerConfigurationGood sourceProfiles config}
      {config : LayerIncomingConfiguration targetProfiles // LayerConfigurationGood targetProfiles config} :=
  markedSubtypeLabels (layerIncomingConfigurationTargetLabels labels sourceProfiles targetProfiles same) _ _
    (layer_incoming_configuration_good_transport labels sourceProfiles targetProfiles same)

/-- Independent disjoint target sets give a literal product of incoming
configuration families; every target's full neighborhood stays intact. -/
def layerGoodConfigurationSumLabels (leftProfiles : V → LayerIncomingProfile C F)
    (rightProfiles : W → LayerIncomingProfile C F) :
    LabelIso
      {config : LayerIncomingConfiguration (Sum.elim leftProfiles rightProfiles) //
        LayerConfigurationGood (Sum.elim leftProfiles rightProfiles) config}
      ({config : LayerIncomingConfiguration leftProfiles // LayerConfigurationGood leftProfiles config} ×
        {config : LayerIncomingConfiguration rightProfiles // LayerConfigurationGood rightProfiles config}) where
  forward := fun config =>
    (⟨fun v => config.val (.inl v), fun v => config.property (.inl v)⟩,
      ⟨fun v => config.val (.inr v), fun v => config.property (.inr v)⟩)
  backward := fun pair => ⟨(fun node => match node with
    | .inl v => pair.fst.val v
    | .inr v => pair.snd.val v), by
    intro v
    cases v with
    | inl v => exact pair.fst.property v
    | inr v => exact pair.snd.property v⟩
  left_inverse := by
    intro config
    apply Subtype.ext
    funext v
    cases v <;> rfl
  right_inverse := by
    intro pair
    apply Prod.ext <;> apply Subtype.ext <;> rfl

end ReducibleFlow.Formal

