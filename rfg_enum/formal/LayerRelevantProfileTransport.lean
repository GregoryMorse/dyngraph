module
public import LayerConfigurationFreeRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {C : Type u} {F : Type w} {G : Type z} {V : Type q}

/-- An ineligible source cannot witness previous-layer coverage. Masking
it out is exact on every admissible incoming neighborhood. -/
def layerEligiblePreviousProfile (profile : LayerIncomingProfile C F) : LayerIncomingProfile C F where
  forced := profile.forced
  previousCones := profile.previousCones
  previousFrees f := profile.previousFrees f ∧ profile.eligibleFrees f
  eligibleFrees := profile.eligibleFrees
  first := profile.first

theorem layer_eligible_previous_chosen (profile : LayerIncomingProfile C F)
    (bits : LayerIncomingBits F) (eligible : LayerColumnEligible profile bits) :
    LayerChosenPrevious (layerEligiblePreviousProfile profile) bits ↔ LayerChosenPrevious profile bits := by
  constructor
  · rintro ⟨f, hit, previous, _⟩
    exact ⟨f, hit, previous⟩
  · rintro ⟨f, hit, previous⟩
    exact ⟨f, hit, previous, eligible f hit⟩

theorem layer_eligible_previous_column_good (profile : LayerIncomingProfile C F)
    (bits : LayerIncomingBits F) (eligible : LayerColumnEligible profile bits) :
    LayerColumnGood (layerEligiblePreviousProfile profile) bits ↔ LayerColumnGood profile bits := by
  have previous := layer_eligible_previous_chosen profile bits eligible
  change (if profile.first then LayerOnlyRootIncoming profile bits else
    (LayerForcedPrevious profile ∨ LayerChosenPrevious (layerEligiblePreviousProfile profile) bits) ∧
      ¬ LayerOnlyConeIncoming profile bits) ↔ _
  rw [previous]
  exact Iff.rfl

def layerEligiblePreviousConfiguration (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) :
    LayerIncomingConfiguration (fun v => layerEligiblePreviousProfile (profiles v)) := config

def layerUnmaskedPreviousConfiguration (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration (fun v => layerEligiblePreviousProfile (profiles v))) :
    LayerIncomingConfiguration profiles := config

theorem layer_eligible_previous_configuration_good (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) :
    LayerConfigurationGood (fun v => layerEligiblePreviousProfile (profiles v))
      (layerEligiblePreviousConfiguration profiles config) ↔ LayerConfigurationGood profiles config :=
  ⟨fun good v => (layer_eligible_previous_column_good (profiles v) (config v).val (config v).property).mp (good v),
    fun good v => (layer_eligible_previous_column_good (profiles v) (config v).val (config v).property).mpr (good v)⟩

def layerEligiblePreviousGoodLabels (profiles : V → LayerIncomingProfile C F) :
    LabelIso {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config}
      {config : LayerIncomingConfiguration (fun v => layerEligiblePreviousProfile (profiles v)) //
        LayerConfigurationGood (fun v => layerEligiblePreviousProfile (profiles v)) config} where
  forward config := ⟨config.val, (layer_eligible_previous_configuration_good profiles config.val).mpr config.property⟩
  backward config := ⟨config.val, (layer_eligible_previous_configuration_good profiles config.val).mp config.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

/-- Relevant correspondence only equates previous-layer membership
among eligible physical sources. A placed virtual return may have a
different historical cohort without changing any actual column. -/
structure LayerProfileRelevantFreeMatch (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G) : Prop where
  forced : ∀ c, second.forced c ↔ first.forced c
  previousCones : ∀ c, second.previousCones c ↔ first.previousCones c
  previousEligibleFrees : ∀ f,
    (second.previousFrees (labels.forward f) ∧ second.eligibleFrees (labels.forward f)) ↔
      (first.previousFrees f ∧ first.eligibleFrees f)
  eligibleFrees : ∀ f, second.eligibleFrees (labels.forward f) ↔ first.eligibleFrees f
  firstLayer : second.first = first.first

theorem layer_relevant_masked_profile_match (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileRelevantFreeMatch labels first second) :
    LayerProfileFreeMatch labels (layerEligiblePreviousProfile first) (layerEligiblePreviousProfile second) where
  forced := same.forced
  previousCones := same.previousCones
  previousFrees := same.previousEligibleFrees
  eligibleFrees := same.eligibleFrees
  firstLayer := same.firstLayer

/-- This is a bijection of actual eligible, good incoming configurations,
not equality of a proxy coefficient or a feasibility assumption. -/
def layerRelevantGoodFreeConfigurationLabels (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileRelevantFreeMatch labels (first v) (second v)) :
    LabelIso {config : LayerIncomingConfiguration first // LayerConfigurationGood first config}
      {config : LayerIncomingConfiguration second // LayerConfigurationGood second config} :=
  ((layerEligiblePreviousGoodLabels first).trans
    (layerGoodFreeConfigurationLabels labels
      (fun v => layerEligiblePreviousProfile (first v))
      (fun v => layerEligiblePreviousProfile (second v))
      (fun v => layer_relevant_masked_profile_match labels (first v) (second v) (same v)))).trans
        (layerEligiblePreviousGoodLabels second).symm

theorem layer_relevant_good_configuration_bits (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileRelevantFreeMatch labels (first v) (second v))
    (config : {config : LayerIncomingConfiguration first // LayerConfigurationGood first config}) (v : V) :
    (((layerRelevantGoodFreeConfigurationLabels labels first second same).forward config).val v).val =
      transportLayerFreeBits labels (config.val v).val := rfl

theorem layer_relevant_good_configuration_direct (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileRelevantFreeMatch labels (first v) (second v))
    (config : {config : LayerIncomingConfiguration first // LayerConfigurationGood first config}) (v : V) :
    (((layerRelevantGoodFreeConfigurationLabels labels first second same).forward config).val v).val.direct =
      (config.val v).val.direct := rfl

theorem layer_relevant_good_configuration_free_edge (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileRelevantFreeMatch labels (first v) (second v))
    (config : {config : LayerIncomingConfiguration first // LayerConfigurationGood first config}) (v : V) (f : F) :
    (((layerRelevantGoodFreeConfigurationLabels labels first second same).forward config).val v).val.freeSources
      (labels.forward f) ↔ (config.val v).val.freeSources f := by
  change (config.val v).val.freeSources (labels.backward (labels.forward f)) ↔ _
  rw [labels.left_inverse]

end ReducibleFlow.Formal


