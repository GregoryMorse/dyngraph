module
public import LayerConfigurationTargetTransport
public import LayerRegimeMatrixReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {C : Type u} {F : Type w} {G : Type z} {V : Type q}

open Classical

def transportLayerFreeBits (labels : LabelIso F G) (bits : LayerIncomingBits F) : LayerIncomingBits G where
  direct := bits.direct
  freeSources := fun g => bits.freeSources (labels.backward g)

theorem layer_free_bits_transport_roundtrip (labels : LabelIso F G) (bits : LayerIncomingBits F) :
    transportLayerFreeBits labels.symm (transportLayerFreeBits labels bits) = bits := by
  apply layer_incoming_bits_ext
  · rfl
  · funext f
    change bits.freeSources (labels.backward (labels.forward f)) = bits.freeSources f
    rw [labels.left_inverse]

/-- Exact profile correspondence under a free-source renaming. It
mentions the real forced and eligible sets, not their cardinalities. -/
structure LayerProfileFreeMatch (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G) : Prop where
  forced : ∀ c, second.forced c ↔ first.forced c
  previousCones : ∀ c, second.previousCones c ↔ first.previousCones c
  previousFrees : ∀ f, second.previousFrees (labels.forward f) ↔ first.previousFrees f
  eligibleFrees : ∀ f, second.eligibleFrees (labels.forward f) ↔ first.eligibleFrees f
  firstLayer : second.first = first.first

theorem layer_profile_free_match_inverse (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) :
    LayerProfileFreeMatch labels.symm second first where
  forced := fun c => (same.forced c).symm
  previousCones := fun c => (same.previousCones c).symm
  previousFrees := fun g => by
    have carried := (same.previousFrees (labels.backward g)).symm
    rw [labels.right_inverse] at carried
    exact carried
  eligibleFrees := fun g => by
    have carried := (same.eligibleFrees (labels.backward g)).symm
    rw [labels.right_inverse] at carried
    exact carried
  firstLayer := same.firstLayer.symm

theorem layer_free_transport_forced_previous (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) :
    LayerForcedPrevious second ↔ LayerForcedPrevious first := by
  constructor
  · rintro ⟨c, forced, previous⟩
    exact ⟨c, (same.forced c).mp forced, (same.previousCones c).mp previous⟩
  · rintro ⟨c, forced, previous⟩
    exact ⟨c, (same.forced c).mpr forced, (same.previousCones c).mpr previous⟩

theorem layer_free_transport_chosen_previous (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) (bits : LayerIncomingBits F) :
    LayerChosenPrevious second (transportLayerFreeBits labels bits) ↔ LayerChosenPrevious first bits := by
  constructor
  · rintro ⟨g, hit, previous⟩
    have carried := same.previousFrees (labels.backward g)
    rw [labels.right_inverse] at carried
    exact ⟨labels.backward g, hit, carried.mp previous⟩
  · rintro ⟨f, hit, previous⟩
    refine ⟨labels.forward f, ?_, (same.previousFrees f).mpr previous⟩
    change bits.freeSources (labels.backward (labels.forward f))
    rw [labels.left_inverse]
    exact hit

theorem layer_free_transport_singleton (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) :
    LayerSingletonForced second ↔ LayerSingletonForced first := by
  constructor
  · rintro ⟨c, forced, only⟩
    exact ⟨c, (same.forced c).mp forced, fun a hit => only a ((same.forced a).mpr hit)⟩
  · rintro ⟨c, forced, only⟩
    exact ⟨c, (same.forced c).mpr forced, fun a hit => only a ((same.forced a).mp hit)⟩

theorem layer_free_transport_no_sources (labels : LabelIso F G) (bits : LayerIncomingBits F) :
    (∀ g, ¬ (transportLayerFreeBits labels bits).freeSources g) ↔ ∀ f, ¬ bits.freeSources f := by
  constructor
  · intro absent f hit
    apply absent (labels.forward f)
    change bits.freeSources (labels.backward (labels.forward f))
    rw [labels.left_inverse]
    exact hit
  · intro absent g
    exact absent (labels.backward g)

theorem layer_free_transport_only_cone (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) (bits : LayerIncomingBits F) :
    LayerOnlyConeIncoming second (transportLayerFreeBits labels bits) ↔ LayerOnlyConeIncoming first bits := by
  rw [layer_only_cone_incoming_iff, layer_only_cone_incoming_iff,
    layer_free_transport_singleton labels first second same, layer_free_transport_no_sources]
  rfl

theorem layer_free_transport_only_root (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) (bits : LayerIncomingBits F) :
    LayerOnlyRootIncoming second (transportLayerFreeBits labels bits) ↔ LayerOnlyRootIncoming first bits := by
  have noForced : (∀ c, ¬ second.forced c) ↔ ∀ c, ¬ first.forced c :=
    ⟨fun absent c hit => absent c ((same.forced c).mpr hit),
      fun absent c hit => absent c ((same.forced c).mp hit)⟩
  unfold LayerOnlyRootIncoming
  rw [noForced, layer_free_transport_no_sources]
  rfl

theorem layer_free_transport_column_good (labels : LabelIso F G)
    (first : LayerIncomingProfile C F) (second : LayerIncomingProfile C G)
    (same : LayerProfileFreeMatch labels first second) (bits : LayerIncomingBits F) :
    LayerColumnGood second (transportLayerFreeBits labels bits) ↔ LayerColumnGood first bits := by
  unfold LayerColumnGood
  rw [same.firstLayer]
  cases first.first with
  | true => exact layer_free_transport_only_root labels first second same bits
  | false =>
    rw [layer_free_transport_forced_previous labels first second same,
      layer_free_transport_chosen_previous labels first second same bits,
      layer_free_transport_only_cone labels first second same bits]
    simp

def transportLayerFreeConfiguration (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileFreeMatch labels (first v) (second v))
    (config : LayerIncomingConfiguration first) : LayerIncomingConfiguration second :=
  fun v => ⟨transportLayerFreeBits labels (config v).val, by
    intro g hit
    have active := (config v).property (labels.backward g) hit
    have carried := (same v).eligibleFrees (labels.backward g)
    rw [labels.right_inverse] at carried
    exact carried.mpr active⟩

theorem layer_free_configuration_transport_roundtrip (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileFreeMatch labels (first v) (second v))
    (config : LayerIncomingConfiguration first) :
    transportLayerFreeConfiguration labels.symm second first
      (fun v => layer_profile_free_match_inverse labels (first v) (second v) (same v))
      (transportLayerFreeConfiguration labels first second same config) = config := by
  funext v
  apply Subtype.ext
  exact layer_free_bits_transport_roundtrip labels (config v).val

theorem layer_free_configuration_inverse_transport (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileFreeMatch labels (first v) (second v))
    (config : LayerIncomingConfiguration second) :
    transportLayerFreeConfiguration labels first second same
      (transportLayerFreeConfiguration labels.symm second first
        (fun v => layer_profile_free_match_inverse labels (first v) (second v) (same v)) config) = config := by
  funext v
  apply Subtype.ext
  exact layer_free_bits_transport_roundtrip labels.symm (config v).val

def layerFreeConfigurationLabels (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileFreeMatch labels (first v) (second v)) :
    LabelIso (LayerIncomingConfiguration first) (LayerIncomingConfiguration second) where
  forward := transportLayerFreeConfiguration labels first second same
  backward := transportLayerFreeConfiguration labels.symm second first
    (fun v => layer_profile_free_match_inverse labels (first v) (second v) (same v))
  left_inverse := layer_free_configuration_transport_roundtrip labels first second same
  right_inverse := layer_free_configuration_inverse_transport labels first second same

theorem layer_free_configuration_good_transport (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileFreeMatch labels (first v) (second v))
    (config : LayerIncomingConfiguration first) :
    LayerConfigurationGood second (transportLayerFreeConfiguration labels first second same config) ↔
      LayerConfigurationGood first config :=
  ⟨fun good v => (layer_free_transport_column_good labels (first v) (second v) (same v) (config v).val).mp (good v),
    fun good v => (layer_free_transport_column_good labels (first v) (second v) (same v) (config v).val).mpr (good v)⟩

def layerGoodFreeConfigurationLabels (labels : LabelIso F G)
    (first : V → LayerIncomingProfile C F) (second : V → LayerIncomingProfile C G)
    (same : ∀ v, LayerProfileFreeMatch labels (first v) (second v)) :
    LabelIso {config : LayerIncomingConfiguration first // LayerConfigurationGood first config}
      {config : LayerIncomingConfiguration second // LayerConfigurationGood second config} :=
  markedSubtypeLabels (layerFreeConfigurationLabels labels first second same) _ _
    (layer_free_configuration_good_transport labels first second same)

end ReducibleFlow.Formal

