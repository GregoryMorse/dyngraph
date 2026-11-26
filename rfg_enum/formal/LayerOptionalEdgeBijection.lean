module
public import LayerRegimeProductSieve
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

/-- Actual optional edge matrix and direct-set bits; forced focus arcs
are supplied by the fixed profiles and are not optional choices. -/
structure LayerOptionalEdges (F : Type w) (V : Type q) where
  freeEdges : F → V → Prop
  direct : V → Bool

def LayerOptionalEdgesEligible (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) : Prop :=
  ∀ f v, data.freeEdges f v → (profiles v).eligibleFrees f

abbrev LayerEligibleOptionalEdges (profiles : V → LayerIncomingProfile C F) :=
  {data : LayerOptionalEdges F V // LayerOptionalEdgesEligible profiles data}

noncomputable def layerOptionalEdgesListing (vertices : FiniteListing V) (frees : FiniteListing F) :
    FiniteListing (LayerOptionalEdges F V) := by
  let records := productListing (matrixListing frees vertices) (functionListing vertices boolListing false)
  exact listingFromCover (records.elements.map (fun record => LayerOptionalEdges.mk record.1 record.2))
    (fun data => List.mem_map.mpr ⟨(data.freeEdges, data.direct), records.complete _, by cases data; rfl⟩)

noncomputable def layerEligibleOptionalEdgesListing (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) : FiniteListing (LayerEligibleOptionalEdges profiles) :=
  subtypeListing (layerOptionalEdgesListing vertices frees) (LayerOptionalEdgesEligible profiles)

def layerIncomingOptionalEdgeLabels (profiles : V → LayerIncomingProfile C F) :
    LabelIso (LayerIncomingConfiguration profiles) (LayerEligibleOptionalEdges profiles) where
  forward := fun config => ⟨⟨fun f v => (config v).val.freeSources f, fun v => (config v).val.direct⟩,
    fun f v edge => (config v).property f edge⟩
  backward := fun data v => ⟨⟨data.val.direct v, fun f => data.val.freeEdges f v⟩,
    fun f edge => data.property f v edge⟩
  left_inverse := fun _ => funext (fun _ => Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

def layerOptionalIncoming (profiles : V → LayerIncomingProfile C F) (data : LayerOptionalEdges F V) :
    Option (Sum C F) → V → Prop
  | none, v => data.direct v = true
  | some (.inl c), v => (profiles v).forced c
  | some (.inr f), v => data.freeEdges f v

def LayerOptionalOnlyRoot (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) (v : V) : Prop :=
  ∀ source, layerOptionalIncoming profiles data source v ↔ source = none

def LayerOptionalHasPrevious (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) (v : V) : Prop :=
  (∃ c, (profiles v).previousCones c ∧ layerOptionalIncoming profiles data (some (.inl c)) v) ∨
    (∃ f, (profiles v).previousFrees f ∧ layerOptionalIncoming profiles data (some (.inr f)) v)

def LayerOptionalOnlyCone (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) (v : V) : Prop :=
  ∃ c, layerOptionalIncoming profiles data (some (.inl c)) v ∧
    ∀ source, layerOptionalIncoming profiles data source v → source = some (.inl c)

def LayerOptionalEdgesGood (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) : Prop :=
  ∀ v, if (profiles v).first then LayerOptionalOnlyRoot profiles data v else
    LayerOptionalHasPrevious profiles data v ∧ ¬ LayerOptionalOnlyCone profiles data v

theorem layer_optional_incoming_column (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) (source : Option (Sum C F)) (v : V) :
    layerOptionalIncoming profiles ((layerIncomingOptionalEdgeLabels profiles).forward config).val source v ↔
      layerIncomingNeighborhood (profiles v) (config v).val source := by
  cases source with
  | none => rfl
  | some source => cases source <;> rfl

theorem layer_optional_only_root_iff (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) (v : V) :
    LayerOptionalOnlyRoot profiles data v ↔
      data.direct v = true ∧ (∀ c, ¬ (profiles v).forced c) ∧ ∀ f, ¬ data.freeEdges f v := by
  constructor
  · intro only
    refine ⟨(only none).mpr rfl, ?_, ?_⟩
    · intro c hit
      have impossible := (only (some (.inl c))).mp hit
      cases impossible
    · intro f hit
      have impossible := (only (some (.inr f))).mp hit
      cases impossible
  · rintro ⟨root, noCone, noFree⟩ source
    cases source with
    | none => exact ⟨fun _ => rfl, fun _ => root⟩
    | some source =>
      cases source with
      | inl c => exact ⟨fun hit => False.elim (noCone c hit), fun impossible => by cases impossible⟩
      | inr f => exact ⟨fun hit => False.elim (noFree f hit), fun impossible => by cases impossible⟩

theorem layer_optional_column_good (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) (v : V) :
    (if (profiles v).first then
      LayerOptionalOnlyRoot profiles ((layerIncomingOptionalEdgeLabels profiles).forward config).val v else
      LayerOptionalHasPrevious profiles ((layerIncomingOptionalEdgeLabels profiles).forward config).val v ∧
        ¬ LayerOptionalOnlyCone profiles ((layerIncomingOptionalEdgeLabels profiles).forward config).val v) ↔
      LayerColumnGood (profiles v) (config v).val := by
  cases first : (profiles v).first with
  | true =>
    simp [first, LayerColumnGood,
      layer_optional_only_root_iff, LayerOnlyRootIncoming, layerIncomingOptionalEdgeLabels]
  | false =>
    simp only [first, Bool.false_eq_true, if_false, LayerColumnGood]
    have previous : LayerOptionalHasPrevious profiles
        ((layerIncomingOptionalEdgeLabels profiles).forward config).val v ↔
          LayerForcedPrevious (profiles v) ∨ LayerChosenPrevious (profiles v) (config v).val := by
      unfold LayerOptionalHasPrevious LayerForcedPrevious LayerChosenPrevious
      simp only [layerIncomingOptionalEdgeLabels, layerOptionalIncoming, and_comm]
    have only : LayerOptionalOnlyCone profiles
        ((layerIncomingOptionalEdgeLabels profiles).forward config).val v ↔
          LayerOnlyConeIncoming (profiles v) (config v).val := by
      constructor
      · rintro ⟨c, hit, single⟩
        refine ⟨c, (layer_optional_incoming_column profiles config _ v).mp hit, ?_⟩
        intro source edge
        exact single source ((layer_optional_incoming_column profiles config source v).mpr edge)
      · rintro ⟨c, hit, single⟩
        refine ⟨c, (layer_optional_incoming_column profiles config _ v).mpr hit, ?_⟩
        intro source edge
        exact single source ((layer_optional_incoming_column profiles config source v).mp edge)
    exact and_congr previous (not_congr only)

theorem layer_optional_configuration_good (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) :
    LayerOptionalEdgesGood profiles ((layerIncomingOptionalEdgeLabels profiles).forward config).val ↔
      LayerConfigurationGood profiles config := by
  constructor
  · intro good v
    exact (layer_optional_column_good profiles config v).mp (good v)
  · intro good v
    exact (layer_optional_column_good profiles config v).mpr (good v)

def layerGoodOptionalEdgeLabels (profiles : V → LayerIncomingProfile C F) :
    LabelIso {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config}
      {data : LayerEligibleOptionalEdges profiles // LayerOptionalEdgesGood profiles data.val} :=
  markedSubtypeLabels (layerIncomingOptionalEdgeLabels profiles) _ _ (layer_optional_configuration_good profiles)

noncomputable def layerGoodOptionalEdgesListing (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) :
    FiniteListing {data : LayerEligibleOptionalEdges profiles // LayerOptionalEdgesGood profiles data.val} :=
  subtypeListing (layerEligibleOptionalEdgesListing vertices frees profiles) _

theorem layer_good_optional_edge_count (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) :
    finiteCardinality ⟨layerGoodConfigurationListing vertices frees profiles⟩ =
      finiteCardinality ⟨layerGoodOptionalEdgesListing vertices frees profiles⟩ := by
  let labels := layerGoodOptionalEdgeLabels profiles
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem layer_good_optional_edge_weighted_sum (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerOptionalEdges F V → Int) :
    ((layerGoodConfigurationListing vertices frees profiles).elements.map (fun config =>
      weight ((layerIncomingOptionalEdgeLabels profiles).forward config.val).val)).sum =
      ((layerGoodOptionalEdgesListing vertices frees profiles).elements.map (fun data => weight data.val.val)).sum :=
  weighted_sum_relabel_integer _ _ (layerGoodOptionalEdgeLabels profiles) _ _ (fun _ => rfl)

end ReducibleFlow.Formal

