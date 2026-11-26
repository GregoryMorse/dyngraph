module
public import SinkReturnCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem subtype_listing_values (listing : FiniteListing V) (P : V → Prop) :
    (subtypeListing listing P).elements.map Subtype.val =
      listing.elements.filter (fun v => @decide (P v) (Classical.propDecidable _)) := by
  classical
  change (uniqueList (subtypeVertices P listing.elements)).map Subtype.val = _
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P listing.nodup)]
  exact subtypeVertices_values P listing.elements

noncomputable def componentVertexListing (listing : FiniteListing V)
    {E : V → V → Prop} (c : Component E) :
    FiniteListing {v // componentOf E v = c} := subtypeListing listing _

noncomputable def componentSize (listing : FiniteListing V)
    {E : V → V → Prop} (c : Component E) : Nat := (componentVertexListing listing c).elements.length

def sinkFiberLabelIso {E : V → V → Prop} {h : V} (source : Source E h)
    (c : ProperComponent E h) :
    LabelIso (TagFiber (properComponentOf source) c) {v // componentOf E v = c.val} where
  forward := fun v => ⟨v.val.val, congrArg Subtype.val v.property⟩
  backward := fun v => ⟨⟨v.val, fun same => c.property (v.property.symm.trans
    (congrArg (componentOf E) same))⟩, Subtype.ext v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem sink_component_size_actual (listing : FiniteListing V)
    {E : V → V → Prop} {h : V} (source : Source E h) (c : ProperComponent E h) :
    sinkComponentSize listing source c = componentSize listing c.val := by
  let first := tagFiberListing (subtypeListing listing (fun v => v ≠ h)) (properComponentOf source) c
  let second := componentVertexListing listing c.val
  let labels := sinkFiberLabelIso source c
  have count := cardinality_bijection ⟨first⟩ ⟨second⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ first, cardinality_from_listing _ second] at count
  exact count

noncomputable def allSinkComponentListing (listing : FiniteListing V)
    (E : V → V → Prop) : FiniteListing {c : Component E // SinkComponent E c} :=
  subtypeListing (quotientListing listing (sccSetoid E)) _

noncomputable def properSinkComponentListing (listing : FiniteListing V)
    (E : V → V → Prop) (h : V) :
    FiniteListing {c : ProperComponent E h // SinkComponent E c.val} :=
  subtypeListing (properComponentListing listing E h) _

def sinkComponentLabelIso {E : V → V → Prop} {h : V}
    (source : Source E h) (flow : Flow E h) (nontrivial : ∃ v, v ≠ h) :
    LabelIso {c : ProperComponent E h // SinkComponent E c.val}
      {c : Component E // SinkComponent E c} where
  forward := fun c => ⟨c.val.val, c.property⟩
  backward := fun c => ⟨⟨c.val, sink_component_proper source flow nontrivial c.val c.property⟩, c.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem sink_weight_sum_all (listing : FiniteListing V) {E : V → V → Prop} {h : V}
    (source : Source E h) (flow : Flow E h) (nontrivial : ∃ v, v ≠ h) :
    ((properSinkComponents listing E h).map (sinkComponentSize listing source)).sum =
      ((allSinkComponentListing listing E).elements.map (fun c => componentSize listing c.val)).sum := by
  classical
  have mapped := subtype_listing_values (properComponentListing listing E h)
    (fun c => SinkComponent E c.val)
  have rewriteWeights := congrArg (fun labels => (labels.map (sinkComponentSize listing source)).sum) mapped
  rw [List.map_map] at rewriteWeights
  exact rewriteWeights.symm.trans (weighted_sum_relabel (properSinkComponentListing listing E h)
    (allSinkComponentListing listing E) (sinkComponentLabelIso source flow nontrivial)
    (fun c => sinkComponentSize listing source c.val) (fun c => componentSize listing c.val)
    (fun c => sink_component_size_actual listing source c.val))

theorem sink_weight_product_all (listing : FiniteListing V) {E : V → V → Prop} {h : V}
    (source : Source E h) (flow : Flow E h) (nontrivial : ∃ v, v ≠ h) :
    ((properSinkComponents listing E h).map (fun c => 2 ^ sinkComponentSize listing source c - 1)).prod =
      ((allSinkComponentListing listing E).elements.map (fun c => 2 ^ componentSize listing c.val - 1)).prod := by
  classical
  have mapped := subtype_listing_values (properComponentListing listing E h)
    (fun c => SinkComponent E c.val)
  have rewriteWeights := congrArg (fun labels =>
    (labels.map (fun c => 2 ^ sinkComponentSize listing source c - 1)).prod) mapped
  rw [List.map_map] at rewriteWeights
  exact rewriteWeights.symm.trans (weighted_product_relabel (properSinkComponentListing listing E h)
    (allSinkComponentListing listing E) (sinkComponentLabelIso source flow nontrivial)
    (fun c => 2 ^ sinkComponentSize listing source c.val - 1)
    (fun c => 2 ^ componentSize listing c.val - 1)
    (fun c => congrArg (fun size => 2 ^ size - 1) (sink_component_size_actual listing source c.val)))

noncomputable def coreReturnWeight (listing : FiniteListing V) {h : V}
    (core : RootSourceCore V h) : Nat :=
  ((allSinkComponentListing listing core.val).elements.map (fun c => 2 ^ componentSize listing c.val - 1)).prod *
    2 ^ (listing.elements.length - 1 -
      ((allSinkComponentListing listing core.val).elements.map (fun c => componentSize listing c.val)).sum)

theorem core_return_weight_count (listing : FiniteListing V) {h : V}
    (nontrivial : ∃ v, v ≠ h) (core : RootSourceCore V h) :
    finiteCardinality ⟨sinkReturnBitsListing listing core.val h⟩ = coreReturnWeight listing core := by
  rw [sink_return_bits_count listing core.property.2.2.1,
    sink_weight_product_all listing core.property.2.2.1 core.property.1 nontrivial,
    sink_weight_sum_all listing core.property.2.2.1 core.property.1 nontrivial]
  rfl

def AllRootReturnChoices (V : Type u) (h : V) :=
  Sigma (fun core : RootSourceCore V h => {bits : {v // v ≠ h} → Prop // CoversProperSinks core.val h bits})

noncomputable def allRootReturnChoicesListing (listing : FiniteListing V) (h : V) :
    FiniteListing (AllRootReturnChoices V h) :=
  sigmaListing (rootSourceCoreListing listing h) (fun core => sinkReturnBitsListing listing core.val h)

def rootRegionToChoices {h : V} (data : RootRegionData V h) : AllRootReturnChoices V h :=
  ⟨data.val.1, ⟨data.val.2, data.property⟩⟩

def rootChoicesToRegion {h : V} (data : AllRootReturnChoices V h) : RootRegionData V h :=
  ⟨(data.fst, data.snd.val), data.snd.property⟩

theorem root_choices_region_choices {h : V} (data : AllRootReturnChoices V h) :
    rootRegionToChoices (rootChoicesToRegion data) = data := by
  rcases data with ⟨core, bits, cover⟩
  rfl

theorem root_region_choices_region {h : V} (data : RootRegionData V h) :
    rootChoicesToRegion (rootRegionToChoices data) = data := by
  rcases data with ⟨⟨core, bits⟩, cover⟩
  rfl

/-- The manuscript's complete region-count formula, on actual graph
families and actual sink SCCs. The singleton seed is proved separately. -/
theorem root_region_count_formula (listing : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    StrongRootNumber listing.elements.length =
      ((rootSourceCoreListing listing h).elements.map (coreReturnWeight listing)).sum := by
  calc
    StrongRootNumber listing.elements.length = finiteCardinality ⟨strongRootedGraphListing listing h⟩ :=
      (strong_rooted_graph_count_by_size listing h).symm
    _ = finiteCardinality ⟨rootRegionDataListing listing h⟩ := root_region_data_count listing h
    _ = finiteCardinality ⟨allRootReturnChoicesListing listing h⟩ :=
      cardinality_bijection _ _ rootRegionToChoices rootChoicesToRegion
        root_region_choices_region root_choices_region_choices
    _ = ((rootSourceCoreListing listing h).elements.map
      (fun core => finiteCardinality ⟨sinkReturnBitsListing listing core.val h⟩)).sum :=
      cardinality_sigma (rootSourceCoreListing listing h)
        (fun core => ⟨sinkReturnBitsListing listing core.val h⟩) ⟨allRootReturnChoicesListing listing h⟩
    _ = _ := congrArg List.sum (List.map_congr_left (fun core _ => core_return_weight_count listing nontrivial core))

end ReducibleFlow.Formal

