module
public import OptionalQuotientFibers
public import WeightedTagBits

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def fixedOptionalEdgeSlot {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (optional : FixedOptionalQuotient owners allowed quotient) (edge : DirectedEdge optional.val.val) :
    {arc : OptionalQuotientSlot owners allowed quotient // optional.val.val arc.val.1 arc.val.2.val} := by
  classical
  let target : ForestRoot forest := ⟨edge.val.2, (optional.val.property _ _ edge.property).1⟩
  have supported : vertexForestRoot owners edge.val.1 = target ∨
      quotient (vertexForestRoot owners edge.val.1) target := by
    by_cases same : vertexForestRoot owners edge.val.1 = target
    · exact Or.inl same
    · apply Or.inr
      have crossing : ForestRootGraph optional.val.val owners (vertexForestRoot owners edge.val.1) target :=
        ⟨same, edge.val.1, rfl, edge.property⟩
      exact (Iff.of_eq (congrFun (congrFun optional.property.2 _) _)).mp crossing
  exact ⟨⟨(edge.val.1, target), optional.property.1 _ _ edge.property,
    (optional.val.property _ _ edge.property).2, supported⟩, edge.property⟩

def fixedOptionalSlotEdge {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (optional : FixedOptionalQuotient owners allowed quotient)
    (arc : {arc : OptionalQuotientSlot owners allowed quotient // optional.val.val arc.val.1 arc.val.2.val}) :
    DirectedEdge optional.val.val := ⟨(arc.val.val.1, arc.val.val.2.val), arc.property⟩

theorem optional_edge_slot_edge {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (optional : FixedOptionalQuotient owners allowed quotient) (edge : DirectedEdge optional.val.val) :
    fixedOptionalSlotEdge optional (fixedOptionalEdgeSlot optional edge) = edge := rfl

theorem optional_slot_edge_slot {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (optional : FixedOptionalQuotient owners allowed quotient)
    (arc : {arc : OptionalQuotientSlot owners allowed quotient // optional.val.val arc.val.1 arc.val.2.val}) :
    fixedOptionalEdgeSlot optional (fixedOptionalSlotEdge optional arc) = arc := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext; rfl

def optionalEdgeSlotLabels {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (optional : FixedOptionalQuotient owners allowed quotient) :
    LabelIso (DirectedEdge optional.val.val)
      {arc : OptionalQuotientSlot owners allowed quotient // optional.val.val arc.val.1 arc.val.2.val} :=
  ⟨fixedOptionalEdgeSlot optional, fixedOptionalSlotEdge optional,
    optional_edge_slot_edge optional, optional_slot_edge_slot optional⟩

theorem fixed_optional_slot_weight (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} {owners : ForestOwners forest}
    {allowed : V → Prop} {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (optional : FixedOptionalQuotient owners allowed quotient) :
    graphMassWeight vertices capacity optional.val.val =
      selectedSourceWeight (optionalQuotientSlotListing vertices owners allowed quotient).elements
        (fun arc => capacity arc.val.1) (fixedOptionalSplit optional).val := by
  classical
  rw [graph_mass_weight_edges]
  let slots := optionalQuotientSlotListing vertices owners allowed quotient
  have transported := weighted_product_relabel (edgeListing vertices optional.val.val)
    (subtypeListing slots (fun arc => optional.val.val arc.val.1 arc.val.2.val))
    (optionalEdgeSlotLabels optional) (fun edge => capacity edge.val.1)
    (fun arc => capacity arc.val.val.1) (fun _ => rfl)
  change graphEdgeWeight vertices capacity optional.val.val = _ at transported
  exact transported.trans (weighted_subtype_product slots
    (fun arc => optional.val.val arc.val.1 arc.val.2.val) (fun arc => capacity arc.val.1))

noncomputable def optionalQuotientClasses (vertices : FiniteListing V)
    {selected : V → Prop} (forest : ParentForest V selected) :
    FiniteListing (ForestRoot forest × ForestRoot forest) :=
  productListing (subtypeListing vertices (fun v => ¬ selected v))
    (subtypeListing vertices (fun v => ¬ selected v))

/-- Actual fixed-quotient optional graphs split into independent
arc fibers. The own-root diagonal is free; prescribed quotient edges
must have at least one original arc. -/
theorem fixed_optional_quotient_mass (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop)
    [DecidableRel quotient] (loopless : Loopless quotient) :
    ((fixedOptionalQuotientListing vertices owners allowed quotient).elements.map
      (fun optional => graphMassWeight vertices capacity optional.val.val)).sum =
      ((optionalQuotientClasses vertices forest).elements.map (fun pair =>
        let fiber := tagFiberListing (optionalQuotientSlotListing vertices owners allowed quotient)
          optionalQuotientTag pair
        if quotient pair.1 pair.2 then (fiber.elements.map (fun arc => 1 + capacity arc.val.val.1)).prod - 1
        else (fiber.elements.map (fun arc => 1 + capacity arc.val.val.1)).prod)).prod := by
  classical
  let slots := optionalQuotientSlotListing vertices owners allowed quotient
  let classes := optionalQuotientClasses vertices forest
  have transported := weighted_sum_relabel (fixedOptionalQuotientListing vertices owners allowed quotient)
    (coverTagBitsListing slots optionalQuotientTag (fun pair => quotient pair.1 pair.2))
    (optionalQuotientLabels owners allowed quotient loopless)
    (fun optional => graphMassWeight vertices capacity optional.val.val)
    (fun bits => selectedSourceWeight slots.elements (fun arc => capacity arc.val.1) bits.val)
    (fun optional => fixed_optional_slot_weight vertices capacity optional)
  rw [transported, cover_tag_bit_capacity_sum slots classes]

abbrev QuotientArcSources {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop)
    (quotient : ForestRoot forest → ForestRoot forest → Prop)
    (pair : ForestRoot forest × ForestRoot forest) :=
  {a : V // allowed a ∧ owners.owner a = pair.1.val ∧ a ≠ pair.2.val ∧
    (pair.1 = pair.2 ∨ quotient pair.1 pair.2)}

noncomputable def quotientArcSourceListing (vertices : FiniteListing V)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop)
    (pair : ForestRoot forest × ForestRoot forest) :
    FiniteListing (QuotientArcSources owners allowed quotient pair) := subtypeListing vertices _

def quotientFiberSource {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop} {pair : ForestRoot forest × ForestRoot forest}
    (arc : TagFiber (@optionalQuotientTag V selected forest owners allowed quotient) pair) :
    QuotientArcSources owners allowed quotient pair := by
  have sourceLabel := congrArg Prod.fst arc.property
  have targetLabel := congrArg Prod.snd arc.property
  refine ⟨arc.val.val.1, arc.val.property.1, congrArg Subtype.val sourceLabel, ?_, ?_⟩
  · exact targetLabel ▸ arc.val.property.2.1
  · exact sourceLabel ▸ targetLabel ▸ arc.val.property.2.2

def quotientSourceFiber {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop} {pair : ForestRoot forest × ForestRoot forest}
    (source : QuotientArcSources owners allowed quotient pair) :
    TagFiber (@optionalQuotientTag V selected forest owners allowed quotient) pair := by
  have sourceLabel : vertexForestRoot owners source.val = pair.1 := Subtype.ext source.property.2.1
  let arc : OptionalQuotientSlot owners allowed quotient :=
    ⟨(source.val, pair.2), source.property.1, source.property.2.2.1,
      sourceLabel.symm ▸ source.property.2.2.2⟩
  exact ⟨arc, Prod.ext sourceLabel rfl⟩

theorem quotient_source_fiber_source {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop} {pair : ForestRoot forest × ForestRoot forest}
    (source : QuotientArcSources owners allowed quotient pair) :
    quotientFiberSource (quotientSourceFiber source) = source := rfl

theorem quotient_fiber_source_fiber {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop} {pair : ForestRoot forest × ForestRoot forest}
    (arc : TagFiber (@optionalQuotientTag V selected forest owners allowed quotient) pair) :
    quotientSourceFiber (quotientFiberSource arc) = arc := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext rfl (congrArg Prod.snd arc.property).symm

def quotientFiberSourceLabels {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop)
    (quotient : ForestRoot forest → ForestRoot forest → Prop) (pair : ForestRoot forest × ForestRoot forest) :
    LabelIso (TagFiber (@optionalQuotientTag V selected forest owners allowed quotient) pair)
      (QuotientArcSources owners allowed quotient pair) :=
  ⟨quotientFiberSource, quotientSourceFiber, quotient_fiber_source_fiber, quotient_source_fiber_source⟩

theorem quotient_fiber_capacity_sources (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop)
    (pair : ForestRoot forest × ForestRoot forest) :
    ((tagFiberListing (optionalQuotientSlotListing vertices owners allowed quotient)
      optionalQuotientTag pair).elements.map (fun arc => 1 + capacity arc.val.val.1)).prod =
      ((quotientArcSourceListing vertices owners allowed quotient pair).elements.map
        (fun source => 1 + capacity source.val)).prod :=
  weighted_product_relabel _ _ (quotientFiberSourceLabels owners allowed quotient pair)
    _ _ (fun _ => rfl)

theorem fixed_optional_quotient_mass_sources (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop)
    [DecidableRel quotient] (loopless : Loopless quotient) :
    ((fixedOptionalQuotientListing vertices owners allowed quotient).elements.map
      (fun optional => graphMassWeight vertices capacity optional.val.val)).sum =
      ((optionalQuotientClasses vertices forest).elements.map (fun pair =>
        let product := ((quotientArcSourceListing vertices owners allowed quotient pair).elements.map
          (fun source => 1 + capacity source.val)).prod
        if quotient pair.1 pair.2 then product - 1 else product)).prod := by
  rw [fixed_optional_quotient_mass vertices capacity owners allowed quotient loopless]
  apply congrArg List.prod
  apply List.map_congr_left
  intro pair _
  dsimp only
  by_cases edge : quotient pair.1 pair.2
  · simp only [if_pos edge]
    exact congrArg (fun n => n - 1) (quotient_fiber_capacity_sources vertices capacity owners allowed quotient pair)
  · simp only [if_neg edge]
    exact quotient_fiber_capacity_sources vertices capacity owners allowed quotient pair

theorem fixed_optional_mass_power_sources (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop)
    [DecidableRel quotient] (loopless : Loopless quotient) :
    ((fixedOptionalQuotientListing vertices owners allowed quotient).elements.map
      (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum =
      ((optionalQuotientClasses vertices forest).elements.map (fun pair =>
        let total := ((quotientArcSourceListing vertices owners allowed quotient pair).elements.map
          (fun source => mass source.val)).sum
        if quotient pair.1 pair.2 then 2 ^ total - 1 else 2 ^ total)).prod := by
  rw [fixed_optional_quotient_mass_sources vertices (fun v => 2 ^ mass v - 1) owners allowed quotient loopless]
  apply congrArg List.prod
  apply List.map_congr_left
  intro pair _
  rw [mass_source_capacity_product]

end ReducibleFlow.Formal

