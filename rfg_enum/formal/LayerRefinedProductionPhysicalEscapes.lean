module
public import LayerRefinedProductionActualEscapes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {F : Type u}

open Classical

abbrev LayerRefinedProductionPhysicalSource (ret : Option F) := {source : F // ret ≠ some source}

noncomputable def layerRefinedProductionPhysicalSourceListing (frees : FiniteListing F) (ret : Option F) :
    FiniteListing (LayerRefinedProductionPhysicalSource ret) := subtypeListing frees _

def layerRefinedProductionPhysicalValues (ret : Option F) (value : LayerTrackedValues F) :
    LayerTrackedValues (LayerRefinedProductionPhysicalSource ret) where
  direct := value.direct
  returnDirect := value.returnDirect
  degree source := value.degree source.val
  returnShots source := value.returnShots source.val

noncomputable def layerRefinedProductionPhysicalEscapeHistogram (frees : FiniteListing F)
    (ret : Option F) (value : LayerTrackedValues F) (escape : LayerTrackedEscapeBits value) :
    (Nat × Bool) → Nat := fun output => selectionSize frees.elements
      (fun source => ret ≠ some source ∧ layerTrackedFreeKey value escape source = output)

/-- The virtual return has zero non-return degree and zero self-shot.
Its own exit is forced; it is excluded from every physical class. -/
noncomputable def layerRefinedProductionPhysicalEscapeLabels (ret : Option F) (value : LayerTrackedValues F)
    (virtualZero : ∀ source, ret = some source → value.degree source = 0 ∧ value.returnShots source = 0) :
    LabelIso (LayerTrackedEscapeBits value) (LayerTrackedEscapeBits (layerRefinedProductionPhysicalValues ret value)) where
  forward escape := ⟨fun source => escape.val source.val, fun source zero => escape.property source.val zero⟩
  backward escape := ⟨fun source => if physical : ret ≠ some source then escape.val ⟨source, physical⟩ else true, by
    intro source zero
    by_cases physical : ret ≠ some source
    · simp only [dif_pos physical]
      exact escape.property ⟨source, physical⟩ zero
    · simp only [dif_neg physical]⟩
  left_inverse escape := by
    apply Subtype.ext
    funext source
    by_cases physical : ret ≠ some source
    · simp only [dif_pos physical]
    · have marked : ret = some source := Classical.byContradiction physical
      have forced := escape.property source (virtualZero source marked).1
      simp only [dif_neg physical, forced]
  right_inverse escape := by
    apply Subtype.ext
    funext source
    simp only [dif_pos source.property]

theorem layer_refined_production_physical_escape_histogram (frees : FiniteListing F)
    (ret : Option F) (value : LayerTrackedValues F)
    (virtualZero : ∀ source, ret = some source → value.degree source = 0 ∧ value.returnShots source = 0)
    (escape : LayerTrackedEscapeBits value) :
    layerRefinedProductionPhysicalEscapeHistogram frees ret value escape =
      layerTrackedRefinedHistogram (layerRefinedProductionPhysicalSourceListing frees ret)
        (layerRefinedProductionPhysicalValues ret value)
        ((layerRefinedProductionPhysicalEscapeLabels ret value virtualZero).forward escape) := by
  funext output
  have counted := contained_selection_size frees
    (S := fun source => ret ≠ some source)
    (P := fun source => ret ≠ some source ∧ layerTrackedFreeKey value escape source = output)
    (fun _ hit => hit.1)
  have tests : subsetRestriction (fun source => ret ≠ some source)
      (fun source => ret ≠ some source ∧ layerTrackedFreeKey value escape source = output) =
      (fun source : LayerRefinedProductionPhysicalSource ret => layerTrackedFreeKey
        (layerRefinedProductionPhysicalValues ret value)
        ((layerRefinedProductionPhysicalEscapeLabels ret value virtualZero).forward escape) source = output) := by
    funext source
    apply propext
    exact ⟨fun hit => hit.2, fun hit => ⟨source.property, hit⟩⟩
  rw [tests] at counted
  exact counted.symm

theorem layer_refined_production_virtual_return_escape_key (ret : Option F) (value : LayerTrackedValues F)
    (virtualZero : ∀ source, ret = some source → value.degree source = 0 ∧ value.returnShots source = 0)
    (escape : LayerTrackedEscapeBits value) (source : F) (marked : ret = some source) :
    layerTrackedFreeKey value escape source = (1, false) := by
  obtain ⟨degreeZero, shotZero⟩ := virtualZero source marked
  have forced := escape.property source degreeZero
  simp [layerTrackedFreeKey, degreeZero, shotZero, forced, bitValue]

theorem layer_refined_production_full_physical_escape_histogram (frees : FiniteListing F)
    (ret : Option F) (value : LayerTrackedValues F)
    (virtualZero : ∀ source, ret = some source → value.degree source = 0 ∧ value.returnShots source = 0)
    (escape : LayerTrackedEscapeBits value) :
    layerTrackedRefinedHistogram frees value escape =
      (fun output => layerRefinedProductionPhysicalEscapeHistogram frees ret value escape output +
        levelReturnHistogram ret output) := by
  funext output
  cases ret with
  | none => simp [layerTrackedRefinedHistogram, layerRefinedProductionPhysicalEscapeHistogram, levelReturnHistogram]
  | some source =>
    have split := selection_size_test_partition frees.elements
      (fun f => layerTrackedFreeKey value escape f = output) (fun f => f = source)
    have returned := selection_size_at_point frees source (fun f => layerTrackedFreeKey value escape f = output)
    rw [layer_refined_production_virtual_return_escape_key (some source) value virtualZero escape source rfl,
      bit_value_decide] at returned
    have physical : (fun f => ¬ f = source ∧ layerTrackedFreeKey value escape f = output) =
        (fun f => some source ≠ some f ∧ layerTrackedFreeKey value escape f = output) := by
      funext f
      simp only [Option.some.injEq, ne_eq]
      exact propext (and_congr (not_congr eq_comm) Iff.rfl)
    rw [physical, returned] at split
    by_cases same : output = (1, false) <;>
      simpa [layerTrackedRefinedHistogram, layerRefinedProductionPhysicalEscapeHistogram,
        levelReturnHistogram, same, Ne.symm] using split

theorem layer_refined_production_physical_escape_dictionary_sum (frees : FiniteListing F)
    (ret : Option F) (value : LayerTrackedValues F)
    (virtualZero : ∀ source, ret = some source → value.degree source = 0 ∧ value.returnShots source = 0)
    (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts (layerRefinedProductionPhysicalSourceListing frees ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues ret value)) classes)
    (cap : Nat) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
      observe (layerRefinedProductionPhysicalEscapeHistogram frees ret value escape))).sum =
    weightedTableObservation (layerRefinedProductionEscapeDictionary cap classes)
      (fun output => observe (layerRefinedProductionClassHistogram output)) := by
  have reindexed := weighted_sum_relabel_integer (layerTrackedEscapeListing frees value)
    (layerTrackedEscapeListing (layerRefinedProductionPhysicalSourceListing frees ret)
      (layerRefinedProductionPhysicalValues ret value))
    (layerRefinedProductionPhysicalEscapeLabels ret value virtualZero)
    (fun escape => observe (layerRefinedProductionPhysicalEscapeHistogram frees ret value escape))
    (fun escape => observe (layerTrackedRefinedHistogram (layerRefinedProductionPhysicalSourceListing frees ret)
      (layerRefinedProductionPhysicalValues ret value) escape))
    (fun escape => congrArg observe
      (layer_refined_production_physical_escape_histogram frees ret value virtualZero escape))
  exact reindexed.trans (layer_refined_production_tracked_escape_dictionary_sum
    (layerRefinedProductionPhysicalSourceListing frees ret) (layerRefinedProductionPhysicalValues ret value)
    classes counts cap bounded observe)

/-- The same compiled physical dictionary gives the full source
histogram after adding the one forced virtual-return entry. -/
theorem layer_refined_production_full_escape_dictionary_sum (frees : FiniteListing F)
    (ret : Option F) (value : LayerTrackedValues F)
    (virtualZero : ∀ source, ret = some source → value.degree source = 0 ∧ value.returnShots source = 0)
    (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts (layerRefinedProductionPhysicalSourceListing frees ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues ret value)) classes)
    (cap : Nat) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
      observe (layerTrackedRefinedHistogram frees value escape))).sum =
    weightedTableObservation (layerRefinedProductionEscapeDictionary cap classes)
      (fun output => observe (fun tag => layerRefinedProductionClassHistogram output tag +
        levelReturnHistogram ret tag)) := by
  have corrected := congrArg List.sum (List.map_congr_left
    (l := (layerTrackedEscapeListing frees value).elements) (fun escape _ => congrArg observe
      (layer_refined_production_full_physical_escape_histogram frees ret value virtualZero escape)))
  exact corrected.trans (layer_refined_production_physical_escape_dictionary_sum frees ret value virtualZero
    classes counts cap bounded (fun histogram => observe (fun tag => histogram tag + levelReturnHistogram ret tag)))

end ReducibleFlow.Formal

