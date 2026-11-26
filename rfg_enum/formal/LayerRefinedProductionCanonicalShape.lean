module
public import LayerRefinedProductionClassWeightedTotals

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def LayerRefinedProductionClassesPositive (classes : LayerRefinedProductionClasses) : Prop :=
  ∀ entry, entry ∈ classes → 0 < entry.snd

def LayerRefinedProductionClassesUnique (classes : LayerRefinedProductionClasses) : Prop :=
  classes.Pairwise (fun first second => first.fst ≠ second.fst)

theorem layer_refined_production_raw_canonical_unique (cap : Nat)
    (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesUnique (layerRefinedProductionRawCanonicalClasses cap classes) := by
  apply List.Pairwise.map _ _ (layerEscapeClassListing cap).nodup
  intro first second different same
  exact different (layer_refined_escape_tag_injective first second same)

theorem layer_refined_production_canonical_unique (cap : Nat)
    (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesUnique (layerRefinedProductionCanonicalClasses cap classes) :=
  (layer_refined_production_raw_canonical_unique cap classes).filter _

theorem layer_refined_production_drop_zero_positive (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesPositive (layerRefinedProductionDropZeroClasses classes) := by
  intro entry member
  have selected := (List.mem_filter.mp member).2
  by_cases zero : entry.snd = 0
  · simp [zero] at selected
  · omega

theorem layer_refined_production_canonical_positive (cap : Nat)
    (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesPositive (layerRefinedProductionCanonicalClasses cap classes) :=
  layer_refined_production_drop_zero_positive _

theorem layer_refined_production_positive_zero_total_empty
    (classes : LayerRefinedProductionClasses) (positive : LayerRefinedProductionClassesPositive classes)
    (zero : layerRefinedProductionClassTotal classes = 0) : classes = [] := by
  cases classes with
  | nil => rfl
  | cons head tail =>
    have nonzero := positive head List.mem_cons_self
    change head.snd + (tail.map Prod.snd).sum = 0 at zero
    omega

theorem layer_refined_production_canonical_empty (cap : Nat) :
    layerRefinedProductionCanonicalClasses cap [] = [] := by
  have counted := layer_refined_production_canonical_total cap [] (by
    intro entry member
    cases member)
  exact layer_refined_production_positive_zero_total_empty _
    (layer_refined_production_canonical_positive cap []) counted

theorem layer_refined_production_canonicalize_positive (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesPositive (layerRefinedProductionCanonicalizeClasses classes) :=
  layer_refined_production_canonical_positive _ classes

theorem layer_refined_production_canonicalize_unique (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesUnique (layerRefinedProductionCanonicalizeClasses classes) :=
  layer_refined_production_canonical_unique _ classes

end ReducibleFlow.Formal

