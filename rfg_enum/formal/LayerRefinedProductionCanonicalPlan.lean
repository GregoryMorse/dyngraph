module
public import LayerRefinedProductionCanonicalSourceWord
public import LayerPlainProductionCanonicalCones

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_refined_canonical_virtual_count_bound (cache : LayerRefinedProductionCacheData C) :
    layerRefinedCanonicalVirtualCount cache ≤ 1 := by
  unfold layerRefinedCanonicalVirtualCount
  split <;> omega

def layerRefinedCanonicalReturn (cache : LayerRefinedProductionCacheData C) :
    Option (LayerRefinedCanonicalSource cache) :=
  if present : cache.returnStatus = 1 ∨ cache.returnStatus = 2 then
    some (.inr (.inr (.inr ⟨0, by simp [layerRefinedCanonicalVirtualCount, present]⟩)))
  else none

theorem layer_refined_canonical_return_marker (cache : LayerRefinedProductionCacheData C)
    (source : LayerRefinedCanonicalSource cache) :
    layerRefinedCanonicalReturn cache = some source ↔
      (layerRefinedCanonicalSourceTag cache source).fst.snd = true := by
  cases source with
  | inl source =>
    by_cases present : cache.returnStatus = 1 ∨ cache.returnStatus = 2 <;>
      simp [layerRefinedCanonicalReturn, layerRefinedCanonicalSourceTag, present]
  | inr source =>
    cases source with
    | inl source =>
      by_cases present : cache.returnStatus = 1 ∨ cache.returnStatus = 2 <;>
        simp [layerRefinedCanonicalReturn, layerRefinedCanonicalSourceTag, present]
    | inr source =>
      cases source with
      | inl source =>
        by_cases present : cache.returnStatus = 1 ∨ cache.returnStatus = 2 <;>
          simp [layerRefinedCanonicalReturn, layerRefinedCanonicalSourceTag, present]
      | inr source =>
        by_cases present : cache.returnStatus = 1 ∨ cache.returnStatus = 2
        · have zero : source.val = 0 := by
            have bound := source.isLt
            simp only [layerRefinedCanonicalVirtualCount, if_pos present] at bound
            omega
          simp [layerRefinedCanonicalReturn, layerRefinedCanonicalSourceTag,
            layerRefinedCanonicalVirtualTag, present]
          apply Fin.ext
          exact zero.symm
        · have impossible := source.isLt
          simp only [layerRefinedCanonicalVirtualCount, if_neg present] at impossible
          omega

def layerRefinedCanonicalFreePosition (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : LayerRefinedCanonicalSource cache → Nat
  | .inl _ => layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache)
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => if cache.returnStatus = 1 then 0 else
      layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache)

theorem layer_refined_canonical_older_source_depth (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C)
    (source : LayerRefinedProductionClassSource cache.olderPhysical) :
    1 < layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) := by
  have positive : 0 < (layerRefinedProductionClassSourceListing cache.olderPhysical).elements.length :=
    List.length_pos_of_mem ((layerRefinedProductionClassSourceListing cache.olderPhysical).complete source)
  rw [layer_refined_production_class_source_count] at positive
  have nonfirst : layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache) ≠ true := by
    intro first
    have initial := (layer_plain_cache_first_check_iff cones (layerRefinedProductionCachePlain cache)).mp first
    have oldZero := initial.2.2.1
    have oldOne := initial.2.2.2.1
    change layerRefinedProductionPlainCounts cache.olderPhysical false = 0 at oldZero
    change layerRefinedProductionPlainCounts cache.olderPhysical true = 0 at oldOne
    have total := layer_refined_production_plain_counts_total cache.olderPhysical
    omega
  rw [layerPlainProductionCanonicalDepth, if_neg nonfirst]
  omega

theorem layer_refined_canonical_free_position_bounded (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) (source : LayerRefinedCanonicalSource cache) :
    layerRefinedCanonicalFreePosition cones cache source ≤
      layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) := by
  cases source with
  | inl source => exact Nat.le_refl _
  | inr source =>
    cases source with
    | inl source =>
      exact Nat.le_of_lt (layer_refined_canonical_older_source_depth cones cache source)
    | inr source =>
      cases source with
      | inl source => exact Nat.zero_le _
      | inr source =>
        simp only [layerRefinedCanonicalFreePosition]
        split <;> omega

/-- The reference prefix is built uniformly by counts, source words,
and bounded focus-DAG ranks. It is not selected from a graph family. -/
def layerRefinedCanonicalPlan [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache)) :
    LayerPrefixPlan C (LayerRefinedCanonicalSource cache) where
  focus := focus
  acyclic := acyclic
  position := Sum.elim
    (layerPlainProductionCanonicalConePosition cones focus (layerRefinedProductionCachePlain cache))
    (layerRefinedCanonicalFreePosition cones cache)
  depth := layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache)
  bounded := by
    intro node
    cases node with
    | inl cone => exact layer_plain_cache_canonical_cone_bounded cones focus acyclic _ cone
    | inr source => exact layer_refined_canonical_free_position_bounded cones cache source
  ret := layerRefinedCanonicalReturn cache
  focusEarlier := layer_plain_cache_canonical_cone_earlier cones focus acyclic _ valid

def layerRefinedCanonicalValues (cache : LayerRefinedProductionCacheData C) :
    LayerTrackedValues (LayerRefinedCanonicalSource cache) where
  direct := 0
  returnDirect := 0
  degree source := (layerRefinedCanonicalSourceTag cache source).snd.fst
  returnShots source := bitValue (layerRefinedCanonicalSourceTag cache source).snd.snd

theorem layer_refined_canonical_plan_focus [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache)) :
    (layerRefinedCanonicalPlan cones focus acyclic cache valid).focus = focus := rfl

end ReducibleFlow.Formal

