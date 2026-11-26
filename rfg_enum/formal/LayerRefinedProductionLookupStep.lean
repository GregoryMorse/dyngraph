module
public import LayerRefinedProductionRecurrenceCompiler
public import LayerPlainProductionInverseKeyLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

abbrev LayerRefinedProductionLookup (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) :=
  ∀ cache : LayerRefinedProductionCacheData C,
    LayerRefinedProductionCacheValid cones focus ownerWidth cache →
      (Nat × Nat × Bool) → ((Nat × Bool) → Nat) → Int

/-- The joint offset is read by exact inverse keys. Boolean OR has
two preimages when both old and new return-direct flags can contribute. -/
def layerRefinedProductionChildLookup (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (continuation : LayerRefinedProductionLookup cones focus ownerWidth)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (child : LayerRefinedProductionDescendingChild cones focus ownerWidth cache) : Int :=
  layerPlainProductionShiftLookup child.val.snd key
    (fun leaf => continuation child.val.fst child.property.1 leaf histogram)

/-- Executable complete refined record step with arbitrary numerical
child lookups; it enumerates no semantic future or literal source row. -/
def layerRefinedProductionLookupStep [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (continuation : LayerRefinedProductionLookup cones focus ownerWidth)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  weightedTableObservation (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid)
    (layerRefinedProductionChildLookup cones focus ownerWidth cache continuation key histogram)

theorem layer_refined_production_relative_child_inverse_lookup [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (data : LayerRefinedProductionCacheData C × (Nat × Nat × Bool))
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionRelativeChildDataLookup cones focus acyclic ownerWidth layers key histogram data =
      layerPlainProductionShiftLookup data.snd key
        (fun leaf => weightedTableLookup
          (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth data.fst layers histogram) leaf) := by
  unfold layerRefinedProductionRelativeChildDataLookup
  rw [weighted_table_compact_pushforward_compact_lookup, weighted_table_compact_lookup,
    layer_plain_table_shift_lookup]

/-- The executable lookup step is the exact all-histogram successor
of the original cache specification, without shift-injectivity premises. -/
theorem layer_refined_production_lookup_step_spec [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionLookupStep cones focus ownerWidth cache valid
      (fun child _ leaf full => weightedTableLookup
        (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth child layers full) leaf)
      key histogram =
    weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache (layers + 1) histogram) key := by
  rw [layer_refined_production_cache_relative_successor cones focus acyclic ownerWidth cache valid
    layers key histogram]
  unfold layerRefinedProductionLookupStep
  apply weighted_table_observation_congr
  intro child
  exact (layer_refined_production_relative_child_inverse_lookup cones focus acyclic ownerWidth
    child.val layers key histogram).symm

/-- Only strictly smaller cache callbacks can affect a compiled step.
This locality is the obligation needed by the well-founded evaluator. -/
theorem layer_refined_production_lookup_step_smaller_congr [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first second : LayerRefinedProductionLookup cones focus ownerWidth)
    (same : ∀ child (childValid : LayerRefinedProductionCacheValid cones focus ownerWidth child),
      layerRefinedProductionCacheRemaining cones child < layerRefinedProductionCacheRemaining cones cache →
        ∀ leaf histogram, first child childValid leaf histogram = second child childValid leaf histogram)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionLookupStep cones focus ownerWidth cache valid first key histogram =
      layerRefinedProductionLookupStep cones focus ownerWidth cache valid second key histogram := by
  unfold layerRefinedProductionLookupStep layerRefinedProductionChildLookup
  apply weighted_table_observation_congr
  intro child
  apply layer_plain_shift_lookup_congr
  intro leaf
  exact same child.val.fst child.property.1 child.property.2 leaf histogram

end ReducibleFlow.Formal

