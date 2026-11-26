module
public import LayerPlainProductionInverseKeyLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

abbrev LayerPlainProductionLookup (focus : C → Option C) :=
  ∀ cache : LayerPlainProductionCacheData C, LayerPlainProductionCacheValid focus cache →
    (Nat × Nat × Bool) → Int

/-- Pure outgoing compiler with an arbitrary cache lookup continuation.
No future path or child output table is enumerated. -/
def layerPlainProductionClassLookupStep [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (continuation : LayerPlainProductionLookup focus)
    (key : Nat × Nat × Bool) : Int :=
  weightedTableObservation (layerPlainProductionBothCacheTable cache summary) (fun outcome =>
    let transition := layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome
    layerPlainProductionShiftLookup transition.snd key
      (continuation transition.fst
        (layer_plain_class_transition_valid focus cache valid chosen fresh pickedReturn legal summary outcome)))

/-- Executable checked-record branch with a numeric child callback. -/
def layerPlainProductionRecordLookupStep [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache)
    (continuation : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus cache record
  if layerPlainProductionCacheFirstCheck cones cache = true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key
      (continuation transition.fst
        (layer_plain_cache_next_valid focus cache valid chosen fresh (fun _ => 0) pickedReturn legal))
  else
    layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn (fun summary =>
      layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary continuation key)

/-- The entire record step executes only checked masks, bounded numeric
fresh counts, technology packets, class rows and inverse key lookups. -/
def layerPlainProductionLookupStep [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (continuation : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) : Int :=
  ((layerPlainProductionRecordListing cones focus cache).elements.map (fun record =>
    (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
      layerPlainProductionRecordLookupStep cones focus cache valid record continuation key)).sum

open Classical

theorem layer_plain_class_lookup_step_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary
      (fun child childValid leaf => layerPlainProductionCacheFutureSpec cones focus acyclic child childValid layers leaf) key =
      layerPlainProductionCacheClassContinuation cones focus acyclic cache valid
        chosen fresh pickedReturn legal layers summary key := by
  unfold layerPlainProductionClassLookupStep layerPlainProductionCacheClassContinuation weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  apply congrArg (fun value => entry.snd * value)
  exact (layer_plain_cache_shifted_inverse_lookup cones focus acyclic
    (layerPlainProductionClassTransition cache chosen fresh pickedReturn summary entry.fst).fst
    (layer_plain_class_transition_valid focus cache valid chosen fresh pickedReturn legal summary entry.fst)
    layers (layerPlainProductionClassTransition cache chosen fresh pickedReturn summary entry.fst).snd key).symm

theorem layer_plain_record_lookup_step_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache) (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionRecordLookupStep cones focus cache valid record
      (fun child childValid leaf => layerPlainProductionCacheFutureSpec cones focus acyclic child childValid layers leaf) key =
      layerPlainProductionCacheRecordSpec cones focus acyclic cache valid record layers key := by
  dsimp only [layerPlainProductionRecordLookupStep, layerPlainProductionCacheRecordSpec]
  split
  next first =>
    exact (layer_plain_cache_shifted_inverse_lookup cones focus acyclic
      (layerPlainProductionInitialTransition cones cache record.val.fst.fst record.val.snd.val record.val.fst.snd).fst
      (layer_plain_cache_next_valid focus cache valid record.val.fst.fst record.val.snd.val (fun _ => 0)
        record.val.fst.snd (layer_plain_cache_record_legal cones focus cache record))
      layers (layerPlainProductionInitialTransition cones cache record.val.fst.fst
        record.val.snd.val record.val.fst.snd).snd key).symm
  next later =>
    apply layer_plain_cache_incoming_congr
    intro summary
    exact layer_plain_class_lookup_step_spec cones focus acyclic cache valid
      record.val.fst.fst record.val.snd.val record.val.fst.snd
      (layer_plain_cache_record_legal cones focus cache record) summary layers key

theorem layer_plain_lookup_step_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionLookupStep cones focus cache valid
      (fun child childValid leaf => layerPlainProductionCacheFutureSpec cones focus acyclic child childValid layers leaf) key =
      layerPlainProductionCacheFutureSpec cones focus acyclic cache valid (layers + 1) key := by
  refine Eq.trans ?_ (layer_plain_cache_future_numeric_record_successor cones focus acyclic cache valid layers key).symm
  unfold layerPlainProductionLookupStep layerPlainProductionCacheRecordsSpec
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  exact congrArg (fun value => (Binomial cache.unplacedPhysical record.val.snd.val : Int) * value)
    (layer_plain_record_lookup_step_spec cones focus acyclic cache valid record layers key)

theorem layer_plain_lookup_step_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (first second : LayerPlainProductionLookup focus)
    (same : ∀ child childValid leaf, first child childValid leaf = second child childValid leaf)
    (key : Nat × Nat × Bool) :
    layerPlainProductionLookupStep cones focus cache valid first key =
      layerPlainProductionLookupStep cones focus cache valid second key := by
  have callbacks : first = second := funext (fun child => funext (fun childValid => funext (same child childValid)))
  rw [callbacks]

end ReducibleFlow.Formal


