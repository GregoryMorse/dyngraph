module
public import ScalarDenseClassSums
public import PlainTransferPackages

/-! Scalar form of the plain numerical engine for the full recursive level
producer. Finite populations replace enumeration factories and compacted
key dictionaries, without changing any record, row or arithmetic weight. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

abbrev ScalarPlainLookup (C : Type u) := LayerPlainProductionCacheData C → (Nat×Nat×Bool) → Int

theorem scalar_both_rows_finite (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) :
    Finite (LayerPlainProductionBothRows previous older previousTargets olderTargets previousReturn olderReturn) := by
  infer_instance

/-- Complete previous/older four-cell sums and their full merged output key. -/
def scalarBothMass {C : Type u} (cache : LayerPlainProductionCacheData C) (summary : LayerPlainRegimeSummary)
    (observe : LayerPlainProductionClassKey → Int) : Int :=
  scalarDenseBothMass cache summary observe

theorem scalar_both_mass_native {C : Type u} (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (observe : LayerPlainProductionClassKey → Int) :
    scalarBothMass cache summary observe=weightedTableObservation (layerPlainProductionBothCacheTable cache summary) observe :=
  scalar_dense_both_native cache summary observe

def scalarClassStep {C : Type u} (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  scalarBothMass cache summary (fun outcome =>
    let transition := layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome
    layerPlainProductionShiftLookup transition.snd key (lookup transition.fst))

theorem scalar_class_step_native {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    chosen fresh pickedReturn legal summary (lookup : ScalarPlainLookup C) key :
    scalarClassStep cache chosen fresh pickedReturn summary lookup key=
      layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary
        (fun child _ leaf => lookup child leaf) key := by
  unfold scalarClassStep layerPlainProductionClassLookupStep
  rw [scalar_both_mass_native]

def scalarRecordStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRecord cones focus cache) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones cache=true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key (lookup transition.fst)
  else refinedIncomingMass cones focus cache chosen fresh pickedReturn (fun summary =>
    scalarClassStep cache chosen fresh pickedReturn summary lookup key)

theorem scalar_record_step_native {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    record (lookup : ScalarPlainLookup C) key : scalarRecordStep cones focus cache record lookup key=
      layerPlainProductionRecordLookupStep cones focus cache valid record (fun child _ leaf => lookup child leaf) key := by
  simp only [scalarRecordStep,layerPlainProductionRecordLookupStep,
    refined_incoming_mass_native]
  split
  · rfl
  · apply congrArg (layerPlainProductionCacheIncoming cones focus cache record.val.fst.fst record.val.snd.val record.val.fst.snd)
    funext summary
    exact scalar_class_step_native cones focus cache valid _ _ _
      (layer_plain_cache_record_legal cones focus cache record) summary lookup key

theorem scalar_records_finite {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) : Finite (LayerPlainProductionRecord cones focus cache) := by
  let listing := layerPlainProductionRecordListing cones focus cache
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Every legal record once, with the exact fresh-label binomial and fed
shortcut. Only closed numeric transitions are called. -/
def scalarCheckedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  letI := scalar_records_finite cones focus cache
  populationSum (fun record : LayerPlainProductionRecord cones focus cache =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val=true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
        scalarRecordStep cones focus cache record lookup key else 0)

theorem scalar_checked_step_native {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : ScalarPlainLookup C) key : scalarCheckedStep cones focus cache lookup key=
      plainCheckedStep cones focus cache valid (fun child _ leaf => lookup child leaf) key := by
  letI := scalar_records_finite cones focus cache
  unfold scalarCheckedStep plainCheckedStep
  rw [listing_sum (layerPlainProductionRecordListing cones focus cache)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  rw [scalar_record_step_native cones focus cache valid record lookup key,plain_record_native]

def scalarPlainFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (fuel : Nat) : ScalarPlainLookup C :=
  Nat.rec (fun cache key => layerPlainProductionZeroLookup cones cache key)
    (fun _ prior cache key => layerPlainProductionZeroLookup cones cache key +
      scalarCheckedStep cones focus cache prior key) fuel

def scalarPlainValue {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (key : Nat×Nat×Bool) : Int :=
  scalarPlainFuel cones focus (layerPlainProductionCacheRemaining cones cache) cache key

theorem scalar_plain_fuel_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (fuel : Nat) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) key :
    scalarPlainFuel cones focus fuel cache key=plainTransferFuel cones focus fuel cache valid key := by
  induction fuel generalizing cache key with
  | zero => rfl
  | succ fuel ih =>
    change layerPlainProductionZeroLookup cones cache key +
      scalarCheckedStep cones focus cache (scalarPlainFuel cones focus fuel) key=
        layerPlainProductionZeroLookup cones cache key +
          plainCheckedStep cones focus cache valid (plainTransferFuel cones focus fuel) key
    rw [scalar_checked_step_native cones focus cache valid]
    have callbacks : (fun child (_ : LayerPlainProductionCacheValid focus child) leaf =>
        scalarPlainFuel cones focus fuel child leaf)=plainTransferFuel cones focus fuel := by
      funext child childValid leaf
      exact ih child childValid leaf
    rw [callbacks]

theorem scalar_plain_value_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) key :
    scalarPlainValue cones focus cache key=plainTransferValue cones focus cache valid key :=
  scalar_plain_fuel_native cones focus (layerPlainProductionCacheRemaining cones cache) cache valid key

end ReducibleFlow.Statement
