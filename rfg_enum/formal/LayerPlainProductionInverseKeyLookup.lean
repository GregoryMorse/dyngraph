module
public import LayerPlainProductionNumericRecordSuccessor

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Exact inverse lookup for an additive direct/indegree shift and
Boolean OR. The OR coordinate has zero, one or two preimages. -/
def layerPlainProductionShiftLookup (offset key : Nat × Nat × Bool)
    (lookup : (Nat × Nat × Bool) → Int) : Int :=
  if offset.fst ≤ key.fst ∧ offset.snd.fst ≤ key.snd.fst then
    let direct := key.fst - offset.fst
    let indegree := key.snd.fst - offset.snd.fst
    if offset.snd.snd then
      if key.snd.snd then lookup (direct, indegree, false) + lookup (direct, indegree, true) else 0
    else lookup (direct, indegree, key.snd.snd)
  else 0

theorem layer_plain_shift_lookup_zero (offset key : Nat × Nat × Bool) :
    layerPlainProductionShiftLookup offset key (fun _ => 0) = 0 := by
  unfold layerPlainProductionShiftLookup
  split
  · cases offset.snd.snd <;> cases key.snd.snd <;> rfl
  · rfl

theorem layer_plain_shift_lookup_add (offset key : Nat × Nat × Bool)
    (first second : (Nat × Nat × Bool) → Int) :
    layerPlainProductionShiftLookup offset key (fun leaf => first leaf + second leaf) =
      layerPlainProductionShiftLookup offset key first + layerPlainProductionShiftLookup offset key second := by
  by_cases bounds : offset.fst ≤ key.fst ∧ offset.snd.fst ≤ key.snd.fst
  · cases own : offset.snd.snd <;> cases goal : key.snd.snd <;>
      simp [layerPlainProductionShiftLookup, bounds, own, goal] <;> omega
  · simp [layerPlainProductionShiftLookup, bounds]

theorem layer_plain_shift_lookup_congr (offset key : Nat × Nat × Bool)
    (first second : (Nat × Nat × Bool) → Int) (same : ∀ leaf, first leaf = second leaf) :
    layerPlainProductionShiftLookup offset key first = layerPlainProductionShiftLookup offset key second := by
  rw [funext same]

/-- A single table entry contributes once to every exact shifted key;
the two Boolean preimages are disjoint, including negative weights. -/
theorem layer_plain_shift_lookup_entry (offset source key : Nat × Nat × Bool) (weight : Int) :
    (if layerPlainKeyShift offset source = key then weight else 0) =
      layerPlainProductionShiftLookup offset key (fun leaf => if source = leaf then weight else 0) := by
  rcases offset with ⟨od, oi, ob⟩
  rcases source with ⟨sd, si, sb⟩
  rcases key with ⟨kd, ki, kb⟩
  by_cases bounds : od ≤ kd ∧ oi ≤ ki
  · have direct : od + sd = kd ↔ sd = kd - od := by omega
    have indegree : oi + si = ki ↔ si = ki - oi := by omega
    cases ob <;> cases sb <;> cases kb <;>
      simp [layerPlainProductionShiftLookup, layerPlainKeyShift, bounds, direct, indegree]
  · have nohit : layerPlainKeyShift (od, oi, ob) (sd, si, sb) ≠ (kd, ki, kb) := by
      intro equal
      have direct := congrArg (fun entry : Nat × Nat × Bool => entry.fst) equal
      have indegree := congrArg (fun entry : Nat × Nat × Bool => entry.snd.fst) equal
      dsimp only [layerPlainKeyShift] at direct indegree
      omega
    rw [if_neg nohit]
    simp [layerPlainProductionShiftLookup, bounds]

theorem layer_plain_lookup_cons (entry : (Nat × Nat × Bool) × Int)
    (table : FiniteWeightedTable (Nat × Nat × Bool)) (key : Nat × Nat × Bool) :
    weightedTableLookup (entry :: table) key =
      (if entry.fst = key then entry.snd else 0) + weightedTableLookup table key := by
  by_cases same : entry.fst = key <;>
    simp [weightedTableLookup, weightedTableObservation, same]

/-- Full table shift lookup without table materialization. It holds for
arbitrary signed tables, duplicate keys and zero entries. -/
theorem layer_plain_table_shift_lookup (table : FiniteWeightedTable (Nat × Nat × Bool))
    (offset key : Nat × Nat × Bool) :
    weightedTableLookup (weightedTablePushforward (layerPlainKeyShift offset) table) key =
      layerPlainProductionShiftLookup offset key (fun leaf => weightedTableLookup table leaf) := by
  induction table with
  | nil =>
    exact (layer_plain_shift_lookup_zero offset key).symm
  | cons entry rest ih =>
    change weightedTableLookup ((layerPlainKeyShift offset entry.fst, entry.snd) ::
      weightedTablePushforward (layerPlainKeyShift offset) rest) key = _
    rw [layer_plain_lookup_cons]
    change (if layerPlainKeyShift offset entry.fst = key then entry.snd else 0) +
      weightedTableLookup (weightedTablePushforward (layerPlainKeyShift offset) rest) key = _
    rw [layer_plain_shift_lookup_entry, ih]
    refine (layer_plain_shift_lookup_add offset key
      (fun leaf => if entry.fst = leaf then entry.snd else 0)
      (fun leaf => weightedTableLookup rest leaf)).symm.trans ?_
    apply layer_plain_shift_lookup_congr
    intro leaf
    exact (layer_plain_lookup_cons entry rest leaf).symm

open Classical

theorem layer_plain_cache_output_spec_lookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionCacheOutputSpec cones focus acyclic cache valid layers) key =
      layerPlainProductionCacheFutureSpec cones focus acyclic cache valid layers key :=
  layer_future_plain_output_lookup cones _ layers _ _ key

theorem layer_plain_cache_shifted_inverse_lookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (offset key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionCacheShiftedSpec cones focus acyclic cache valid layers offset) key =
      layerPlainProductionShiftLookup offset key
        (fun leaf => layerPlainProductionCacheFutureSpec cones focus acyclic cache valid layers leaf) := by
  unfold layerPlainProductionCacheShiftedSpec
  rw [weighted_table_compact_lookup, layer_plain_table_shift_lookup]
  apply layer_plain_shift_lookup_congr
  intro leaf
  rw [weighted_table_compact_lookup]
  exact layer_plain_cache_output_spec_lookup cones focus acyclic cache valid layers leaf

end ReducibleFlow.Formal

