module
public import PlainTransferModels
public import PlainCompressedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

theorem plain_transfer_fuel_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (fuel : Nat) :
    plainTransferFuel cones focus fuel=layerPlainProductionFuelLookup cones focus fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layerPlainProductionFuelLookup]
    change (fun cache valid key => layerPlainProductionZeroLookup cones cache key +
      plainCheckedStep cones focus cache valid (plainTransferFuel cones focus fuel) key)=_
    simp only [plain_checked_step_native,ih]

theorem plain_transfer_value_compiled {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat×Nat×Bool) :
    plainTransferValue cones focus cache valid key=compressedPlainValue cones focus cache valid key := by
  unfold plainTransferValue compressedPlainValue
  rw [plain_transfer_fuel_native,compressed_plain_fuel_native]

theorem plain_transfer_package : PlainTransferSpecification.{u} := by
  constructor
  · intro C inst cones focus acyclic cache valid key
    have callbacks : plainTransferValue cones focus=compressedPlainValue cones focus := by
      funext child childValid leaf
      exact plain_transfer_value_compiled cones focus child childValid leaf
    rw [plain_transfer_value_compiled,callbacks,plain_checked_step_native]
    rw [← layer_plain_compact_child_table_observation]
    exact plain_compressed_package.recurrence cones focus acyclic cache valid key
  · intro C inst cones focus acyclic fuel cache valid key enough
    rw [plain_transfer_fuel_native,← compressed_plain_fuel_native,plain_transfer_value_compiled]
    exact plain_compressed_package.fuel cones focus acyclic fuel cache valid key enough
  · intro C inst cones focus cache valid first second same key
    rw [plain_checked_step_native,plain_checked_step_native]
    exact layer_plain_pruned_lookup_smaller_congr cones focus cache valid first second same key
  · intro C F inst cones frees forest allowed ret key
    have roots : plainTransferRoot cones frees forest allowed ret key=
        compressedPlainRoot cones frees forest allowed ret key := by
      simp only [plainTransferRoot,compressedPlainRoot,plain_transfer_value_compiled]
    rw [roots]
    have weights : plainOutputWeight cones frees ret key=levelPlainDataWeight cones frees ret key := by
      funext data
      have splitDirect := layer_plain_selection_size_split cones frees data.direct
      have keys : plainOutputKey cones frees data ret=levelAssemblyPlainKey cones frees data ret := by
        cases ret <;> apply Prod.ext
        · exact splitDirect.symm
        · rfl
        · exact splitDirect.symm
        · rfl
      unfold plainOutputWeight levelPlainDataWeight
      rw [keys]
    rw [weights]
    exact plain_compressed_package.root cones frees forest allowed ret key

end ReducibleFlow.Statement
