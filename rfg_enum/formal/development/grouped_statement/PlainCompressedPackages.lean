module
public import PlainCompressedModels
public import LayerSievePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

theorem compressed_plain_fuel_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (fuel : Nat) :
    compressedPlainFuel cones focus fuel=layerPlainProductionFuelLookup cones focus fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layerPlainProductionFuelLookup]
    change (fun cache valid key => layerPlainProductionZeroLookup cones cache key +
      compressedPlainStep cones focus cache valid (compressedPlainFuel cones focus fuel) key)=_
    simp only [compressedPlainStep, layer_plain_compact_child_table_observation, ih]

theorem compressed_plain_value_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key :
    compressedPlainValue cones focus cache valid key=layerPlainProductionRecursiveLookup cones focus cache valid key := by
  unfold compressedPlainValue
  rw [compressed_plain_fuel_native]
  exact (layer_plain_fuel_remaining_complete cones focus cache valid key).trans
    (layer_plain_recursive_lookup_complete cones focus acyclic cache valid key).symm

theorem compressed_plain_memo_valid_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b)) (memo : LayerPlainProductionMemo focus) :
    CompressedPlainMemoValid cones focus memo ↔ LayerPlainProductionMemoValid cones focus memo := by
  simp only [CompressedPlainMemoValid,LayerPlainProductionMemoValid,LayerPlainProductionTableExact,
    compressed_plain_value_native cones focus acyclic]

theorem compressed_plain_root_native {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) key :
    compressedPlainRoot cones frees forest allowed ret key=fixedFocusAssemblyPlainTable cones frees forest allowed ret key := by
  unfold compressedPlainRoot
  split
  · rename_i portals
    rw [compressed_plain_value_native cones forest.val forest.property]
    exact layer_plain_raw_root_fixed_focus_table cones frees forest allowed ret portals key
  · rename_i rejected
    exact (fixed_focus_assembly_plain_table_rejected cones frees forest allowed ret rejected key).symm

theorem plain_compressed_package : PlainCompressedSpecification.{u} := by
  constructor
  · intro C inst cones focus acyclic cache valid key
    rw [compressed_plain_value_native cones focus acyclic]
    have callbacks : compressedPlainValue cones focus=layerPlainProductionRecursiveLookup cones focus := by
      funext child childValid leaf
      exact compressed_plain_value_native cones focus acyclic child childValid leaf
    rw [callbacks]
    exact layer_plain_recursive_compact_transition_equation cones focus acyclic cache valid key
  · intro C inst cones focus acyclic fuel cache valid key enough
    rw [compressed_plain_fuel_native,compressed_plain_value_native cones focus acyclic]
    exact (layer_plain_fuel_sufficient_complete cones focus acyclic fuel cache valid key enough).trans
      (layer_plain_recursive_lookup_complete cones focus acyclic cache valid key).symm
  · intro C inst cones focus cache valid first second same key
    unfold compressedPlainStep
    apply weighted_table_observation_congr
    intro child
    apply layer_plain_shift_lookup_congr
    intro leaf
    exact same child.val.fst child.property.1 leaf child.property.2
  · intro C F inst cones frees forest allowed ret key
    rw [compressed_plain_root_native,layer_assembly_mass_native]
    rfl
  · intro C inst cones focus acyclic cache valid memo memoValid
    have exactMemo := layer_plain_memo_evaluate_exact cones focus acyclic cache valid memo
      ((compressed_plain_memo_valid_native cones focus acyclic memo).mp memoValid)
    refine ⟨?_,(compressed_plain_memo_valid_native cones focus acyclic _).mpr exactMemo.2⟩
    intro key
    exact (exactMemo.1 key).trans (compressed_plain_value_native cones focus acyclic cache valid key).symm

end ReducibleFlow.Statement
