module
public import TowerPlainModels
public import PlainTransferPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

theorem tower_scalar_plain_fuel_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) fuel
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key :
    towerScalarFuel cones focus fuel cache key=plainTransferFuel cones focus fuel cache valid key := by
  rw [tower_scalar_fuel_eq]
  exact scalar_plain_fuel_native cones focus fuel cache valid key

theorem tower_scalar_plain_value_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key :
    towerScalarValue cones focus cache key=plainTransferValue cones focus cache valid key := by
  rw [tower_scalar_value_eq]
  exact scalar_plain_value_native cones focus cache valid key

/-- Erasing proof arguments neither drops nor changes any continuation
value: every original valid-cache callback is retained. -/
theorem tower_checked_step_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) key :
    towerCheckedStep cones focus cache valid lookup key=plainCheckedStep cones focus cache valid lookup key := by
  unfold towerCheckedStep
  rw [tower_scalar_step_eq,scalar_checked_step_native cones focus cache valid]
  apply congrArg (fun callback => plainCheckedStep cones focus cache valid callback key)
  funext child childValid leaf
  exact dite_eq_left childValid

theorem tower_checked_value_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key :
    towerCheckedStep cones focus cache valid (fun child _ leaf => towerScalarValue cones focus child leaf) key=
      plainCheckedStep cones focus cache valid (plainTransferValue cones focus) key := by
  rw [tower_checked_step_native]
  apply congrArg (fun callback => plainCheckedStep cones focus cache valid callback key)
  funext child childValid leaf
  exact tower_scalar_plain_value_native cones focus child childValid leaf

theorem tower_plain_root_native {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) key :
    towerPlainRoot cones frees forest allowed ret key=plainTransferRoot cones frees forest allowed ret key := by
  unfold towerPlainRoot plainTransferRoot
  split
  · exact tower_scalar_plain_value_native cones forest.val _
      (layer_plain_raw_root_cache_valid forest.val _ _) key
  · rfl

/-- All four original clauses survive in both directions, including
arbitrary valid-cache continuations and the exact physical output weight. -/
theorem tower_plain_specification_iff : TowerPlainSpecification.{u} ↔ PlainTransferSpecification.{u} := by
  constructor
  · intro h
    constructor
    · intro C inst cones focus acyclic cache valid key
      have result := h.recurrence cones focus acyclic cache valid key
      rw [tower_scalar_plain_value_native cones focus cache valid,
        scalar_terminal_value_native,tower_checked_value_native] at result
      exact result
    · intro C inst cones focus acyclic fuel cache valid key enough
      have result := h.fuel cones focus acyclic fuel cache valid key enough
      rw [tower_scalar_plain_fuel_native cones focus fuel cache valid,
        tower_scalar_plain_value_native cones focus cache valid] at result
      exact result
    · intro C inst cones focus cache valid first second same key
      have result := h.smaller cones focus cache valid first second same key
      simpa only [tower_checked_step_native] using result
    · intro C F inst cones frees forest allowed ret key
      have result := h.root cones frees forest allowed ret key
      simpa only [tower_plain_root_native] using result
  · intro h
    constructor
    · intro C inst cones focus acyclic cache valid key
      rw [tower_scalar_plain_value_native cones focus cache valid,
        scalar_terminal_value_native,tower_checked_value_native]
      exact h.recurrence cones focus acyclic cache valid key
    · intro C inst cones focus acyclic fuel cache valid key enough
      rw [tower_scalar_plain_fuel_native cones focus fuel cache valid,
        tower_scalar_plain_value_native cones focus cache valid]
      exact h.fuel cones focus acyclic fuel cache valid key enough
    · intro C inst cones focus cache valid first second same key
      rw [tower_checked_step_native,tower_checked_step_native]
      exact h.smaller cones focus cache valid first second same key
    · intro C F inst cones frees forest allowed ret key
      rw [tower_plain_root_native]
      exact h.root cones frees forest allowed ret key

theorem tower_plain_package : TowerPlainSpecification.{u} :=
  tower_plain_specification_iff.mpr plain_transfer_package

end ReducibleFlow.Statement
