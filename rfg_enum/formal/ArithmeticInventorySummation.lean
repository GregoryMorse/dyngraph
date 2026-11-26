module
public import ArithmeticPartitionUniqueness
public import NumericInventorySummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

theorem integer_sum_complete_superset {A : Type u} (support candidates : List A)
    (supportNodup : support.Nodup) (candidatesNodup : candidates.Nodup)
    (covers : ∀ value, value ∈ support → value ∈ candidates) (weight : A → Int)
    (outsideZero : ∀ value, value ∈ candidates → value ∉ support → weight value = 0) :
    (support.map weight).sum = (candidates.map weight).sum := by
  classical
  let selected := candidates.filter (fun value => decide (value ∈ support))
  have sameMembers : ∀ value, value ∈ support ↔ value ∈ selected := by
    intro value
    change value ∈ support ↔ value ∈ candidates.filter (fun value => decide (value ∈ support))
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun member => ⟨covers value member, member⟩, fun member => member.2⟩
  have perm := (List.perm_ext_iff_of_nodup supportNodup (candidatesNodup.filter _)).mpr sameMembers
  have filtered := filtered_weighted_sum_integer candidates (fun value => value ∈ support) weight
  have values : candidates.map (fun value => if value ∈ support then weight value else 0) =
      candidates.map weight := by
    apply List.map_congr_left
    intro value member
    by_cases selected : value ∈ support
    · rw [if_pos selected]
    · rw [if_neg selected, outsideZero value member selected]
  exact (permutation_sum_integer (perm.map weight)).trans (filtered.trans (congrArg List.sum values))

theorem numeric_inventory_support_nodup (profile : NumericCycleProfile) :
    (numericInventorySupport profile).Nodup := by
  change ((numericInventorySupportListing profile).elements.map
    (fun inventory : NumericInventorySupport profile => inventory.val)).Nodup
  apply nodup_map_on (numericInventorySupportListing profile).nodup
  intro first _ second _ same
  exact Subtype.ext same

theorem numeric_inventory_sum_support_list (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int) :
    numericInventorySum profile weight = ((numericInventorySupport profile).map weight).sum := by
  change ((numericInventorySupportListing profile).elements.map (fun inventory => weight inventory.val)).sum =
    (((numericInventorySupportListing profile).elements.map Subtype.val).map weight).sum
  rw [List.map_map]
  rfl

def arithmeticInventorySum (bound : Nat) (weight : (Nat → Nat) → Int) : Int :=
  ((arithmeticInventoryCandidates bound).map weight).sum

theorem numeric_inventory_sum_arithmetic (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int)
    (outsideZero : ∀ inventory, inventory ∉ numericInventorySupport profile → weight inventory = 0) :
    numericInventorySum profile weight = arithmeticInventorySum (numericCycleProfileWeight profile) weight :=
  (numeric_inventory_sum_support_list profile weight).trans
    (integer_sum_complete_superset (numericInventorySupport profile)
      (arithmeticInventoryCandidates (numericCycleProfileWeight profile))
      (numeric_inventory_support_nodup profile) (arithmetic_inventory_candidates_nodup _)
      (numeric_inventory_support_arithmetic_candidates profile) weight
      (fun inventory _ outside => outsideZero inventory outside))

theorem numeric_block_inventory_sum_arithmetic (profile : NumericCycleProfile) :
    numericInventorySum profile (fun inventory => (numericEquivariantBlockTable profile inventory : Int)) =
      arithmeticInventorySum (numericCycleProfileWeight profile)
        (fun inventory => (numericEquivariantBlockTable profile inventory : Int)) := by
  apply numeric_inventory_sum_arithmetic
  intro inventory outside
  rw [numeric_equivariant_block_table_outside_support profile inventory outside]
  rfl

theorem numeric_acyclic_inventory_sum_arithmetic (profile : NumericCycleProfile) :
    numericInventorySum profile (fun inventory => (numericEquivariantAcyclicTable profile inventory : Int)) =
      arithmeticInventorySum (numericCycleProfileWeight profile)
        (fun inventory => (numericEquivariantAcyclicTable profile inventory : Int)) := by
  apply numeric_inventory_sum_arithmetic
  intro inventory outside
  rw [numeric_equivariant_acyclic_table_outside_support profile inventory outside]
  rfl

theorem numeric_reachable_inventory_sum_arithmetic (pools profile : NumericCycleProfile) :
    numericInventorySum profile (fun inventory => (numericEquivariantReachableTable pools profile inventory : Int)) =
      arithmeticInventorySum (numericCycleProfileWeight profile)
        (fun inventory => (numericEquivariantReachableTable pools profile inventory : Int)) := by
  apply numeric_inventory_sum_arithmetic
  intro inventory outside
  rw [numeric_equivariant_reachable_table_outside_support pools profile inventory outside]
  rfl

end ReducibleFlow.Formal

