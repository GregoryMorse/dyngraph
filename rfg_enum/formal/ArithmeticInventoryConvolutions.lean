module
public import ArithmeticMarkedInventorySupport
public import NumericMarkedReachedInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem arithmetic_inventory_sum_pointwise_zero (bound : Nat) (weight : (Nat → Nat) → Int)
    (zero : ∀ inventory, weight inventory = 0) : arithmeticInventorySum bound weight = 0 :=
  (congrArg List.sum (List.map_congr_left (fun inventory _ => zero inventory))).trans
    (sum_map_zero_integer (arithmeticInventoryCandidates bound))

theorem numeric_inventory_pair_sum_arithmetic (left right : NumericCycleProfile)
    (weight : (Nat → Nat) → (Nat → Nat) → Int)
    (leftZero : ∀ first second, first ∉ numericInventorySupport left → weight first second = 0)
    (rightZero : ∀ first second, second ∉ numericInventorySupport right → weight first second = 0) :
    numericInventorySum left (fun first => numericInventorySum right (weight first)) =
      arithmeticInventorySum (numericCycleProfileWeight left) (fun first =>
        arithmeticInventorySum (numericCycleProfileWeight right) (weight first)) := by
  have inner : (fun first => numericInventorySum right (weight first)) =
      (fun first => arithmeticInventorySum (numericCycleProfileWeight right) (weight first)) :=
    funext (fun first => numeric_inventory_sum_arithmetic right (weight first) (rightZero first))
  rw [inner]
  apply numeric_inventory_sum_arithmetic
  intro first outside
  exact arithmetic_inventory_sum_pointwise_zero _ _ (fun second => leftZero first second outside)

theorem numeric_marked_inventory_pair_sum_arithmetic
    (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile)
    (weight : (Nat → Nat) → (Nat → Nat) → Int)
    (leftZero : ∀ first second,
      first ∉ numericMarkedSaturatedInventorySupportList leftUnmarked leftMarked → weight first second = 0)
    (rightZero : ∀ first second,
      second ∉ numericMarkedSaturatedInventorySupportList rightUnmarked rightMarked → weight first second = 0) :
    numericMarkedSaturatedInventorySum leftUnmarked leftMarked (fun first =>
        numericMarkedSaturatedInventorySum rightUnmarked rightMarked (weight first)) =
      arithmeticInventorySum (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked) (fun first =>
        arithmeticInventorySum (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked)
          (weight first)) := by
  have inner : (fun first => numericMarkedSaturatedInventorySum rightUnmarked rightMarked (weight first)) =
      (fun first => arithmeticInventorySum (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked)
        (weight first)) :=
    funext (fun first => numeric_marked_saturated_inventory_sum_arithmetic rightUnmarked rightMarked
      (weight first) (rightZero first))
  rw [inner]
  apply numeric_marked_saturated_inventory_sum_arithmetic
  intro first outside
  exact arithmetic_inventory_sum_pointwise_zero _ _ (fun second => leftZero first second outside)

theorem numeric_source_inventory_convolution_arithmetic (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) :
    numericSourceInventoryConvolution selected remainder inventory =
      arithmeticInventorySum (numericCycleProfileWeight selected) (fun first =>
        arithmeticInventorySum (numericCycleProfileWeight remainder) (fun second =>
          (numericEquivariantBlockTable selected first : Int) *
            (numericEquivariantAcyclicTable remainder second : Int) *
              numericSourceInventoryCoefficient selected remainder inventory first second)) := by
  unfold numericSourceInventoryConvolution
  apply numeric_inventory_pair_sum_arithmetic
  · intro first second outside
    rw [numeric_equivariant_block_table_outside_support selected first outside]
    simp
  · intro first second outside
    rw [numeric_equivariant_acyclic_table_outside_support remainder second outside]
    simp

theorem numeric_reached_inventory_convolution_arithmetic (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) :
    numericReachedInventoryConvolution pools selected remainder inventory =
      arithmeticInventorySum (numericCycleProfileWeight selected) (fun first =>
        arithmeticInventorySum (numericCycleProfileWeight remainder) (fun second =>
          (numericEquivariantReachableTable pools selected first : Int) *
            (numericEquivariantAcyclicTable remainder second : Int) *
              numericReachedInventoryCoefficient selected remainder inventory first second)) := by
  unfold numericReachedInventoryConvolution
  apply numeric_inventory_pair_sum_arithmetic
  · intro first second outside
    rw [numeric_equivariant_reachable_table_outside_support pools selected first outside]
    simp
  · intro first second outside
    rw [numeric_equivariant_acyclic_table_outside_support remainder second outside]
    simp

theorem numeric_marked_sink_inventory_convolution_arithmetic (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) :
    numericMarkedSinkInventoryConvolution unmarked marked inventory =
      arithmeticInventorySum (numericCycleProfileWeight marked) (fun first =>
        arithmeticInventorySum (numericCycleProfileWeight unmarked) (fun second =>
          (numericEquivariantBlockTable marked first : Int) *
            (numericEquivariantAcyclicTable unmarked second : Int) *
              numericMarkedSinkInventoryCoefficient unmarked marked inventory first second)) := by
  unfold numericMarkedSinkInventoryConvolution
  apply numeric_inventory_pair_sum_arithmetic
  · intro first second outside
    rw [numeric_equivariant_block_table_outside_support marked first outside]
    simp
  · intro first second outside
    rw [numeric_equivariant_acyclic_table_outside_support unmarked second outside]
    simp

theorem numeric_marked_reached_inventory_convolution_arithmetic
    (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile) (inventory : Nat → Nat) :
    numericMarkedReachedInventoryConvolution leftUnmarked leftMarked rightUnmarked rightMarked inventory =
      arithmeticInventorySum (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked) (fun first =>
        arithmeticInventorySum (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked) (fun second =>
          numericEquivariantMarkedReachableTable leftUnmarked leftMarked first *
            numericEquivariantMarkedAcyclicTable rightUnmarked rightMarked second *
              numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked rightMarked
                inventory first second)) := by
  unfold numericMarkedReachedInventoryConvolution
  apply numeric_marked_inventory_pair_sum_arithmetic
  · intro first second outside
    rw [numeric_marked_reachable_table_outside_saturated_support leftUnmarked leftMarked first outside]
    simp
  · intro first second outside
    rw [numeric_marked_acyclic_table_outside_saturated_support rightUnmarked rightMarked second outside]
    simp

end ReducibleFlow.Formal


