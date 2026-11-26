module
public import ArithmeticNumericInventoryProfiles

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

theorem arithmetic_profile_inventory_pair_sum_model (leftBound rightBound : Nat)
    (weight : (Nat → Nat) → (Nat → Nat) → Int) :
    arithmeticProfileInventorySum leftBound (fun left =>
      arithmeticProfileInventorySum rightBound (fun right => weight left.multiplicity right.multiplicity)) =
      arithmeticInventorySum leftBound (fun left => arithmeticInventorySum rightBound (weight left)) := by
  have inner : ∀ left : NumericCycleProfile,
      arithmeticProfileInventorySum rightBound (fun right => weight left.multiplicity right.multiplicity) =
        arithmeticInventorySum rightBound (weight left.multiplicity) :=
    fun left => arithmetic_profile_inventory_sum_model rightBound (weight left.multiplicity)
  rw [show (fun left : NumericCycleProfile =>
      arithmeticProfileInventorySum rightBound (fun right => weight left.multiplicity right.multiplicity)) =
      (fun left => arithmeticInventorySum rightBound (weight left.multiplicity)) from funext inner]
  exact arithmetic_profile_inventory_sum_model leftBound
    (fun left => arithmeticInventorySum rightBound (weight left))

def sourceInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (blocks selected left : Int) * (acyclic remainder right : Int) *
        sourceInventoryCoefficientCell selected remainder output left right))

def reachedInventoryConvolutionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (reachable pools selected left : Int) * (acyclic remainder right : Int) *
        reachedInventoryCoefficientCell selected remainder output left right))

def markedSinkInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight marked) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight unmarked) (fun right =>
      (blocks marked left : Int) * (acyclic unmarked right : Int) *
        markedSinkInventoryCoefficientCell unmarked marked output left right))

def markedReachedInventoryConvolutionCell
    (reachable acyclic : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked) (fun right =>
      reachable leftUnmarked leftMarked left * acyclic rightUnmarked rightMarked right *
        markedReachedInventoryCoefficientCell leftUnmarked leftMarked rightUnmarked rightMarked output left right))

theorem source_inventory_convolution_cell_model (selected remainder output : NumericCycleProfile) :
    sourceInventoryConvolutionCell
      (fun profile inventory => numericEquivariantBlockTable profile inventory.multiplicity)
      (fun profile inventory => numericEquivariantAcyclicTable profile inventory.multiplicity)
      selected remainder output = numericSourceInventoryConvolution selected remainder output.multiplicity := by
  rw [numeric_source_inventory_convolution_arithmetic]
  unfold sourceInventoryConvolutionCell
  calc
    _ = arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
      arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
        (numericEquivariantBlockTable selected left.multiplicity : Int) *
          (numericEquivariantAcyclicTable remainder right.multiplicity : Int) *
            numericSourceInventoryCoefficient selected remainder output.multiplicity left.multiplicity right.multiplicity)) := by
      apply arithmetic_profile_inventory_sum_congr
      intro left _
      apply arithmetic_profile_inventory_sum_congr
      intro right _
      rw [source_inventory_coefficient_cell_model]
    _ = _ := arithmetic_profile_inventory_pair_sum_model
      (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
      (fun left right => (numericEquivariantBlockTable selected left : Int) *
        (numericEquivariantAcyclicTable remainder right : Int) *
          numericSourceInventoryCoefficient selected remainder output.multiplicity left right)

theorem reached_inventory_convolution_cell_model (pools selected remainder output : NumericCycleProfile) :
    reachedInventoryConvolutionCell
      (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
      (fun profile inventory => numericEquivariantAcyclicTable profile inventory.multiplicity)
      pools selected remainder output = numericReachedInventoryConvolution pools selected remainder output.multiplicity := by
  rw [numeric_reached_inventory_convolution_arithmetic]
  unfold reachedInventoryConvolutionCell
  calc
    _ = arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
      arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
        (numericEquivariantReachableTable pools selected left.multiplicity : Int) *
          (numericEquivariantAcyclicTable remainder right.multiplicity : Int) *
            numericReachedInventoryCoefficient selected remainder output.multiplicity left.multiplicity right.multiplicity)) := by
      apply arithmetic_profile_inventory_sum_congr
      intro left _
      apply arithmetic_profile_inventory_sum_congr
      intro right _
      rw [reached_inventory_coefficient_cell_model]
    _ = _ := arithmetic_profile_inventory_pair_sum_model
      (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
      (fun left right => (numericEquivariantReachableTable pools selected left : Int) *
        (numericEquivariantAcyclicTable remainder right : Int) *
          numericReachedInventoryCoefficient selected remainder output.multiplicity left right)

theorem marked_sink_inventory_convolution_cell_model (unmarked marked output : NumericCycleProfile) :
    markedSinkInventoryConvolutionCell
      (fun profile inventory => numericEquivariantBlockTable profile inventory.multiplicity)
      (fun profile inventory => numericEquivariantAcyclicTable profile inventory.multiplicity)
      unmarked marked output = numericMarkedSinkInventoryConvolution unmarked marked output.multiplicity := by
  rw [numeric_marked_sink_inventory_convolution_arithmetic]
  unfold markedSinkInventoryConvolutionCell
  calc
    _ = arithmeticProfileInventorySum (numericCycleProfileWeight marked) (fun left =>
      arithmeticProfileInventorySum (numericCycleProfileWeight unmarked) (fun right =>
        (numericEquivariantBlockTable marked left.multiplicity : Int) *
          (numericEquivariantAcyclicTable unmarked right.multiplicity : Int) *
            numericMarkedSinkInventoryCoefficient unmarked marked output.multiplicity left.multiplicity right.multiplicity)) := by
      apply arithmetic_profile_inventory_sum_congr
      intro left _
      apply arithmetic_profile_inventory_sum_congr
      intro right _
      rw [marked_sink_inventory_coefficient_cell_model]
    _ = _ := arithmetic_profile_inventory_pair_sum_model
      (numericCycleProfileWeight marked) (numericCycleProfileWeight unmarked)
      (fun left right => (numericEquivariantBlockTable marked left : Int) *
        (numericEquivariantAcyclicTable unmarked right : Int) *
          numericMarkedSinkInventoryCoefficient unmarked marked output.multiplicity left right)

theorem marked_reached_inventory_convolution_cell_model
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile) :
    markedReachedInventoryConvolutionCell
      (fun unmarked marked inventory => numericEquivariantMarkedReachableTable unmarked marked inventory.multiplicity)
      (fun unmarked marked inventory => numericEquivariantMarkedAcyclicTable unmarked marked inventory.multiplicity)
      leftUnmarked leftMarked rightUnmarked rightMarked output =
        numericMarkedReachedInventoryConvolution leftUnmarked leftMarked rightUnmarked rightMarked output.multiplicity := by
  rw [numeric_marked_reached_inventory_convolution_arithmetic]
  unfold markedReachedInventoryConvolutionCell
  calc
    _ = arithmeticProfileInventorySum (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked) (fun left =>
      arithmeticProfileInventorySum (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked) (fun right =>
        numericEquivariantMarkedReachableTable leftUnmarked leftMarked left.multiplicity *
          numericEquivariantMarkedAcyclicTable rightUnmarked rightMarked right.multiplicity *
            numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked rightMarked
              output.multiplicity left.multiplicity right.multiplicity)) := by
      apply arithmetic_profile_inventory_sum_congr
      intro left _
      apply arithmetic_profile_inventory_sum_congr
      intro right _
      rw [marked_reached_inventory_coefficient_cell_model]
    _ = _ := arithmetic_profile_inventory_pair_sum_model
      (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked)
      (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked)
      (fun left right => numericEquivariantMarkedReachableTable leftUnmarked leftMarked left *
        numericEquivariantMarkedAcyclicTable rightUnmarked rightMarked right *
          numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked rightMarked
            output.multiplicity left right)

def poolInventoryKernelCell (pools vertices output : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity output.multiplicity : Nat)

theorem pool_inventory_kernel_cell_model (pools vertices output : NumericCycleProfile) :
    poolInventoryKernelCell pools vertices output = numericPoolInventoryKernel pools vertices output.multiplicity := rfl

end ReducibleFlow.Formal

