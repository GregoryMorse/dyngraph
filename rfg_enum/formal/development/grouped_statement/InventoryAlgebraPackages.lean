module
public import InventoryAlgebraModels

/-! Exact bridges from the shared inventory algebra to the already verified
six-table system. No original proof or verification receipt is replaced. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem inventory_convolution_eq (leftSize rightSize : Nat)
    (left right : NumericCycleProfile → Int)
    (kernel : NumericCycleProfile → NumericCycleProfile → Int) :
    inventoryConvolution leftSize rightSize left right kernel =
      arithmeticProfileInventorySum leftSize (fun l =>
        arithmeticProfileInventorySum rightSize (fun r => left l * right r * kernel l r)) := by
  simp only [inventoryConvolution, partition_inventory_sum_eq]

theorem cycle_split_eq (p : NumericCycleProfile)
    (term : NumericCycleProfile → NumericCycleProfile → Int) :
    cycleSplit p term = ((numericCycleVectorArithmeticListing p).elements.map (fun v =>
      numericCycleSelectionBinomial p v *
        term (numericCycleSelectedProfile p v) (numericCycleRemainderProfile p v))).sum :=
  listing_sum (numericCycleVectorArithmeticListing p) _

theorem inventory_anchored_block_eq (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p : NumericCycleProfile) (anchor : NumericCycleProfileIndex p) (output : NumericCycleProfile) :
    inventoryAnchoredBlock headers blocks p anchor output =
      profileAnchoredBlockContentCell headers blocks p anchor output := by
  unfold inventoryAnchoredBlock
  rw [listing_sum (numericCycleVectorArithmeticListing (numericAnchorIndexRemainder p anchor))]
  rfl

theorem inventory_block_eq (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p output : NumericCycleProfile) :
    inventoryBlock headers blocks p output = blockProfileTransitionCell headers blocks p output := by
  unfold inventoryBlock blockProfileTransitionCell
  cases same : numericFirstCycleAnchor p with
  | none => rfl
  | some anchor => exact inventory_anchored_block_eq _ _ _ _ _

theorem inventory_acyclic_eq (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (p output : NumericCycleProfile) :
    inventoryAcyclic blocks acyclic p output = acyclicProfileTransitionCell blocks acyclic p output := by
  unfold inventoryAcyclic
  simp only [cycle_split_eq, inventory_convolution_eq]
  rfl

theorem inventory_marked_eq (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (p q output : NumericCycleProfile) :
    inventoryMarked blocks acyclic p q output = markedAcyclicProfileTransitionCell blocks acyclic p q output := by
  unfold inventoryMarked
  rw [inventory_convolution_eq]
  rfl

theorem inventory_reachable_eq (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools p output : NumericCycleProfile) :
    inventoryReachable acyclic reachable pools p output =
      reachableProfileTransitionCell acyclic reachable pools p output := by
  unfold inventoryReachable
  simp only [cycle_split_eq, inventory_convolution_eq]
  rfl

theorem inventory_marked_reachable_eq
    (acyclic reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (p q output : NumericCycleProfile) :
    inventoryMarkedReachable acyclic reachable p q output =
      markedReachableProfileTransitionCell acyclic reachable p q output := by
  unfold inventoryMarkedReachable
  simp only [cycle_split_eq, inventory_convolution_eq]
  rfl

theorem inventory_header_eq
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (p : NumericCycleProfile) :
    inventoryHeader reachable p = fixedHeaderProfileTransitionCell reachable p := by
  unfold inventoryHeader
  simp only [cycle_split_eq, partition_inventory_sum_eq]
  rfl

theorem inventory_transition_eq (values : CycleAddress → Int) (address : CycleAddress) :
    inventoryTransition values address = cycleTransition values address := by
  cases address <;> simp only [inventoryTransition, cycleTransition,
    inventory_block_eq, inventory_acyclic_eq, inventory_marked_eq, inventory_reachable_eq,
    inventory_marked_reachable_eq, inventory_header_eq]

theorem inventory_run_eq (fuel : Nat) : inventoryRun fuel = cycleRun fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext address
    change inventoryTransition (inventoryRun fuel) address = cycleTransition (cycleRun fuel) address
    rw [ih]
    exact inventory_transition_eq _ _

theorem inventory_table_eq : inventoryTable = compiledCycleTable := by
  funext address
  exact congrFun (inventory_run_eq (cycleRank address+1)) address

/-- Exact fixed-point and uniqueness guarantees, not an assumed table oracle. -/
theorem inventory_table_fixed (address : CycleAddress) :
    inventoryTransition inventoryTable address = inventoryTable address := by
  rw [inventory_transition_eq, inventory_table_eq]
  exact compiled_cycle_table_fixed address

theorem inventory_table_unique (values : CycleAddress → Int)
    (fixed : ∀ address, inventoryTransition values address = values address) :
    values = inventoryTable := by
  rw [inventory_table_eq]
  exact compiled_cycle_table_unique values (fun address =>
    (inventory_transition_eq values address).symm.trans (fixed address))

/-- Actual invariant fixed-header graph counts, with no graph oracle in the evaluator. -/
theorem inventory_table_header (p : NumericCycleProfile) :
    inventoryTable (.header p) = (cycleFixedStrong p : Int) := by
  rw [inventory_table_eq]
  exact compiled_cycle_table_header p

#print axioms inventory_table_fixed
#print axioms inventory_table_unique
#print axioms inventory_table_header
end ReducibleFlow.Statement
