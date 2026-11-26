module
public import NumericCoReachSinkBoundaries
public import NumericUnitPoolProfile
public import ActualSourceSinkFixedInventoryFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def numericSourceSinkMiddleInventoryExpression (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) : Int :=
  let old := subtypeListing vertices (fun v => v ≠ sink)
  let oldPermutation := fixedRootComplementPermutation permutation sink sinkFixed
  let oldRoot : RootComplement sink := ⟨root, Ne.symm away⟩
  let middle := subtypeListing old (fun v => v ≠ oldRoot)
  let middlePermutation := fixedRootComplementPermutation oldPermutation oldRoot (Subtype.ext rootFixed)
  let profile := actualPermutationNumericProfile middle middlePermutation
  numericInventorySum profile (fun inventory => (numericEquivariantCoReachSinkTable unitPoolNumericProfile profile inventory : Int))

theorem actual_source_sink_middle_inventory_expression_numeric (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) :
    EquivariantSourceSinkMiddleInventoryExpression vertices permutation root sink away rootFixed sinkFixed =
      numericSourceSinkMiddleInventoryExpression vertices permutation root sink away rootFixed sinkFixed := by
  let old := subtypeListing vertices (fun v => v ≠ sink)
  let oldPermutation := fixedRootComplementPermutation permutation sink sinkFixed
  let oldRoot : RootComplement sink := ⟨root, Ne.symm away⟩
  let middle := subtypeListing old (fun v => v ≠ oldRoot)
  let middlePermutation := fixedRootComplementPermutation oldPermutation oldRoot (Subtype.ext rootFixed)
  let profile := actualPermutationNumericProfile middle middlePermutation
  have values := congrArg List.sum (List.map_congr_left
    (l := (equivariantPartitionInventorySupportListing middle middlePermutation).elements)
    (fun inventory _ => congrArg (fun n : Nat => (n : Int))
      (numeric_equivariant_coreach_sink_table_model unitListing sourceRootPoolPermutation unitPoolNumericProfile
        actual_unit_pool_numeric_inventory middle middlePermutation profile rfl inventory.val)))
  exact values.trans (actual_numeric_inventory_sum_model middle middlePermutation
    (fun inventory => (numericEquivariantCoReachSinkTable unitPoolNumericProfile profile inventory : Int)))

/-- The literal source-sink fixed population is the complete numeric E
sum. Together with the arithmetic E recurrence and its empty boundary,
this supplies the displayed exit-table formula without a surrogate count. -/
theorem actual_source_sink_fixed_numeric_e_inventory_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink)
    (nonemptyMiddle : ∃ v, v ≠ root ∧ v ≠ sink) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
      permutation).elements.length : Int) =
        2 * numericSourceSinkMiddleInventoryExpression vertices permutation root sink away rootFixed sinkFixed :=
  (actual_source_sink_fixed_inventory_count vertices permutation root sink away rootFixed sinkFixed nonemptyMiddle).trans
    (congrArg (fun n : Int => 2 * n)
      (actual_source_sink_middle_inventory_expression_numeric vertices permutation root sink away rootFixed sinkFixed))

end ReducibleFlow.Formal

