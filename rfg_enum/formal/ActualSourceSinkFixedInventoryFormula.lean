module
public import EquivariantCoReachSinkInventoryCounting
public import ActualSourceSinkFixedNumericFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def EquivariantSourceSinkMiddleInventoryExpression (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) : Int :=
  let old := subtypeListing vertices (fun v => v ≠ sink)
  let oldPermutation := fixedRootComplementPermutation permutation sink sinkFixed
  let oldRoot : RootComplement sink := ⟨root, Ne.symm away⟩
  let middle := subtypeListing old (fun v => v ≠ oldRoot)
  let middlePermutation := fixedRootComplementPermutation oldPermutation oldRoot (Subtype.ext rootFixed)
  ((equivariantPartitionInventorySupportListing middle middlePermutation).elements.map (fun inventory =>
    (EquivariantCoReachSinkInventoryNumber unitListing sourceRootPoolPermutation middle middlePermutation inventory.val : Int))).sum

/-- Literal fresh-sink fixed graphs are twice the complete sum of the
actual E-type assembly fibers when the middle part is nonempty. -/
theorem actual_fresh_source_sink_fixed_inventory_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root)
    (nontrivial : ∃ v, v ≠ root) :
    ((rootedGraphInvariantListing (optionListing vertices)
      (fun edges => Loopless edges ∧ RootedSourceSink (some root) none edges)
      (protectedOptionLabels permutation)).elements.length : Int) =
      2 * ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => v ≠ root))
        (fixedRootComplementPermutation permutation root fixed)).elements.map (fun inventory =>
          (EquivariantCoReachSinkInventoryNumber unitListing sourceRootPoolPermutation
            (subtypeListing vertices (fun v => v ≠ root))
            (fixedRootComplementPermutation permutation root fixed) inventory.val : Int))).sum := by
  have cast := congrArg (fun n : Nat => (n : Int))
    (actual_fresh_source_sink_fixed_region_count vertices permutation root fixed nontrivial)
  rw [Int.natCast_mul] at cast
  exact cast.trans (congrArg (fun n : Int => 2 * n)
    (equivariant_root_region_coreach_sink_inventory_sum vertices permutation fixed))

/-- The all-inventory formula is transferred to arbitrary fixed marked
endpoints. Its E fibers count literal co-reaching assemblies. This proves
the graph-to-E sum, not yet the displayed proper-subset recurrence for E. -/
theorem actual_source_sink_fixed_inventory_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink)
    (nonemptyMiddle : ∃ v, v ≠ root ∧ v ≠ sink) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSourceSink root sink edges)
      permutation).elements.length : Int) =
        2 * EquivariantSourceSinkMiddleInventoryExpression vertices permutation root sink away rootFixed sinkFixed := by
  let old := subtypeListing vertices (fun v => v ≠ sink)
  let phi := fixedRootComplementPermutation permutation sink sinkFixed
  let h : RootComplement sink := ⟨root, Ne.symm away⟩
  have count := congrArg (fun n : Nat => (n : Int))
    (actual_source_sink_fixed_region_count vertices permutation root sink away rootFixed sinkFixed nonemptyMiddle)
  rw [Int.natCast_mul] at count
  exact count.trans (congrArg (fun n : Int => 2 * n)
    (equivariant_root_region_coreach_sink_inventory_sum old phi (h := h) (Subtype.ext rootFixed)))

end ReducibleFlow.Formal

