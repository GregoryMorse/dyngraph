module

public import LNF.Reducible.SourceDfsInitRowKeyDomain

public section

/-! Literal init_dfs followed by native empty successor/predecessor dictionaries
    establishes virtual-root-aware coverage without a supplied domain invariant.
    This is the empty-graph initialization path, not UF do_dfs initialization. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceInitDfs_emptyGraphs_keyCoverage {before constructed first after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse successors predecessors : Nat}
    (seed : SourceInitDfsRun layout cell intervals reverse before constructed)
    (succ : allocateOwned constructed successors graphDictionaryRole (.dictionary (fun _ => none) []) = some first)
    (pred : allocateOwned first predecessors graphDictionaryRole (.dictionary (fun _ => none) []) = some after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference predecessors) (.integer key) ≠ none) := by
  have domain := sourceInitDfs_rowKeyDomain seed
  cases seed with
  | initializeRun tree clock =>
    have children := (sourceTreeConstructor_payloads tree).2.1
    have childTyped := (sourceInitClock_existingFrame clock _ _ children).trans children
    have intervalTyped := (sourceInitClock_payloads clock).2.1
    have childFirst := allocateOwned_existingObjects succ _ _ childTyped
    have childLast := allocateOwned_existingObjects pred _ _ (childFirst.trans childTyped)
    have intervalFirst := allocateOwned_existingObjects succ _ _ intervalTyped
    have intervalLast := allocateOwned_existingObjects pred _ _ (intervalFirst.trans intervalTyped)
    have succFirst := (allocateOwned_new_role succ).2
    have succLast := (allocateOwned_existingObjects pred _ _ succFirst).trans succFirst
    have predLast := (allocateOwned_new_role pred).2
    have childFrame := childLast.trans childFirst
    have intervalFrame := intervalLast.trans intervalFirst
    intro key
    have childDomain : readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔ key = 0 := by
      simpa only [readSubscript, childFrame] using (domain key).1
    have intervalDomain : readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 := by
      simpa only [readSubscript, intervalFrame] using (domain key).2
    simpa only [readSubscript, succLast, predLast, ne_eq, reduceCtorEq,
      not_true_eq_false, or_false, iff_self, and_true] using And.intro childDomain intervalDomain

end LNF.Reducible.DfsD3
