module

public import LNF.Reducible.SourceDfsMaintainedInit

public section

/-! Exact literal init_dfs key domain, derived from constructor payloads.
    This initializer is distinct from the UF caller's do_dfs rebuild. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceInitDfs_rowKeyDomain {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse : Nat}
    (run : SourceInitDfsRun layout cell intervals reverse before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔ key = 0) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0) := by
  cases run with
  | initializeRun tree clock =>
    have children := (sourceTreeConstructor_payloads tree).2.1
    have childFrame := sourceInitClock_existingFrame clock layout.successors _ children
    have childTyped := childFrame.trans children
    have intervalsTyped := (sourceInitClock_payloads clock).2.1
    intro key
    by_cases same : key = 0
    · simp [readSubscript, childTyped, intervalsTyped, initIntervalEntries, same]
    · simp [readSubscript, childTyped, intervalsTyped, initIntervalEntries, same]

end LNF.Reducible.DfsD3
