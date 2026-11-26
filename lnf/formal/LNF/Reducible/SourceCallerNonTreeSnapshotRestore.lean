module

public import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
public import LNF.Reducible.SourceDfsSnapshotRegistrationRestore

public section

/-! One original snapshot payload is carried through chronological actual
non-tree deletions, the next capture, actual registrations and six-part restore.
Native row references after restore are derived, not assumed unchanged. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqNonTreeDeletionHistory_nextRegistrationRestore_rowDomain {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {root : V} {C : Configuration V} {tree : HybridTree (Option V)} {parentAddress : Nat}
    {before current captured probed after : OwnedHeap}
    {successors : Option V → List (Option V)} {deletions : List (V × V)}
    {data : DfsSnapshotPayload} {snapshot : DfsRestoreInputs}
    {tuple childTemporary intervalTemporary : Nat} {vertices final : List Int}
    (callerMemory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : HierarchyMemory before layout.children parentAddress tree)
    (reads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (parents : tree.parent = jungleSourceParent C.jungle)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors
      caller.intervals caller.reverse data)
    (history : SourceRedSeqNonTreeDeletionHistory layout caller root tree deletions before current)
    (capture : SourceDfsSnapshotRun caller.dfs.tree caller.dfs.successors
      caller.intervals caller.reverse current snapshot tuple captured)
    (registrations : SourceDfsRegistrationHistory caller.dfs.tree caller.dfs.successors
      caller.intervals caller.reverse captured vertices probed final)
    (restore : SourceDfsRestoreRun caller.dfs.tree caller.dfs.successors caller.intervals
      caller.reverse snapshot childTemporary intervalTemporary probed after) :
    DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
    (∀ key : Int,
      (readSubscript after.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔ data.children key ≠ none) ∧
      (readSubscript after.heap (.reference caller.intervals) (.integer key) ≠ none ↔ data.intervals key ≠ none)) ∧
    (∀ key, data.children key ≠ none → ∃ cell values,
      readSubscript after.heap (.reference caller.dfs.successors) (.integer key) = some (.reference cell) ∧
      after.heap cell = some (.array values) ∧ data.children key = some values) ∧
    (∀ key, data.intervals key ≠ none → ∃ cell values,
      readSubscript after.heap (.reference caller.intervals) (.integer key) = some (.reference cell) ∧
      after.heap cell = some (.array values) ∧ data.intervals key = some values) := by
  have historyResult := sourceRedSeqNonTreeDeletionHistory_hierarchyFields callerMemory different domain
    treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory reads
    parents edges onlyRoot history
  have currentReads := sourceRedSeqNonTreeDeletionHistory_snapshotData callerMemory different domain
    treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory reads
    parents edges onlyRoot snapshotReads history
  exact sourceDfsSnapshot_registrationRestore_rowDomain
    (callerGraphStorage_successors historyResult.1.storage) currentReads capture registrations restore

end LNF.Reducible.DfsD3
