module

public import LNF.Reducible.SourceUfRebuildPredecessor

public section

/-! Native left-to-right argument evaluation for the second UF rebuild statement.
    This binds the call boundary only; the sweep body and result assignment
    are not treated as an assumed correct primitive. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceUfSweepArguments (heap : Heap) (self : Nat) : Option (Value × Value × Value × Value) := do
  let pred ← readAttribute heap (.reference self) "pred"
  let tree ← readAttribute heap (.reference self) "dfs_tree"
  let intervals ← readAttribute heap (.reference self) "dfs_int"
  let reverse ← readAttribute heap (.reference self) "dfs_revint"
  return (pred,tree,intervals,reverse)

theorem sourceUfRebuild_sweepInputs {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph predecessor sources allsources stack visited intervals reverse token : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (predRegistry : GraphCellRegistry before predecessor)
    (owned : before.owners self = some (.privateStorage token))
    (predRead : readAttribute before.heap (.reference self) "pred" = some (.reference predecessor))
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph ∧
    GraphCellRegistry after predecessor ∧
    after.owners self = some (.privateStorage token) ∧
    sourceUfSweepArguments after.heap self = some
      (.reference predecessor,.reference layout.tree,.reference intervals,.reference reverse) := by
  obtain ⟨storage,afterOwned⟩ := sourceUfRebuild_dfsStorage live registry owned run
  have afterPred := sourceUfRebuild_predecessorRegistry live registry predRegistry run
  obtain ⟨treeRead,intervalRead,reverseRead⟩ := sourceUfRebuild_dfsResultFields run
  have afterPredRead := (sourceUfRebuild_dfsInputFields live registry owned run).2.2.trans predRead
  exact ⟨storage,afterPred,afterOwned,by
    simp only [sourceUfSweepArguments,afterPredRead,treeRead,intervalRead,reverseRead,
      Option.pure_def]
    rfl⟩

theorem sourceUfRebuild_sweepArguments_exact {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph predecessor sources allsources stack visited intervals reverse token : Nat}
    {order : Option Nat} {predValue treeValue intervalValue reverseValue : Value}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (predRegistry : GraphCellRegistry before predecessor)
    (owned : before.owners self = some (.privateStorage token))
    (predRead : readAttribute before.heap (.reference self) "pred" = some (.reference predecessor))
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after)
    (evaluated : sourceUfSweepArguments after.heap self = some (predValue,treeValue,intervalValue,reverseValue)) :
    predValue = .reference predecessor ∧ treeValue = .reference layout.tree ∧
    intervalValue = .reference intervals ∧ reverseValue = .reference reverse := by
  have expected := (sourceUfRebuild_sweepInputs live registry predRegistry owned predRead run).2.2.2
  have same := Option.some.inj (evaluated.symm.trans expected)
  simpa only [Prod.mk.injEq] using same

end LNF.Reducible.DfsD3
