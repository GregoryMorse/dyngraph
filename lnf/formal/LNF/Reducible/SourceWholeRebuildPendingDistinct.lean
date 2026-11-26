module

public import LNF.Reducible.SourceRebuildWhilePendingDistinct
import LNF.Reducible.SourceRebuildSeedConstructedKeys

public section

/-! The certificate is indexed by the actual whole source execution, including
    its loop. It records every pending frontier, not just the empty final stack. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceWholeRebuildPendingDistinctHistory
    (layout : TreeConstructorLayout) (sources graph allsources stack visited intervals reverse : Nat)
    (before : OwnedHeap) : {after : OwnedHeap} →
    SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after → Prop where
  | rebuild {controls constructed looped after : OwnedHeap} {finalTime : Int} {returnedTuple : Nat}
      {setup : SourceRebuildSetupRun sources graph allsources stack visited before controls}
      {seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed}
      {loop : SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
        1 constructed finalTime looped}
      {returnTuple : allocateOwned looped returnedTuple (.privateStorage 14)
        (.array [.reference layout.tree,.reference intervals,.reference reverse]) = some after}
      (history : SourceRebuildWhilePendingDistinctHistory layout.tree layout.successors intervals reverse graph
        allsources stack visited loop) :
      SourceWholeRebuildPendingDistinctHistory layout sources graph allsources stack visited intervals reverse before
        (.rebuild setup seed loop returnTuple)

theorem sourceWholeRebuild_pendingDistinctHistory {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    SourceWholeRebuildPendingDistinctHistory layout sources graph allsources stack visited intervals reverse before run := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    have unique : SourceRebuildPendingDistinct [(tuple,0,.none)] := by
      simp [SourceRebuildPendingDistinct]
    have history := sourceRebuildWhile_pendingDistinctHistory storage header view parentTyped sameKeys
      pending unique keyRows visitedOwned visitedTyped keys (Or.inr rfl) loop
    exact .rebuild (setup := setup) (seed := seed) (loop := loop) (returnTuple := returnTuple) history

end LNF.Reducible.DfsD3
