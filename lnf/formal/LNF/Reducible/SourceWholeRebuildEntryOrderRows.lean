module

public import LNF.Reducible.SourceRebuildWhileEntryOrderRows
import LNF.Reducible.SourceRebuildSeedConstructedKeys

public section

/-! The certificate is indexed by the actual whole source execution, including
    its loop. It records strict entry ordering at every actual pending frontier. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceWholeRebuildPendingEntryOrderHistory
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
      (history : SourceRebuildWhilePendingEntryOrderHistory layout.tree layout.successors intervals reverse graph
        allsources stack visited loop) :
      SourceWholeRebuildPendingEntryOrderHistory layout sources graph allsources stack visited intervals reverse before
        (.rebuild setup seed loop returnTuple)

theorem sourceWholeRebuild_pendingEntryOrderHistory {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    SourceWholeRebuildPendingEntryOrderHistory layout sources graph allsources stack visited intervals reverse before run := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    have unique : SourceRebuildPendingDistinct [(tuple,0,.none)] := by
      simp [SourceRebuildPendingDistinct]
    have ordered : SourceRebuildPendingEntryOrder constructed.heap intervals [(tuple,0,.none)] := by
      simp [SourceRebuildPendingEntryOrder]
    have history := sourceRebuildWhile_pendingEntryOrderHistory storage header view parentTyped sameKeys
      pending unique ordered (sourceBackendSeed_intervalPayloadBelow seed) keyRows visitedOwned visitedTyped keys (Or.inr rfl) loop
    exact .rebuild (setup := setup) (seed := seed) (loop := loop) (returnTuple := returnTuple) history

end LNF.Reducible.DfsD3
