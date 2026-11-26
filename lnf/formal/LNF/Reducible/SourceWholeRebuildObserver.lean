module

public import LNF.Reducible.SourceUfInitGraphMemory
import LNF.Reducible.SourceRebuildFirstRootPop

public section

/-! An existing caller attribute object survives actual whole DFS rebuild.
    Ordinary BEFORE liveness, graph registry and private ownership suffice;
    setup, seed, traversal and the return allocation supply every frame. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem setup_privateFrame {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat}
    (live : StorageLive before)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    StorageLive after ∧ PrivateStorageFrame before after := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have live1 := allocateOwned_live live filterList
    have live2 := allocateOwned_live live1 concatenate
    have live3 := allocateOwned_live live2 initialTuple
    have live4 := allocateOwned_live live3 initialStack
    exact ⟨allocateOwned_live live4 initialVisited,
      privateStorageFrame_trans (privateStorageFrame_trans (privateStorageFrame_trans
        (privateStorageFrame_trans (privateStorageFrame_allocation live filterList)
          (privateStorageFrame_allocation live1 concatenate))
          (privateStorageFrame_allocation live2 initialTuple))
          (privateStorageFrame_allocation live3 initialStack))
          (privateStorageFrame_allocation live4 initialVisited)⟩

theorem sourceWholeRebuild_observerAttributeFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse address token : Nat}
    {order : Option Nat} {entries : String → Option Value} {attributeOrder : List String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.attributes entries attributeOrder))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    obtain ⟨controlsLive,setupFrame⟩ := setup_privateFrame live setup
    have setupAt := setupFrame address token owned
    have controlsOwned := setupAt.2.trans owned
    obtain ⟨constructedLive,seedFrame⟩ := sourceBackendSeed_privateFrame controlsLive seed
    have seedAt := seedFrame address token controlsOwned
    have constructedOwned := seedAt.2.trans controlsOwned
    have constructedTyped := seedAt.1.trans (setupAt.1.trans typed)
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have history := sourceRebuildWhile_history storage loop
    have loopAt := maintainedHistory_observerAttributeFrame constructedTyped history
    have loopOwned := maintainedHistory_oldOwners storage history address _ constructedOwned
    have loopStorage := maintainedHistory_projection storage history
    have returnAt := allocateOwned_old_frame loopStorage.core.live loopOwned returnTuple
    exact ⟨returnAt.1.trans (loopAt.trans (seedAt.1.trans setupAt.1)),
      returnAt.2.trans (loopOwned.trans owned.symm)⟩

end LNF.Reducible.DfsD3
