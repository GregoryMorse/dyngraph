from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');prior=(f/'SourceRebuildOldTreeAttributes.lean').read_text()
point=prior[prior.index('private def PointFrame'):prior.index('private theorem assign_point')]
setup=prior[prior.index('private theorem setup_point'):prior.index('theorem sourceBackendSeed_existingOwnerFrame')]
s='''import LNF.Reducible.SourceUfFallbackChildReceiver

/-! Original ownership survives fresh DFS construction and the interrupted UF
    sweep. These frames retain captured child/interval row roles for restore;
    they make no heap-content or whole rollback claim. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+point+setup+'''theorem sourceWholeRebuild_oldOwners {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  intro address role owned
  cases run with
  | rebuild setup seed loop returnTuple =>
    obtain ⟨controlsLive,setupFrame⟩ := setup_point live owned setup
    have controlsOwned := setupFrame.2.trans owned
    have seedFrame := sourceBackendSeed_existingOwnerFrame controlsLive controlsOwned seed
    have constructedOwned := seedFrame.2.trans controlsOwned
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have history := sourceRebuildWhile_history storage loop
    have loopOwned := maintainedHistory_oldOwners storage history address role constructedOwned
    exact (allocateOwned_old_frame (maintainedHistory_projection storage history).core.live
      loopOwned returnTuple).2.trans loopOwned

theorem sourceUfRebuild_dfsOldOwners {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  intro address role owned
  cases run with
  | rebuild rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have first := (allocateOwned_old_frame live owned rootList).2.trans owned
    have dfs : SourceWholeRebuildRun _ _ _ _ _ _ _ _ _ _ _ := .rebuild setup seed loop returnTuple
    have returned := sourceWholeRebuild_oldOwners (allocateOwned_live live rootList)
      (graphRegistry_allocate live registry rootList) dfs address role first
    simpa only [ownedTreeAttributeAssign_owners reverseWrite,ownedTreeAttributeAssign_owners intervalWrite,
      ownedTreeAttributeAssign_owners treeWrite] using returned

theorem sourceUfFallbackFailure_oldOwners {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse
      parents types lp forest order before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | failure dfs evaluated sweep =>
    have first := sourceUfRebuild_dfsOldOwners live registry dfs
    have storage := sourceUfRebuild_dfsStorage live registry callerOwned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    intro address role owned
    exact memory.owners address role (first address role owned)

end LNF.Reducible.DfsD3
'''
(f/'SourceUfFallbackRetainedOwners.lean').write_text(s)
