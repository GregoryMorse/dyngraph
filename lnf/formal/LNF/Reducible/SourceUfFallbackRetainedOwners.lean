module

public import LNF.Reducible.SourceUfFallbackChildReceiver
import LNF.Reducible.SourceRebuildOldTreeAttributes

public section

/-! Original ownership survives fresh DFS construction and the interrupted UF
    sweep. These frames retain captured child/interval row roles for restore;
    they make no heap-content or whole rollback claim. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private def PointFrame (before after : OwnedHeap) (address : Nat) : Prop :=
  after.heap address = before.heap address ∧ after.owners address = before.owners address

private theorem point_trans {a b c : OwnedHeap} {address : Nat}
    (first : PointFrame a b address) (last : PointFrame b c address) : PointFrame a c address :=
  ⟨last.1.trans first.1,last.2.trans first.2⟩

private theorem setup_point {before after : OwnedHeap}
    {sources graph allsources stack visited address : Nat} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners address = some role)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    StorageLive after ∧ PointFrame before after address := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have live1 := allocateOwned_live live filterList
    have frame1 := allocateOwned_old_frame live owned filterList
    have live2 := allocateOwned_live live1 concatenate
    have frame2 := point_trans frame1 (allocateOwned_old_frame live1 (frame1.2.trans owned) concatenate)
    have live3 := allocateOwned_live live2 initialTuple
    have frame3 := point_trans frame2 (allocateOwned_old_frame live2 (frame2.2.trans owned) initialTuple)
    have live4 := allocateOwned_live live3 initialStack
    have frame4 := point_trans frame3 (allocateOwned_old_frame live3 (frame3.2.trans owned) initialStack)
    exact ⟨allocateOwned_live live4 initialVisited,
      point_trans frame4 (allocateOwned_old_frame live4 (frame4.2.trans owned) initialVisited)⟩

theorem sourceWholeRebuild_oldOwners {before after : OwnedHeap}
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
