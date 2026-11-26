from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceRebuildOldTreeAttributes.lean')
p.write_text('''import LNF.Reducible.SourceUfRebuildDfsResult

/-! Existing tree attributes survive the fresh native rebuild, including the
    caller's three result assignments. This is the finite receiver-frame
    dependency for fallback restoration, not a whole-helper rollback theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private def PointFrame (before after : OwnedHeap) (address : Nat) : Prop :=
  after.heap address = before.heap address ∧ after.owners address = before.owners address

private theorem point_trans {a b c : OwnedHeap} {address : Nat}
    (first : PointFrame a b address) (last : PointFrame b c address) : PointFrame a c address :=
  ⟨last.1.trans first.1,last.2.trans first.2⟩

private theorem assign_point {before after : OwnedHeap} {tree address : Nat}
    {name : String} {value : Value} (different : address ≠ tree)
    (run : ownedTreeAttributeAssign before tree name value = some after) :
    PointFrame before after address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap tree <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  exact ⟨treeAttributeAssign_other typed (ownedTreeAttributeAssign_heapRun run) different,
    by rw [ownedTreeAttributeAssign_owners run]⟩

private theorem constructor_point {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {address : Nat} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners address = some role)
    (run : SourceTreeConstructorRun layout root check depth before after) :
    PointFrame before after address := by
  cases run with
  | @create self rooted children parented succeeded predicated leveled checked flagged listed _
      allocateSelf virtualRoot childRhs parentRhs successorField parentField level checkField depthField rootList rootField =>
    have different : address ≠ layout.tree := by
      obtain ⟨object,typed⟩ := live address role owned
      intro same
      rw [same,allocateOwned_fresh allocateSelf] at typed
      cases typed
    have selfLive := allocateOwned_live live allocateSelf
    have selfFrame : PointFrame before self address := allocateOwned_old_frame live owned allocateSelf
    have rootedLive := ownedTreeAttributeAssign_live selfLive virtualRoot
    have rootedFrame := point_trans selfFrame (assign_point different virtualRoot)
    obtain ⟨childRegistry,childrenLive⟩ := rootChildDictionary_registry rootedLive childRhs
    have childrenFrame : PointFrame before children address := by
      cases childRhs with
      | create list dict =>
        have first := allocateOwned_old_frame rootedLive (rootedFrame.2.trans owned) list
        have second := allocateOwned_old_frame (allocateOwned_live rootedLive list)
          (first.2.trans (rootedFrame.2.trans owned)) dict
        exact point_trans rootedFrame (point_trans first second)
    have parentedLive := allocateOwned_live childrenLive parentRhs
    have parentedFrame := point_trans childrenFrame
      (allocateOwned_old_frame childrenLive (childrenFrame.2.trans owned) parentRhs)
    have succeededLive := ownedTreeAttributeAssign_live parentedLive successorField
    have succeededFrame := point_trans parentedFrame (assign_point different successorField)
    have predicatedLive := ownedTreeAttributeAssign_live succeededLive parentField
    have predicatedFrame := point_trans succeededFrame (assign_point different parentField)
    have levelResult : StorageLive leveled ∧ PointFrame before leveled address := by
      cases level with
      | disabled => exact ⟨predicatedLive,predicatedFrame⟩
      | enabled allocate assign =>
        have allocatedLive := allocateOwned_live predicatedLive allocate
        have allocatedFrame := point_trans predicatedFrame
          (allocateOwned_old_frame predicatedLive (predicatedFrame.2.trans owned) allocate)
        exact ⟨ownedTreeAttributeAssign_live allocatedLive assign,
          point_trans allocatedFrame (assign_point different assign)⟩
    have checkedLive := ownedTreeAttributeAssign_live levelResult.1 checkField
    have checkedFrame := point_trans levelResult.2 (assign_point different checkField)
    have flaggedLive := ownedTreeAttributeAssign_live checkedLive depthField
    have flaggedFrame := point_trans checkedFrame (assign_point different depthField)
    have listedFrame := point_trans flaggedFrame
      (allocateOwned_old_frame flaggedLive (flaggedFrame.2.trans owned) rootList)
    exact point_trans listedFrame (assign_point different rootField)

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

theorem sourceBackendSeed_existingOwnerFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    {intervals reverse address : Nat} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners address = some role)
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | seed tree clock =>
    have treeFrame := constructor_point live owned tree
    have treeLive := (sourceTreeConstructor_registry live tree).2
    cases clock with
    | dictionaries interval rev =>
      have intervalFrame := allocateOwned_old_frame treeLive (treeFrame.2.trans owned) interval
      have revFrame := allocateOwned_old_frame (allocateOwned_live treeLive interval)
        (intervalFrame.2.trans (treeFrame.2.trans owned)) rev
      exact point_trans treeFrame (point_trans intervalFrame revFrame)

theorem sourceWholeRebuild_existingAttributeFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse address : Nat} {role : StorageRole}
    {order : Option Nat} {entries : String → Option Value} {attributeOrder : List String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.attributes entries attributeOrder))
    (owned : before.owners address = some role)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    obtain ⟨controlsLive,setupFrame⟩ := setup_point live owned setup
    have controlsOwned := setupFrame.2.trans owned
    have seedFrame := sourceBackendSeed_existingOwnerFrame controlsLive controlsOwned seed
    have constructedOwned := seedFrame.2.trans controlsOwned
    have constructedTyped := seedFrame.1.trans (setupFrame.1.trans typed)
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have history := sourceRebuildWhile_history storage loop
    have loopAt := maintainedHistory_observerAttributeFrame constructedTyped history
    have loopOwned := maintainedHistory_oldOwners storage history address _ constructedOwned
    have loopStorage := maintainedHistory_projection storage history
    have returnAt := allocateOwned_old_frame loopStorage.core.live loopOwned returnTuple
    exact ⟨returnAt.1.trans (loopAt.trans (seedFrame.1.trans setupFrame.1)),
      returnAt.2.trans (loopOwned.trans owned.symm)⟩

theorem sourceUfRebuild_oldTreeAttributeFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse address token : Nat}
    {order : Option Nat} {entries : String → Option Value} {attributeOrder : List String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.attributes entries attributeOrder))
    (owned : before.owners address = some .treeAttributes)
    (callerOwned : before.owners self = some (.privateStorage token))
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  have different : address ≠ self := storage_roles_separate _ address self _ _ owned callerOwned (by simp)
  cases run with
  | rebuild rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have allocationFrame := allocateOwned_old_frame live owned rootList
    have dfs : SourceWholeRebuildRun _ _ _ _ _ _ _ _ _ _ _ := .rebuild setup seed loop returnTuple
    have dfsFrame := sourceWholeRebuild_existingAttributeFrame (allocateOwned_live live rootList)
      (graphRegistry_allocate live registry rootList) (allocationFrame.1.trans typed)
      (allocationFrame.2.trans owned) dfs
    exact point_trans (point_trans allocationFrame dfsFrame)
      (point_trans (point_trans (assign_point different treeWrite)
        (assign_point different intervalWrite)) (assign_point different reverseWrite))

end LNF.Reducible.DfsD3
''')
