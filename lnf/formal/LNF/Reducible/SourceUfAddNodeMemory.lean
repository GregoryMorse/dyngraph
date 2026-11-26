module

public import LNF.Reducible.SourceUfLoopRegistrationMemory

public section

/-! Complete literal UF add_node source order. Intermediate ownership, native
    receiver typing and live storage are derived from BEFORE storage and runs.
    Default DFS flags remain the existing SourceAddNodeDfsRun domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem maintainedHistory_anyAttributeFrame {before after : OwnedHeap} {tree children intervals reverse graph address : Nat}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | allocate head tail ih =>
    have frame := allocateOwned_existingObjects head _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | childStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | intervalStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | array head tail ih =>
    have frame := arrayMutation_attributes _ _ head _ _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | set head tail ih =>
    have frame := setMutation_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | graphStore head tail ih =>
    have frame := graphCellStore_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | graphDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | childDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | intervalDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | otherWrite dictionary owned allowed head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryWrite_dictionaryMutation head)
    exact (ih (frame.trans typed)).trans frame
  | otherDelete dictionary owned allowed head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame

theorem sourceUfGraphStore_otherMaintained {before after : OwnedHeap}
    {tree children intervals reverse graph target cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (other : GraphCellRegistry before target)
    (run : SourceGraphCellStoreRun target node cell [] before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  have changed := maintainedStorage_graphStore (show MaintainedBackendStorage before tree children intervals reverse target from ⟨storage.core,other⟩) run
  exact ⟨changed.core,sourceGraphCellStore_otherRegistry storage.core.live storage.graph run⟩

theorem sourceUfMakeSetRun_oldOwners {before after : OwnedHeap} {lp : Nat} {node : Int}
    (live : StorageLive before) (run : SourceUfMakeSetRun lp node before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role := by
  cases run with
  | present => exact fun _ _ owned => owned
  | insert beforeRead absent item forestRead write =>
    exact fun address role owned => (sourceOfflineDsuItemRun_oldOwners live item address role owned).trans owned

inductive SourceUfAddNodeRun (self successors predecessors tree children intervals reverse parents types lp : Nat)
    (node : Int) : OwnedHeap → OwnedHeap → Prop
  | add {before succState predState dfsState loopState made after : OwnedHeap}
      {succCell predCell childCell intervalCell : Nat}
      (succRead : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
      (succ : SourceGraphCellStoreRun successors node succCell [] before succState)
      (predRead : readAttribute succState.heap (.reference self) "pred" = some (.reference predecessors))
      (pred : SourceGraphCellStoreRun predecessors node predCell [] succState predState)
      (treeRead : readAttribute predState.heap (.reference self) "dfs_tree" = some (.reference tree))
      (intervalRead : readAttribute predState.heap (.reference self) "dfs_int" = some (.reference intervals))
      (reverseRead : readAttribute predState.heap (.reference self) "dfs_revint" = some (.reference reverse))
      (dfs : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell predState dfsState)
      (loops : SourceUfLoopRegistrationRun self parents types node dfsState loopState)
      (lpRead : readAttribute loopState.heap (.reference self) "lp" = some (.reference lp))
      (makeSet : SourceUfMakeSetRun lp node loopState made)
      (work : SourceUfRegistrationWorkRun self made after) :
      SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after

theorem sourceUfAddNode_savedMemoryFrame {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp forest : Nat}
    {node : Int} {parentRole typeRole selfRole : StorageRole} {saved : UfInsertionSaved}
    {fields : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (selfOwned : before.owners self = some selfRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole)
    (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion selfRole)
    (lpTyped : before.heap lp = some (.attributes fields order))
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (memory : UfInsertionSavedMemory before saved)
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    UfInsertionSavedMemory after saved := by
  cases run with
  | add succRead succ predRead pred treeRead intervalRead reverseRead dfs loops lpRead makeSet work =>
    have s1 := maintainedStorage_graphStore storage succ
    have p1 := sourceGraphCellStore_otherRegistry storage.core.live predRegistry succ
    have s2 := sourceUfGraphStore_otherMaintained s1 p1 pred
    have m1 := sourceUfGraphRegister_savedMemoryFrame storage.core.live storage.graph.owned memory succ
    have m2 := sourceUfGraphRegister_savedMemoryFrame s1.core.live p1.owned m1 pred
    have m3 := sourceAddNodeDfs_savedMemoryFrame s2 m2 dfs
    have h3 := sourceAddNodeDfs_history s2 dfs
    have s3 := maintainedHistory_projection s2 h3
    have o1 := (sourceGraphCellStore_liveOwners storage.core.live succ).2
    have o2 := (sourceGraphCellStore_liveOwners s1.core.live pred).2
    have o3 : ∀ address role, before.owners address = some role → _ :=
      fun address role owned => maintainedHistory_oldOwners s2 h3 address role (o2 address role (o1 address role owned))
    have m4 := sourceUfLoopRegistration_savedMemoryFrame (o3 _ _ parentOwned) (o3 _ _ typeOwned)
      parentExcluded typeExcluded m3 loops
    have lp1 := graphCellStore_attributeFrame lpTyped succ
    have lp2 := graphCellStore_attributeFrame (lp1.trans lpTyped) pred
    have lp3 := maintainedHistory_anyAttributeFrame (lp2.trans (lp1.trans lpTyped)) h3
    have lpBefore := lp3.trans (lp2.trans lp1)
    cases loops with
    | @assign parentHeap typeHeap parentRead parentWrite typeRead typeWrite =>
      have live4 := dictionaryWrite_storageLive (dictionaryWrite_storageLive s3.core.live parentWrite) typeWrite
      have lp4 := dictionaryMutation_attributeObjectFrame (lpBefore.trans lpTyped) (dictionaryWrite_dictionaryMutation parentWrite)
      have lp5 := dictionaryMutation_attributeObjectFrame (lp4.trans (lpBefore.trans lpTyped)) (dictionaryWrite_dictionaryMutation typeWrite)
      have lpFrame := lp5.trans (lp4.trans lpBefore)
      have currentForest : sourceOfflineDsuForest typeHeap lp = some forest := by
        simpa only [sourceOfflineDsuForest,readAttribute,lpFrame] using forestRead
      have m5 := sourceUfMakeSetRun_savedMemoryFrame live4 currentForest (o3 _ _ forestOwned) m4 makeSet
      exact sourceUfRegistrationWork_savedMemoryFrame
        (sourceUfMakeSetRun_oldOwners live4 makeSet _ _ (o3 _ _ selfOwned)) selfExcluded m5 work

end LNF.Reducible.DfsD3
