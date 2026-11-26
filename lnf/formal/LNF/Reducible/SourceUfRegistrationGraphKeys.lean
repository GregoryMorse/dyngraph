module

public import LNF.Reducible.SourceUfRegistrationRowKeys
import LNF.Reducible.SourceDfsCallerGraphNodes

public section

/-! Complete native UF registration graph dictionary lookup transition.
    All intervening frames follow from BEFORE owners, native typing and runs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfAddNode_graphKeyTransition {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp forest : Nat}
    {node : Int} {parentRole typeRole : StorageRole}
    {lpEntries : String → Option Value} {lpOrder : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (different : successors ≠ predecessors)
    (parentGraph : graphDictionaryRole ≠ parentRole)
    (typeGraph : graphDictionaryRole ≠ typeRole)
    (lpTyped : before.heap lp = some (.attributes lpEntries lpOrder))
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    ∃ succCell predCell : Nat, ∀ key : Int,
      readSubscript after.heap (.reference successors) (.integer key) =
        (if key = node then some (.reference succCell) else
          readSubscript before.heap (.reference successors) (.integer key)) ∧
      readSubscript after.heap (.reference predecessors) (.integer key) =
        (if key = node then some (.reference predCell) else
          readSubscript before.heap (.reference predecessors) (.integer key)) := by
  cases run with
  | @add succState predState dfsState loopState made after succCell predCell childCell intervalCell succRead succ predRead pred treeRead intervalRead reverseRead dfs loops lpRead makeSet work =>
    have s1 := maintainedStorage_graphStore storage succ
    have p1 := sourceGraphCellStore_otherRegistry storage.core.live predRegistry succ
    have s2 := sourceUfGraphStore_otherMaintained s1 p1 pred
    obtain ⟨succEntries, succOrder, succTyped⟩ := storage.graph.typed
    obtain ⟨predEntries, predOrder, predTyped⟩ := predRegistry.typed
    have first := sourceGraphCellStore_dictionaryData succTyped succ
    have predPrefix := sourceGraphCellStore_otherDictionaryFrame predTyped (Ne.symm different) succ
    have second := sourceGraphCellStore_dictionaryData (predPrefix.trans predTyped) pred
    have succPrefix := sourceGraphCellStore_otherDictionaryFrame first.1 different pred
    have dfsPrivate := sourceAddNodeDfs_privateFrame s2 dfs
    have succDfs := dfsPrivate successors 5 s2.graph.owned
    have h3 := sourceAddNodeDfs_history s2 dfs
    have s3 := maintainedHistory_projection s2 h3
    have o1 := (sourceGraphCellStore_liveOwners storage.core.live succ).2
    have o2 := (sourceGraphCellStore_liveOwners s1.core.live pred).2
    have o3 : ∀ address role, before.owners address = some role → dfsState.owners address = some role :=
      fun address role owned => maintainedHistory_oldOwners s2 h3 address role (o2 address role (o1 address role owned))
    have predOwned2 := o2 _ _ p1.owned
    have predDfs := dfsPrivate predecessors 5 predOwned2
    have succOwned3 := succDfs.2.trans s2.graph.owned
    have predOwned3 := predDfs.2.trans predOwned2
    have succTyped3 := succDfs.1.trans (succPrefix.trans first.1)
    have predTyped3 := predDfs.1.trans second.1
    have lp1 := graphCellStore_attributeFrame lpTyped succ
    have lp2 := graphCellStore_attributeFrame (lp1.trans lpTyped) pred
    have lp3 := maintainedHistory_anyAttributeFrame (lp2.trans (lp1.trans lpTyped)) h3
    have lpPrefix := lp3.trans (lp2.trans lp1)
    cases loops with
    | @assign parentHeap typeHeap parentRead parentWrite typeRead typeWrite =>
      have parentSuccFrame := dictionaryWrite_other_owner_frame (o3 _ _ parentOwned) succOwned3 parentGraph parentWrite
      have parentPredFrame := dictionaryWrite_other_owner_frame (o3 _ _ parentOwned) predOwned3 parentGraph parentWrite
      have typeSuccFrame := dictionaryWrite_other_owner_frame (o3 _ _ typeOwned) succOwned3 typeGraph typeWrite
      have typePredFrame := dictionaryWrite_other_owner_frame (o3 _ _ typeOwned) predOwned3 typeGraph typeWrite
      have loopSuccFrame := typeSuccFrame.trans parentSuccFrame
      have loopPredFrame := typePredFrame.trans parentPredFrame
      have lp4 := dictionaryMutation_attributeObjectFrame (lpPrefix.trans lpTyped) (dictionaryWrite_dictionaryMutation parentWrite)
      have lp5 := dictionaryMutation_attributeObjectFrame (lp4.trans (lpPrefix.trans lpTyped)) (dictionaryWrite_dictionaryMutation typeWrite)
      have lpFrame := lp5.trans (lp4.trans lpPrefix)
      have currentForest : sourceOfflineDsuForest typeHeap lp = some forest := by
        simpa only [sourceOfflineDsuForest, readAttribute, lpFrame] using forestRead
      have succSeparate := storage_roles_separate dfsState.owners successors forest graphDictionaryRole (.privateStorage 72)
        succOwned3 (o3 _ _ forestOwned) (by decide)
      have predSeparate := storage_roles_separate dfsState.owners predecessors forest graphDictionaryRole (.privateStorage 72)
        predOwned3 (o3 _ _ forestOwned) (by decide)
      have succTyped4 := loopSuccFrame.trans succTyped3
      have predTyped4 := loopPredFrame.trans predTyped3
      have succNotForest : sourceOfflineDsuForest typeHeap lp ≠ some successors := by
        rw [currentForest]; intro same; exact succSeparate (Option.some.inj same).symm
      have predNotForest : sourceOfflineDsuForest typeHeap lp ≠ some predecessors := by
        rw [currentForest]; intro same; exact predSeparate (Option.some.inj same).symm
      have makeSuccFrame := sourceUfMakeSetRun_existingFrame succTyped4 succNotForest makeSet
      have makePredFrame := sourceUfMakeSetRun_existingFrame predTyped4 predNotForest makeSet
      cases work with
      | increment workRead write =>
        have workSuccFrame := ufAttributeAssign_dictionaryFrame (makeSuccFrame.trans succTyped4) write
        have workPredFrame := ufAttributeAssign_dictionaryFrame (makePredFrame.trans predTyped4) write
        have succFinal := workSuccFrame.trans (makeSuccFrame.trans (loopSuccFrame.trans succTyped3))
        have predFinal := workPredFrame.trans (makePredFrame.trans (loopPredFrame.trans predTyped3))
        refine ⟨succCell, predCell, ?_⟩
        intro key
        constructor
        · simp only [readSubscript, succFinal, succTyped]
        · simp only [readSubscript, predFinal, predTyped]

end LNF.Reducible.DfsD3
