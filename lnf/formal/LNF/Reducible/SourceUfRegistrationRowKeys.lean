module

public import LNF.Reducible.SourceUfAddNodeMemory
import LNF.Reducible.SourceDfsOldRowKeys
import LNF.Reducible.SourceDfsRegisteredRowKeys

public section

/-! Complete literal UF registration derives the DFS key transition. Graph
+    dictionaries, loop metadata and DSU forest are separated by BEFORE native
+    owners; source reads/typing derive the intervening frames. Caller key-domain
+    coverage and enabled callbacks remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem backendRows_typed {state : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage state tree children intervals reverse graph) :
    (∃ entries order, state.heap children = some (.dictionary entries order)) ∧
    (∃ entries order, state.heap intervals = some (.dictionary entries order)) := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := storage.core.children.dictionary
  obtain ⟨clock⟩ := storage.core.clock
  exact ⟨⟨entries, order, by simpa only [Value.reference.inj reference] using typed⟩,
    ⟨clock.intervalEntries, clock.intervalOrder, by
      simpa only [Value.reference.inj clock.intervalReference] using clock.intervalHeap⟩⟩

private theorem graphStore_backendRowsFrame {before after : OwnedHeap}
    {tree children intervals reverse graph dictionary cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before dictionary)
    (run : SourceGraphCellStoreRun dictionary node cell [] before after) :
    after.heap children = before.heap children ∧ after.heap intervals = before.heap intervals := by
  have types := backendRows_typed storage
  have childOwned := childRegistry_dictionaryOwned storage.core.children
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwned : before.owners intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have childSeparate := storage_roles_separate before.owners children dictionary
    .childDictionary graphDictionaryRole childOwned registry.owned (by decide)
  have intervalSeparate := storage_roles_separate before.owners intervals dictionary
    .intervalDictionary graphDictionaryRole intervalOwned registry.owned (by decide)
  cases run with
  | store allocate assign =>
    obtain ⟨entries, order, typed⟩ := types.1
    obtain ⟨intervalEntries, intervalOrder, intervalTyped⟩ := types.2
    exact ⟨(dictionaryWrite_addressFrame assign childSeparate).trans
      (allocateOwned_existingObjects allocate children _ typed),
      (dictionaryWrite_addressFrame assign intervalSeparate).trans
      (allocateOwned_existingObjects allocate intervals _ intervalTyped)⟩

theorem sourceUfAddNode_dfsRowKeyTransition {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp forest : Nat}
    {node : Int} {parentRole typeRole : StorageRole}
    {lpEntries : String → Option Value} {lpOrder : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (parentChild : .childDictionary ≠ parentRole) (parentInterval : .intervalDictionary ≠ parentRole)
    (typeChild : .childDictionary ≠ typeRole) (typeInterval : .intervalDictionary ≠ typeRole)
    (lpTyped : before.heap lp = some (.attributes lpEntries lpOrder))
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    ∃ childCell intervalCell : Nat, ∀ key : Int,
      readSubscript after.heap (.reference children) (.integer key) =
        (if key = node then some (.reference childCell) else
          readSubscript before.heap (.reference children) (.integer key)) ∧
      readSubscript after.heap (.reference intervals) (.integer key) =
        (if key = node then some (.reference intervalCell) else
          readSubscript before.heap (.reference intervals) (.integer key)) := by
  cases run with
  | @add succState predState dfsState loopState made after succCell predCell childCell intervalCell succRead succ predRead pred treeRead intervalRead reverseRead dfs loops lpRead makeSet work =>
    have s1 := maintainedStorage_graphStore storage succ
    have p1 := sourceGraphCellStore_otherRegistry storage.core.live predRegistry succ
    have s2 := sourceUfGraphStore_otherMaintained s1 p1 pred
    have rows1 := graphStore_backendRowsFrame storage storage.graph succ
    have rows2 := graphStore_backendRowsFrame s1 p1 pred
    have childPrefix := rows2.1.trans rows1.1
    have intervalPrefix := rows2.2.trans rows1.2
    have h3 := sourceAddNodeDfs_history s2 dfs
    have s3 := maintainedHistory_projection s2 h3
    have o1 := (sourceGraphCellStore_liveOwners storage.core.live succ).2
    have o2 := (sourceGraphCellStore_liveOwners s1.core.live pred).2
    have o3 : ∀ address role, before.owners address = some role → dfsState.owners address = some role :=
      fun address role owned => maintainedHistory_oldOwners s2 h3 address role (o2 address role (o1 address role owned))
    have lp1 := graphCellStore_attributeFrame lpTyped succ
    have lp2 := graphCellStore_attributeFrame (lp1.trans lpTyped) pred
    have lp3 := maintainedHistory_anyAttributeFrame (lp2.trans (lp1.trans lpTyped)) h3
    have lpPrefix := lp3.trans (lp2.trans lp1)
    have fresh := sourceAddNodeDfs_rowKeys s2 dfs
    have rows3 := backendRows_typed s3
    have childOwned3 := childRegistry_dictionaryOwned s3.core.children
    obtain ⟨clock3⟩ := s3.core.clock
    have intervalOwned3 : dfsState.owners intervals = some .intervalDictionary := by
      simpa only [Value.reference.inj clock3.intervalReference] using clock3.intervalOwned
    cases loops with
    | @assign parentHeap typeHeap parentRead parentWrite typeRead typeWrite =>
      have parentChildFrame := dictionaryWrite_other_owner_frame (o3 _ _ parentOwned) childOwned3 parentChild parentWrite
      have parentIntervalFrame := dictionaryWrite_other_owner_frame (o3 _ _ parentOwned) intervalOwned3 parentInterval parentWrite
      have typeChildFrame := dictionaryWrite_other_owner_frame (o3 _ _ typeOwned) childOwned3 typeChild typeWrite
      have typeIntervalFrame := dictionaryWrite_other_owner_frame (o3 _ _ typeOwned) intervalOwned3 typeInterval typeWrite
      have loopChildFrame := typeChildFrame.trans parentChildFrame
      have loopIntervalFrame := typeIntervalFrame.trans parentIntervalFrame
      have lp4 := dictionaryMutation_attributeObjectFrame (lpPrefix.trans lpTyped) (dictionaryWrite_dictionaryMutation parentWrite)
      have lp5 := dictionaryMutation_attributeObjectFrame (lp4.trans (lpPrefix.trans lpTyped)) (dictionaryWrite_dictionaryMutation typeWrite)
      have lpFrame := lp5.trans (lp4.trans lpPrefix)
      have currentForest : sourceOfflineDsuForest typeHeap lp = some forest := by
        simpa only [sourceOfflineDsuForest, readAttribute, lpFrame] using forestRead
      have childSeparate := storage_roles_separate dfsState.owners children forest .childDictionary (.privateStorage 72)
        childOwned3 (o3 _ _ forestOwned) (by decide)
      have intervalSeparate := storage_roles_separate dfsState.owners intervals forest .intervalDictionary (.privateStorage 72)
        intervalOwned3 (o3 _ _ forestOwned) (by decide)
      obtain ⟨childEntries, childOrder, childTyped⟩ := rows3.1
      obtain ⟨intervalEntries, intervalOrder, intervalTyped⟩ := rows3.2
      have childTyped4 : typeHeap children = some (.dictionary childEntries childOrder) := loopChildFrame.trans childTyped
      have intervalTyped4 : typeHeap intervals = some (.dictionary intervalEntries intervalOrder) := loopIntervalFrame.trans intervalTyped
      have childNotForest : sourceOfflineDsuForest typeHeap lp ≠ some children := by
        rw [currentForest]; intro same; exact childSeparate (Option.some.inj same).symm
      have intervalNotForest : sourceOfflineDsuForest typeHeap lp ≠ some intervals := by
        rw [currentForest]; intro same; exact intervalSeparate (Option.some.inj same).symm
      have makeChildFrame := sourceUfMakeSetRun_existingFrame childTyped4 childNotForest makeSet
      have makeIntervalFrame := sourceUfMakeSetRun_existingFrame intervalTyped4 intervalNotForest makeSet
      cases work with
      | increment workRead write =>
        have workChildFrame := ufAttributeAssign_dictionaryFrame (makeChildFrame.trans childTyped4) write
        have workIntervalFrame := ufAttributeAssign_dictionaryFrame (makeIntervalFrame.trans intervalTyped4) write
        have childTail : after.heap children = dfsState.heap children :=
          workChildFrame.trans (makeChildFrame.trans loopChildFrame)
        have intervalTail : after.heap intervals = dfsState.heap intervals :=
          workIntervalFrame.trans (makeIntervalFrame.trans loopIntervalFrame)
        refine ⟨childCell, intervalCell, ?_⟩
        intro key
        by_cases same : key = node
        · subst key
          constructor
          · simpa only [readSubscript, childTail, ite_true] using fresh.1
          · simpa only [readSubscript, intervalTail, ite_true] using fresh.2
        · have old := sourceAddNodeDfs_oldRowKeys s2 same dfs
          constructor
          · simpa only [readSubscript, childTail, childPrefix, same, ite_false] using old.1
          · simpa only [readSubscript, intervalTail, intervalPrefix, same, ite_false] using old.2

end LNF.Reducible.DfsD3
