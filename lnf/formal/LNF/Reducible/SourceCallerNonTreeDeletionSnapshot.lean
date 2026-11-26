module

public import LNF.Reducible.SourceCallerNonTreeDeletionHistory
import LNF.Reducible.SourceDfsRestoreRegions

public section

/-! Six-field snapshot data through actual non-tree caller histories, followed
by the next literal capture. Owners derive from ordinary initial caller storage;
neither saved contents nor desired AFTER reads are premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem dfsSnapshotReads_treeClockFrames {before after : OwnedHeap}
    {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (trees : OwnedTreeFrame before after) (clocks : CallerClockPayloadFrame before after) :
    DfsSnapshotReads after.heap tree children intervals reverse data := by
  have attributes := ownedTreeFrame_attribute trees storage.fields.owned
  have pointerFrame : ∀ name role address, treePointerFieldRole name = some role →
      role.isTree = true →
      readAttribute before.heap (.reference tree) name = some (.reference address) →
      after.heap address = before.heap address := by
    intro name role address declared isTree read
    obtain ⟨actual,reference,owned⟩ := storage.fields.fields name role declared _ read
    have same : address = actual := Value.reference.inj reference
    subst actual
    exact (trees _ _ owned isTree).1
  obtain ⟨childAddress,entries,order,reference,typed,owned⟩ := storage.children.dictionary
  have same : children = childAddress := Value.reference.inj reference
  have childOwner : before.owners children = some .childDictionary := by
    simpa only [same] using owned
  have childData := snapshotDictionaryLists_region (region := fun role => role.isTree = true)
    reads.childrenData childOwner rfl
    (childRegistry_arrayRegistry storage.children) (fun _ => rfl) trees
  obtain ⟨clock⟩ := storage.clock
  have intervalSame : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have reverseSame : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have intervalOwner : before.owners intervals = some .intervalDictionary := by
    simpa only [intervalSame] using clock.intervalOwned
  have reverseOwner : before.owners reverse = some .reverseDictionary := by
    simpa only [reverseSame] using clock.reverseOwned
  have intervalData := snapshotDictionaryLists_region (region := CallerClockPayloadRegion)
    reads.intervalData intervalOwner
    (by simp [CallerClockPayloadRegion]) (timestampStorage_arrayRegistry clock reads.intervalData)
    (fun _ => by simp [CallerClockPayloadRegion]) clocks
  obtain ⟨parentAddress,parentRead,parentTyped⟩ := reads.parentsData
  have parentFrame := pointerFrame "pred" .parentDictionary parentAddress rfl rfl parentRead
  obtain ⟨rootAddress,rootRead,rootTyped⟩ := reads.rootsData
  have rootFrame := pointerFrame "root_succ" .rootChildren rootAddress rfl rfl rootRead
  have levelData : SnapshotLevelReads after.heap tree data.level := by
    cases level : data.level with
    | none =>
      have old : readAttribute before.heap (.reference tree) "use_depth" = some (.boolean false) := by
        simpa only [level,SnapshotLevelReads] using reads.levelData
      exact (attributes "use_depth").trans old
    | some payload =>
      rcases payload with ⟨values,keys⟩
      have old : readAttribute before.heap (.reference tree) "use_depth" = some (.boolean true) ∧
          ∃ address, readAttribute before.heap (.reference tree) "level" = some (.reference address) ∧
            before.heap address = some (.dictionary values keys) := by
        simpa only [level,SnapshotLevelReads] using reads.levelData
      obtain ⟨flag,address,field,dictionary⟩ := old
      exact ⟨(attributes "use_depth").trans flag,address,(attributes "level").trans field,
        (pointerFrame "level" .levelDictionary address rfl rfl field).trans dictionary⟩
  obtain ⟨treeEntries,treeOrder,treeTyped⟩ := reads.treeTyped
  exact ⟨⟨treeEntries,treeOrder,(trees _ _ storage.fields.owned rfl).1.trans treeTyped⟩,
    childData,reads.childKeysUnique,reads.childKeysComplete,
    ⟨parentAddress,(attributes "pred").trans parentRead,parentFrame.trans parentTyped⟩,
    ⟨rootAddress,(attributes "root_succ").trans rootRead,rootFrame.trans rootTyped⟩,
    levelData,intervalData,reads.intervalKeysUnique,reads.intervalKeysComplete,
    (clocks _ _ reverseOwner (by simp [CallerClockPayloadRegion])).1.trans reads.reverseData⟩

theorem sourceRedSeqNonTreeDeletionHistory_snapshotData {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {root : V} {C : Configuration V} {tree : HybridTree (Option V)} {parentAddress : Nat}
    {before after : OwnedHeap} {successors : Option V → List (Option V)}
    {deletions : List (V × V)} {data : DfsSnapshotPayload}
    (callerMemory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : HierarchyMemory before layout.children parentAddress tree)
    (reads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (parents : tree.parent = jungleSourceParent C.jungle)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors
      caller.intervals caller.reverse data)
    (history : SourceRedSeqNonTreeDeletionHistory layout caller root tree deletions before after) :
    DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors
      caller.intervals caller.reverse data := by
  have result := sourceRedSeqNonTreeDeletionHistory_hierarchyFields callerMemory different domain
    treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory reads
    parents edges onlyRoot history
  exact dfsSnapshotReads_treeClockFrames callerMemory.storage.core snapshotReads
    result.2.2.2.1 result.2.2.2.2.1

theorem sourceRedSeqNonTreeDeletionHistory_nextCapture {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {root : V} {C : Configuration V} {tree : HybridTree (Option V)} {parentAddress : Nat}
    {before after captured : OwnedHeap} {successors : Option V → List (Option V)}
    {deletions : List (V × V)} {data : DfsSnapshotPayload} {snapshot : DfsRestoreInputs} {tuple : Nat}
    (callerMemory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : HierarchyMemory before layout.children parentAddress tree)
    (reads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (parents : tree.parent = jungleSourceParent C.jungle)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors
      caller.intervals caller.reverse data)
    (history : SourceRedSeqNonTreeDeletionHistory layout caller root tree deletions before after)
    (capture : SourceDfsSnapshotRun caller.dfs.tree caller.dfs.successors
      caller.intervals caller.reverse after snapshot tuple captured) :
    DfsSnapshotContents captured.heap snapshot data ∧
      captured.heap tuple = some (.array (snapshotTupleValues snapshot)) := by
  have current := sourceRedSeqNonTreeDeletionHistory_snapshotData callerMemory different domain
    treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory reads
    parents edges onlyRoot snapshotReads history
  exact ⟨sourceDfsSnapshot_contents current capture,sourceDfsSnapshot_tupleContents capture⟩

end LNF.Reducible.DfsD3
