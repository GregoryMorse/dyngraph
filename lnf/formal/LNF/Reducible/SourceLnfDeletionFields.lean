module

public import LNF.Reducible.SourceLnfDeletionCallback
import LNF.Reducible.SourceDfsRestoreTargetFrames

public section

/-! Concrete backend payload/caller corollaries. All roles used below are
    derived from ordinary BEFORE storage and actual field/row reads. The
    callback may change LNF headers/types/counts and its private locals. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfDeletionFrame_dfsReads {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (frame : SourceLnfDeletionFrame before after) : DfsSnapshotReads after.heap tree children intervals reverse data := by
  have treeFrame := (frame _ _ storage.core.fields.owned trivial).1
  have attributes : ∀ name, readAttribute after.heap (.reference tree) name = readAttribute before.heap (.reference tree) name := by
    intro name
    simp only [readAttribute,treeFrame]
  obtain ⟨entries,order,typed⟩ := reads.treeTyped
  obtain ⟨parent,parentRead,parentTyped⟩ := reads.parentsData
  obtain ⟨roots,rootRead,rootTyped⟩ := reads.rootsData
  have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentRead
  have rootOwner := treeFieldRegistry_readOwner (role := .rootChildren) storage.core.fields (by decide) rootRead
  obtain ⟨clock⟩ := storage.core.clock
  have reverseOwner : before.owners reverse = some .reverseDictionary := by
    have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
    simpa [same] using clock.reverseOwned
  have childFrame : StoredRegionFrame before after RestoreChildrenRegion := by
    intro address role owned member
    apply frame address role owned
    cases role <;> simp_all [RestoreChildrenRegion,SourceLnfDeletionRegion]
  have intervalFrame : StoredRegionFrame before after RestoreIntervalsRegion := by
    intro address role owned member
    apply frame address role owned
    cases role <;> simp_all [RestoreIntervalsRegion,SourceLnfDeletionRegion]
  have levelFrame : StoredRegionFrame before after (fun role => role = .levelDictionary) := by
    intro address role owned member
    subst role
    exact frame _ _ owned trivial
  exact ⟨⟨entries,order,treeFrame.trans typed⟩,restoreChildren_dataFrame storage.core.children reads.childrenData childFrame,
    reads.childKeysUnique,reads.childKeysComplete,
    ⟨parent,(attributes "pred").trans parentRead,(frame _ _ parentOwner trivial).1.trans parentTyped⟩,
    ⟨roots,(attributes "root_succ").trans rootRead,(frame _ _ rootOwner trivial).1.trans rootTyped⟩,
    snapshotLevelReads_region (callerGraphStorage_successors storage) reads.levelData treeFrame levelFrame,
    restoreIntervals_dataFrame clock reads.intervalData intervalFrame,reads.intervalKeysUnique,reads.intervalKeysComplete,
    (frame _ _ reverseOwner trivial).1.trans reads.reverseData⟩

theorem sourceLnfDeletionCallbackRun_dfsReads {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {children reverse succ : Nat} {source target : Int} {forward : Bool} {moved : Value} {outcome : SourceLnfDeletionOutcome} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (run : SourceLnfDeletionCallbackRun capture layout source target forward moved before after outcome) :
    DfsSnapshotReads after.heap capture.tree children capture.overlay.intervals reverse data :=
  sourceLnfDeletionFrame_dfsReads storage reads (sourceLnfDeletionCallbackRun_result storage memory run).2.2

theorem sourceJointCallerMemory_deletion {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {forward : Bool} {moved : Value} {outcome : SourceLnfDeletionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceLnfDeletionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target forward moved before after outcome) : SourceJointCallerMemory after layout := by
  have result := sourceLnfDeletionCallbackRun_result memory.storage memory.lnf run
  have d := result.2.2 _ _ memory.dfsTuple.owned (by simp [SourceLnfDeletionRegion])
  have tuple := result.2.2 _ _ memory.tupleOwned (by simp [SourceLnfDeletionRegion])
  exact ⟨result.1,⟨d.2.trans memory.dfsTuple.owned,d.1.trans memory.dfsTuple.typed⟩,result.2.1,
    tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

theorem sourceLnfDeletionCallbackRun_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {forward : Bool} {moved : Value} {outcome : SourceLnfDeletionOutcome}
    (memory : SourceJointCallerMemory before layout) (domain : SourceCallerGraphDomain before layout)
    (run : SourceLnfDeletionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target forward moved before after outcome) : SourceCallerGraphDomain after layout :=
  graphPayloadFrame_callerGraphDomain memory domain (sourceLnfDeletionFrame_graph (sourceLnfDeletionCallbackRun_result memory.storage memory.lnf run).2.2)

end LNF.Reducible.DfsD3
