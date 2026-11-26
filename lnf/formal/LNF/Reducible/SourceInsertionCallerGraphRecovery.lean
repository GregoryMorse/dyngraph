module

public import LNF.Reducible.SourceRedSeqInsertionCaller

public section

/-! Actual separated insertion/withdrawal recovery, including full DFS/LNF
    probe, restore and enabled mutable crosscheck. Original graph dictionaries
    and all graph-owned memberships recover BEFORE cleanup on absent-before
    edge inputs. Registration/key/node/clock inverse is a separate clause.
    Every intervening graph frame/current interface is DERIVED from the run. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceNativeGraphSetRun_reverseNonSetFrame {method : NativeGraphSetMethod} {heap after : Heap}
    {receiver : Value} {value : Int} (run : SourceNativeGraphSetRun method heap receiver value after) : NonSetHeapFrame after heap := by
  rcases sourceNativeGraphSetRun_primitive run with same | mutation
  · rw [same]
    exact fun _ _ _ _ => rfl
  · cases mutation with
    | @change cell previous current actual =>
      intro address object typed nonSet
      have different : address ≠ cell := by
        intro same
        rw [same] at typed
        have setObject : object = .set current := Option.some.inj (typed.symm.trans (replaceObject_at _ _ _))
        rw [setObject] at nonSet
        exact nonSet
      exact (replaceObject_other _ _ _ _ different).symm

theorem sourceCallerEdgeRun_reverseNonSetFrame {before after : OwnedHeap} {method : NativeGraphSetMethod}
    {succ pred : Nat} {x y : Int} (run : SourceCallerEdgeRun method succ pred x y before after) : NonSetHeapFrame after.heap before.heap := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    have first := sourceNativeGraphSetRun_reverseNonSetFrame successorCall
    have second := sourceNativeGraphSetRun_reverseNonSetFrame predecessorCall
    intro address object typed nonSet
    have last := second _ _ typed nonSet
    exact (first _ _ (last.trans typed) nonSet).trans last

theorem sourceCallerEdgeRun_beforeDfsReads {before after : OwnedHeap} {method : NativeGraphSetMethod}
    {succ pred tree children intervals reverse : Nat} {x y : Int} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads after.heap tree children intervals reverse data)
    (run : SourceCallerEdgeRun method succ pred x y before after) : DfsSnapshotReads before.heap tree children intervals reverse data :=
  dfsSnapshotReads_nonSetFrame reads (sourceCallerEdgeRun_reverseNonSetFrame run)

theorem sourceRedSeqInsertionRollbackRun_beforeReads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {data : DfsSnapshotPayload}
    (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) :
    DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data := by
  cases run with
  | rollback reads probe restore crosscheck withdraw => exact reads

theorem sourceRedSeqInsertionRollbackRun_graphPrefix {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) :
    ∃ checked, GraphPayloadFrame before checked ∧ SourceJointCallerMemory checked layout ∧
      SourceCallerEdgeRun .remove layout.successors layout.predecessors source target checked after := by
  cases run with
  | rollback reads probe restore crosscheck withdraw =>
    obtain ⟨restored,restoredReads,restoredTree,restoredGraph,restoredPayload⟩ :=
      sourceRedSeqInsertionProbeRestore_data memory reads probe restore
    have checked := sourceCrosscheckInsertionRun_data restored.storage restoredReads crosscheck
    have checkedMemory := (sourceJointCallerMemory_insertionCrosscheck restored restoredReads crosscheck).1
    exact ⟨_,graphPayloadFrame_trans restoredGraph checked.2.2.1,checkedMemory,withdraw⟩

theorem sourceRedSeqInsertionRollbackRun_graphDictionaries {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) :
    after.heap layout.successors = before.heap layout.successors ∧
      after.heap layout.predecessors = before.heap layout.predecessors := by
  obtain ⟨checked,frame,current,withdraw⟩ := sourceRedSeqInsertionRollbackRun_graphPrefix memory run
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have succFrame := (frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact ⟨(sourceCallerEdgeRun_dictionaryFrame (succFrame.trans succTyped) withdraw).trans succFrame,
    (sourceCallerEdgeRun_dictionaryFrame (predFrame.trans predTyped) withdraw).trans predFrame⟩

theorem sourceRedSeqInsertionRollbackRun_graphMembership {before inserted after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {data : DfsSnapshotPayload} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout)
    (successorRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target before inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target data inserted after) :
    ∀ address, before.owners address = some graphSuccessorRole →
      nativeSetMembers after.heap address = nativeSetMembers before.heap address := by
  have insertedMemory := sourceJointCallerMemory_edge memory insert
  obtain ⟨checked,frame,current,withdraw⟩ := sourceRedSeqInsertionRollbackRun_graphPrefix insertedMemory rollback
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have insertSucc := sourceCallerEdgeRun_dictionaryFrame succTyped insert
  have insertPred := sourceCallerEdgeRun_dictionaryFrame predTyped insert
  have checkedSucc := (frame _ _ insertedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have checkedPred := (frame _ _ insertedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have currentSucc : readSubscript checked.heap (.reference layout.successors) (.integer source) = some (.reference successor) := by
    simpa only [readSubscript,checkedSucc,insertSucc] using successorRead
  have currentPred : readSubscript checked.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor) := by
    simpa only [readSubscript,checkedPred,insertPred] using predecessorRead
  have insertedMembership := sourceCallerEdgeRun_membership memory.storage successorRead predecessorRead insert
  have finalMembership := sourceCallerEdgeRun_membership current.storage currentSucc currentPred (sourceCallerEdgeRemove_asDiscard withdraw)
  have cancelled := nativeGraphSetUpdate_add_discard_cancel
    (previous := nativeSetMembers before.heap) (successor := successor) (predecessor := predecessor) (x := source) (y := target)
    (by simp [nativeSetMembers,successorAbsent]) (by simp [nativeSetMembers,predecessorAbsent])
  rw [← insertedMembership] at cancelled
  intro address owned
  have insertedOwned : inserted.owners address = some graphSuccessorRole := by
    rw [sourceCallerEdgeRun_owners insert]
    exact owned
  have heapFrame := (frame address graphSuccessorRole insertedOwned (by simp [GraphPayloadRegion,graphSuccessorRole])).1
  have atAddress : nativeSetMembers checked.heap address = nativeSetMembers inserted.heap address := by
    funext candidate
    simp only [nativeSetMembers,nativeIntSetContains,heapFrame]
  have replacement : nativeGraphSetUpdate .discard predecessor source
      (nativeGraphSetUpdate .discard successor target (nativeSetMembers checked.heap)) address =
      nativeGraphSetUpdate .discard predecessor source
      (nativeGraphSetUpdate .discard successor target (nativeSetMembers inserted.heap)) address := by
    funext candidate
    simp only [nativeGraphSetUpdate]
    rw [atAddress]
  exact (congrArg (fun membership => membership address) finalMembership).trans
    (replacement.trans (congrArg (fun membership => membership address) cancelled))

theorem sourceRedSeqInsertionRollbackRun_beforeEdgeData {before inserted after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target before inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target data inserted after) :
    SourceJointCallerMemory after layout ∧ DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors := by
  have insertedMemory := sourceJointCallerMemory_edge memory insert
  have result := sourceRedSeqInsertionRollbackRun_result insertedMemory rollback
  obtain ⟨entries,order,typed⟩ := reads.treeTyped
  have insertTree := sourceCallerEdgeRun_nonSetFrame insert _ _ typed trivial
  have insertLnf := sourceLnfStateMemory_payloadFrame memory.lnf (sourceCallerEdgeRun_snapshotFrame memory.storage insert)
  have dictionaries := sourceRedSeqInsertionRollbackRun_graphDictionaries insertedMemory rollback
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  exact ⟨result.1,result.2.1,result.2.2.1.trans insertTree,sourceLnfStateFrame_trans insertLnf result.2.2.2,
    dictionaries.1.trans (sourceCallerEdgeRun_dictionaryFrame succTyped insert),
    dictionaries.2.trans (sourceCallerEdgeRun_dictionaryFrame predTyped insert)⟩

theorem sourceRedSeqInsertionRun_rejectedRegisteredData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ registered withdrawn data,
      SourceCallerInsertionRegisterLoop layout [source,target] before registered ∧
      SourceCallerInsertionCleanupLoop layout [source,target] withdrawn after ∧
      DfsSnapshotReads registered.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsSnapshotReads withdrawn.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      withdrawn.heap layout.dfs.tree = registered.heap layout.dfs.tree ∧ SourceLnfStateFrame registered withdrawn layout.lnf ∧
      withdrawn.heap layout.successors = registered.heap layout.successors ∧ withdrawn.heap layout.predecessors = registered.heap layout.predecessors ∧
      (∀ successor predecessor,
        readSubscript registered.heap (.reference layout.successors) (.integer source) = some (.reference successor) →
        readSubscript registered.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor) →
        nativeIntSetContains registered.heap (.reference successor) target = some false →
        nativeIntSetContains registered.heap (.reference predecessor) source = some false →
        ∀ address, registered.owners address = some graphSuccessorRole →
          nativeSetMembers withdrawn.heap address = nativeSetMembers registered.heap address) := by
  obtain ⟨registered,inserted,withdrawn,data,register,insert,rollback,cleanup⟩ := sourceRedSeqInsertionRun_rejectedTrace run rejected
  have current := sourceCallerInsertionRegisterLoop_memory memory register
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData current reads insert rollback
  exact ⟨registered,withdrawn,data,register,cleanup,reads,restored.2.1,restored.2.2.1,restored.2.2.2.1,
    restored.2.2.2.2.1,restored.2.2.2.2.2,fun successor predecessor succRead predRead succAbsent predAbsent =>
      sourceRedSeqInsertionRollbackRun_graphMembership current succRead predRead succAbsent predAbsent insert rollback⟩

end LNF.Reducible.DfsD3
