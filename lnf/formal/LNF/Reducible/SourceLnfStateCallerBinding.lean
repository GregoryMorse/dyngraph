module

public import LNF.Reducible.SourceLnfCallerPayload

public section

/-! Initialize LNF in the SAME heap as ordinary before DFS/graph storage;
    current caller metadata, exact LNF slot operands and rejection protection
    follow actual allocations/writes. This does not derive every caller's
    DFS/graph constructor/update history or its separate d tuple provenance. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfPrivateMemory_callerStorage {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (memory : SourceOfflinePrivateMemory before after) : CallerGraphStorage after tree children intervals reverse succ pred := by
  have graphFrame : GraphPayloadFrame before after := by
    intro address role owned member
    obtain ⟨object,typed⟩ := storage.core.live address role owned
    exact ⟨memory.objects _ _ typed,(memory.owners _ _ owned).trans owned.symm⟩
  obtain ⟨clock⟩ := storage.core.clock
  exact ⟨⟨memory.live,sourceLnfTreeFields_afterFrame storage.core.fields memory.objects memory.owners,
    sourceLnfChildren_afterFrame storage.core.children memory.objects memory.owners,
    ⟨sourceLnfClock_afterFrame clock memory.objects memory.owners⟩⟩,
    graphPayloadFrame_registry storage.successors graphFrame,graphPayloadFrame_registry storage.predecessors graphFrame⟩

theorem sourceLnfInitRootRun_callerStorage {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {layout : SourceLnfStateLayout} {root : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceLnfInitRootRun layout root before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout :=
  ⟨sourceLnfPrivateMemory_callerStorage storage (sourceLnfInitRootRun_privateMemory storage.core.live run),
    sourceLnfInitRootRun_memory storage.core.live run⟩

@[expose] def sourceLnfCallOperands (heap : Heap) (tuple : Nat) : Option (Nat × Nat × Nat) := do
  let .reference counts ← readSubscript heap (.reference tuple) (.integer 0) | none
  let .reference headers ← readSubscript heap (.reference tuple) (.integer 1) | none
  let .reference types ← readSubscript heap (.reference tuple) (.integer 2) | none
  pure (counts,headers,types)

theorem sourceLnfStateMemory_callOperands {state : OwnedHeap} {layout : SourceLnfStateLayout}
    (memory : SourceLnfStateMemory state layout) : sourceLnfCallOperands state.heap layout.tuple = some (layout.counts,layout.headers,layout.types) := by
  obtain ⟨counts,headers,types,entries⟩ := sourceLnfStateMemory_tupleReads memory
  simp [sourceLnfCallOperands,counts,headers,types]

@[expose] def sourceLnfStateCapture (layout : SourceLnfStateLayout) (capture : SourceLnfClosureCapture) : SourceLnfClosureCapture :=
  {capture with overlay := {capture.overlay with headers := layout.headers}}

@[expose] def sourceLnfStateArguments (layout : SourceLnfStateLayout) (args : SourceLnfDeletionArguments) : SourceLnfDeletionArguments :=
  {args with counts := layout.counts,types := layout.types}

theorem sourceLnfStateCallerOperands {state : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments}
    (memory : SourceLnfStateMemory state layout) :
    sourceLnfCallOperands state.heap layout.tuple = some ((sourceLnfStateArguments layout args).counts,
      (sourceLnfStateCapture layout capture).overlay.headers,(sourceLnfStateArguments layout args).types) :=
  sourceLnfStateMemory_callOperands memory

theorem sourceLnfInitRootDeletionReject_originalFields {before initialized after : OwnedHeap} {layout : SourceLnfStateLayout}
    {root : Int} {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments} {children reverse succ : Nat}
    {data : DfsSnapshotPayload} {outcome : SourceRedSeqRejectionOutcome}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (init : SourceLnfInitRootRun layout root before initialized)
    (reject : SourceRedSeqDeletionRejectRun (sourceLnfStateCapture layout capture) (sourceLnfStateArguments layout args)
      children reverse succ initialized after outcome) :
    SourceLnfStateFrame initialized after layout ∧ SourceLnfStateMemory after layout ∧
      sourceLnfCallOperands after.heap layout.tuple = some (layout.counts,layout.headers,layout.types) ∧
      DfsSnapshotReads after.heap capture.tree children capture.overlay.intervals reverse data ∧
      after.heap capture.tree = before.heap capture.tree ∧ after.heap succ = before.heap succ ∧ after.heap capture.pred = before.heap capture.pred ∧
      (∀ address, before.owners address = some graphSuccessorRole → nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred := by
  have initialMemory := sourceLnfInitRootRun_privateMemory storage.core.live init
  have current := sourceLnfInitRootRun_callerStorage storage init
  have currentReads := dfsSnapshotReads_nonSetFrame reads (fun address object typed nonSet => initialMemory.objects address object typed)
  have fields := sourceRedSeqDeletionRejectRun_lnfFields (capture := sourceLnfStateCapture layout capture)
    (args := sourceLnfStateArguments layout args) current.1 currentReads current.2 reject
  have dataResult := sourceRedSeqDeletionRejectRun_data (capture := sourceLnfStateCapture layout capture)
    (args := sourceLnfStateArguments layout args) current.1 currentReads reject
  obtain ⟨entries,order,treeTyped⟩ := reads.treeTyped
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := storage.predecessors.typed
  refine ⟨fields.1,fields.2,sourceLnfStateMemory_callOperands fields.2,dataResult.1,
    dataResult.2.1.trans (initialMemory.objects _ _ treeTyped),
    dataResult.2.2.1.trans (initialMemory.objects _ _ succTyped),
    dataResult.2.2.2.1.trans (initialMemory.objects _ _ predTyped),?_,dataResult.2.2.2.2.2⟩
  intro address owned
  obtain ⟨object,typed⟩ := storage.core.live address graphSuccessorRole owned
  have frame := initialMemory.objects _ _ typed
  have initialMembers : nativeSetMembers initialized.heap address = nativeSetMembers before.heap address := by
    funext candidate
    simp only [nativeSetMembers,nativeIntSetContains,frame]
  exact (dataResult.2.2.2.2.1 address (initialMemory.owners address graphSuccessorRole owned)).trans initialMembers

theorem sourceLnfConstructorRegistrationReject_currentFields {origin initialized before after : OwnedHeap} {layout : SourceLnfStateLayout}
    {root : Int} {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments} {children reverse succ : Nat}
    {data : DfsSnapshotPayload} {outcome : SourceRedSeqRejectionOutcome}
    (live : StorageLive origin) (init : SourceLnfInitRootRun layout root origin initialized)
    (registrations : SourceLnfNodeRegistrationHistoryRun layout.tuple initialized before)
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (reject : SourceRedSeqDeletionRejectRun (sourceLnfStateCapture layout capture) (sourceLnfStateArguments layout args)
      children reverse succ before after outcome) :
    SourceLnfStateFrame before after layout ∧ SourceLnfStateMemory after layout ∧
      sourceLnfCallOperands after.heap layout.tuple = some (layout.counts,layout.headers,layout.types) := by
  have memory := sourceLnfInitRootRegistration_currentMemory live init registrations
  have result := sourceRedSeqDeletionRejectRun_lnfFields (capture := sourceLnfStateCapture layout capture)
    (args := sourceLnfStateArguments layout args) storage reads memory reject
  exact ⟨result.1,result.2,sourceLnfStateMemory_callOperands result.2⟩

end LNF.Reducible.DfsD3
