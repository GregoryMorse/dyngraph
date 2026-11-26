module

public import LNF.Reducible.SourceCallerRootGraph

public section

/-! Actual _red_seq_state order: DFS/root/d tuple, LNF/root/l tuple,
    successor literal, predecessor literal, outer tuple. Current metadata and
    all caller operands are derived without a prior or after graph interface. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerPrivateMemory_core {before after : OwnedHeap} {tree children intervals reverse : Nat}
    (core : BackendStorageCore before tree children intervals reverse)
    (memory : SourceOfflinePrivateMemory before after) : BackendStorageCore after tree children intervals reverse := by
  obtain ⟨clock⟩ := core.clock
  exact ⟨memory.live,sourceLnfTreeFields_afterFrame core.fields memory.objects memory.owners,
    sourceLnfChildren_afterFrame core.children memory.objects memory.owners,
    ⟨sourceLnfClock_afterFrame clock memory.objects memory.owners⟩⟩

structure SourceRedSeqStateLayout where
  dfs : TreeConstructorLayout
  clockCell : Nat
  intervals : Nat
  reverse : Nat
  dfsTuple : Nat
  lnf : SourceLnfStateLayout
  successors : Nat
  successorCell : Nat
  predecessors : Nat
  predecessorCell : Nat
  tuple : Nat

@[expose] def sourceRedSeqStateTuple (layout : SourceRedSeqStateLayout) : List Value :=
  [.reference layout.successors,.reference layout.predecessors,.reference layout.dfsTuple,.reference layout.lnf.tuple]

structure SourceRedSeqStateMemory (state : OwnedHeap) (layout : SourceRedSeqStateLayout) (root : Int) : Prop where
  storage : CallerGraphStorage state layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors
  dfsTuple : SourceCallerDfsTupleMemory state layout.dfsTuple layout.dfs.tree layout.intervals layout.reverse
  lnf : SourceLnfStateMemory state layout.lnf
  successors : SourceCallerRootGraphMemory state root layout.successors layout.successorCell
  predecessors : SourceCallerRootGraphMemory state root layout.predecessors layout.predecessorCell
  tupleOwned : state.owners layout.tuple = some (.privateStorage 34)
  tupleTyped : state.heap layout.tuple = some (.array (sourceRedSeqStateTuple layout))

inductive SourceRedSeqStateRun (layout : SourceRedSeqStateLayout) (root : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | initializeRun {rooted lnfed successored predecessored after : OwnedHeap}
      (dfs : SourceCallerInitDfsRootRun layout.dfs layout.clockCell layout.intervals layout.reverse layout.dfsTuple root before rooted)
      (lnf : SourceLnfInitRootRun layout.lnf root rooted lnfed)
      (successors : SourceCallerRootGraphRun root layout.successors layout.successorCell lnfed successored)
      (predecessors : SourceCallerRootGraphRun root layout.predecessors layout.predecessorCell successored predecessored)
      (returnTuple : allocateOwned predecessored layout.tuple (.privateStorage 34) (.array (sourceRedSeqStateTuple layout)) = some after) :
      SourceRedSeqStateRun layout root before after

theorem sourceRedSeqStateRun_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceRedSeqStateRun layout root before after) : SourceRedSeqStateMemory after layout root := by
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    have rooted := sourceCallerInitDfsRootRun_result live dfs
    have lnfPrivate := sourceLnfInitRootRun_privateMemory rooted.1.live lnf
    have core1 := sourceCallerPrivateMemory_core rooted.1 lnfPrivate
    have d1 := sourceCallerDfsTupleMemory_afterPayloadFrame rooted.2.1 (sourceLnfPrivateMemory_payloadFrame rooted.1.live lnfPrivate)
    have l1 := sourceLnfInitRootRun_memory rooted.1.live lnf
    have s1 := sourceCallerRootGraphRun_memory core1.live successors
    have core2 := sourceCallerRootGraphRun_core core1 successors
    have firstFrame := sourceCallerRootGraphRun_payloadFrame core1.live successors
    have d2 := sourceCallerDfsTupleMemory_afterPayloadFrame d1 firstFrame
    have l2 := sourceLnfStateMemory_afterFrame l1 (sourceLnfStateMemory_payloadFrame l1 firstFrame)
    have p2 := sourceCallerRootGraphRun_memory core2.live predecessors
    have s2 := sourceCallerRootGraphRun_otherMemory core2.live s1 predecessors
    have core3 := sourceCallerRootGraphRun_core core2 predecessors
    have secondFrame := sourceCallerRootGraphRun_payloadFrame core2.live predecessors
    have d3 := sourceCallerDfsTupleMemory_afterPayloadFrame d2 secondFrame
    have l3 := sourceLnfStateMemory_afterFrame l2 (sourceLnfStateMemory_payloadFrame l2 secondFrame)
    have core4 := backendCore_allocate core3 returnTuple
    have finalFrame := snapshotPayloadFrame_allocate core3.live returnTuple
    have s3 := sourceCallerRootGraphMemory_allocate core3.live s2 returnTuple
    have p3 := sourceCallerRootGraphMemory_allocate core3.live p2 returnTuple
    exact ⟨⟨core4,sourceCallerRootGraphMemory_registry s3,sourceCallerRootGraphMemory_registry p3⟩,
      sourceCallerDfsTupleMemory_afterPayloadFrame d3 finalFrame,
      sourceLnfStateMemory_afterFrame l3 (sourceLnfStateMemory_payloadFrame l3 finalFrame),s3,p3,
      (allocateOwned_new_role returnTuple).1,(allocateOwned_new_role returnTuple).2⟩

theorem sourceRedSeqStateRun_noStorageCertificate {before : Heap} {after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (run : SourceRedSeqStateRun layout root (unownedHeap before) after) : SourceRedSeqStateMemory after layout root :=
  sourceRedSeqStateRun_memory (storageLive_unowned before) run

theorem sourceRedSeqStateMemory_operands {state : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (memory : SourceRedSeqStateMemory state layout root) :
    readSubscript state.heap (.reference layout.tuple) (.integer 0) = some (.reference layout.successors) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 1) = some (.reference layout.predecessors) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 2) = some (.reference layout.dfsTuple) ∧
    readSubscript state.heap (.reference layout.tuple) (.integer 3) = some (.reference layout.lnf.tuple) ∧
    sourceCallerDfsOperands state.heap layout.dfsTuple = some (layout.dfs.tree,layout.intervals,layout.reverse) ∧
    sourceLnfCallOperands state.heap layout.lnf.tuple = some (layout.lnf.counts,layout.lnf.headers,layout.lnf.types) := by
  refine ⟨?_,?_,?_,?_,sourceCallerDfsTupleMemory_operands memory.dfsTuple,sourceLnfStateMemory_callOperands memory.lnf⟩ <;>
    simp [readSubscript,memory.tupleTyped,sourceRedSeqStateTuple]

theorem sourceRedSeqStateRun_dfsLnfTupleNonalias {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceRedSeqStateRun layout root before after) : layout.lnf.tuple ≠ layout.dfsTuple := by
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    have rooted := sourceCallerInitDfsRootRun_result live dfs
    exact sourceLnfInitRootRun_beforeNonalias (token := 34) rooted.1.live lnf (by simp [sourceLnfStateCells]) rooted.2.1.typed

theorem sourceRedSeqStateRun_graphNonalias {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceRedSeqStateRun layout root before after) :
    layout.predecessorCell ≠ layout.successorCell ∧ layout.predecessors ≠ layout.successorCell ∧
    layout.predecessorCell ≠ layout.successors ∧ layout.predecessors ≠ layout.successors := by
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    have rooted := sourceCallerInitDfsRootRun_result live dfs
    have privateMemory := sourceLnfInitRootRun_privateMemory rooted.1.live lnf
    have current := sourceCallerRootGraphRun_memory privateMemory.live successors
    have setDifferent := sourceCallerRootGraphRun_beforeNonalias predecessors current.cellTyped
    have dictionaryDifferent := sourceCallerRootGraphRun_beforeNonalias predecessors current.dictionaryTyped
    exact ⟨setDifferent.1,setDifferent.2,dictionaryDifferent.1,dictionaryDifferent.2⟩

end LNF.Reducible.DfsD3
