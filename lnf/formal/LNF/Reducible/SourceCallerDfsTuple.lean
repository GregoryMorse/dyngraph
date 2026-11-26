module

public import LNF.Reducible.SourceCallerRootDfsCore

public section

/-! Actual init_dfs return tuple and init_dfs_with_root alias return. The
    tuple allocation/read operands are explicit and protected through root
    addition before any graph exists. Native tuple/slice erasure stays open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceCallerDfsTuple (tree intervals reverse : Nat) : List Value := [.reference tree,.reference intervals,.reference reverse]

structure SourceCallerDfsTupleMemory (state : OwnedHeap) (tuple tree intervals reverse : Nat) : Prop where
  owned : state.owners tuple = some (.privateStorage 34)
  typed : state.heap tuple = some (.array (sourceCallerDfsTuple tree intervals reverse))

@[expose] def sourceCallerDfsOperands (heap : Heap) (tuple : Nat) : Option (Nat × Nat × Nat) := do
  let .reference tree ← readSubscript heap (.reference tuple) (.integer 0) | none
  let .reference intervals ← readSubscript heap (.reference tuple) (.integer 1) | none
  let .reference reverse ← readSubscript heap (.reference tuple) (.integer 2) | none
  pure (tree,intervals,reverse)

theorem sourceCallerDfsTupleMemory_operands {state : OwnedHeap} {tuple tree intervals reverse : Nat}
    (memory : SourceCallerDfsTupleMemory state tuple tree intervals reverse) : sourceCallerDfsOperands state.heap tuple = some (tree,intervals,reverse) := by
  simp [sourceCallerDfsOperands,readSubscript,memory.typed,sourceCallerDfsTuple]

theorem sourceCallerDfsTupleMemory_afterPayloadFrame {before after : OwnedHeap} {tuple tree intervals reverse : Nat}
    (memory : SourceCallerDfsTupleMemory before tuple tree intervals reverse) (frame : SnapshotPayloadFrame before after) :
    SourceCallerDfsTupleMemory after tuple tree intervals reverse := by
  have cell := frame tuple (.privateStorage 34) memory.owned (by simp [SnapshotPayloadRegion])
  exact ⟨cell.2.trans memory.owned,cell.1.trans memory.typed⟩

inductive SourceCallerInitDfsTupleRun (layout : TreeConstructorLayout) (cell intervals reverse tuple : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | initializeRun {constructed after : OwnedHeap}
      (init : SourceInitDfsRun layout cell intervals reverse before constructed)
      (returnTuple : allocateOwned constructed tuple (.privateStorage 34) (.array (sourceCallerDfsTuple layout.tree intervals reverse)) = some after) :
      SourceCallerInitDfsTupleRun layout cell intervals reverse tuple before after

theorem sourceCallerInitDfsTupleRun_result {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat}
    (live : StorageLive before) (run : SourceCallerInitDfsTupleRun layout cell intervals reverse tuple before after) :
    BackendStorageCore after layout.tree layout.successors intervals reverse ∧ SourceCallerDfsTupleMemory after tuple layout.tree intervals reverse := by
  cases run with
  | initializeRun init returnTuple =>
    exact ⟨backendCore_allocate (sourceInitDfs_core live init) returnTuple,
      ⟨(allocateOwned_new_role returnTuple).1,(allocateOwned_new_role returnTuple).2⟩⟩

inductive SourceCallerInitDfsRootRun (layout : TreeConstructorLayout) (cell intervals reverse tuple : Nat) (root : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | root {initialized after : OwnedHeap} {childCell intervalCell : Nat}
      (init : SourceCallerInitDfsTupleRun layout cell intervals reverse tuple before initialized)
      (operands : sourceCallerDfsOperands initialized.heap tuple = some (layout.tree,intervals,reverse))
      (addRoot : SourceAddNodeDfsRun layout.tree layout.successors intervals reverse root childCell intervalCell initialized after) :
      SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after

theorem sourceCallerInitDfsRootRun_result {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {cell intervals reverse tuple : Nat} {root : Int} (live : StorageLive before)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    BackendStorageCore after layout.tree layout.successors intervals reverse ∧ SourceCallerDfsTupleMemory after tuple layout.tree intervals reverse ∧
      sourceCallerDfsOperands after.heap tuple = some (layout.tree,intervals,reverse) := by
  cases run with
  | root init operands addRoot =>
    have first := sourceCallerInitDfsTupleRun_result live init
    have second := sourceCallerAddNodeDfs_coreFrame first.1 addRoot
    have tupleMemory := sourceCallerDfsTupleMemory_afterPayloadFrame first.2 second.2
    exact ⟨second.1,tupleMemory,sourceCallerDfsTupleMemory_operands tupleMemory⟩

end LNF.Reducible.DfsD3
