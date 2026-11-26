module

public import LNF.Reducible.SourceUfInitGraphPrefix

public section

/-! Both actual root graph memories at the initializer prefix endpoint.
    Native type separation supplies every attribute-write frame; allocation
    freshness and ordinary BEFORE liveness supply preservation across allocation.
    The trailing rebuild and later history are not assumed or modeled here. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem assign_set {before after : OwnedHeap} {self address : Nat} {name : String}
    {value : Value} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap self <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ self := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem assign_memory {before after : OwnedHeap} {self dictionary cell : Nat}
    {root : Int} {name : String} {value : Value}
    (memory : SourceCallerRootGraphMemory before root dictionary cell)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    SourceCallerRootGraphMemory after root dictionary cell := by
  exact ⟨by simpa only [ownedTreeAttributeAssign_owners run] using memory.dictionaryOwned,
    by simpa only [ownedTreeAttributeAssign_owners run] using memory.cellOwned,
    (ufAttributeAssign_dictionaryFrame memory.dictionaryTyped run).trans memory.dictionaryTyped,
    (assign_set memory.cellTyped run).trans memory.cellTyped⟩

private theorem root_live {before after : OwnedHeap} {root : Int} {dictionary cell : Nat}
    (live : StorageLive before) (run : SourceCallerRootGraphRun root dictionary cell before after) :
    StorageLive after := by
  cases run with
  | construct set dictionary => exact allocateOwned_live (allocateOwned_live live set) dictionary

theorem sourceUfInitGraphPrefix_graphMemory {before after : OwnedHeap}
    {self successors succCell predecessors predCell : Nat} {root : Int} {factor : Value}
    (live : StorageLive before)
    (run : SourceUfInitGraphPrefixRun self successors succCell predecessors predCell root factor before after) :
    StorageLive after ∧
    SourceCallerRootGraphMemory after root successors succCell ∧
    SourceCallerRootGraphMemory after root predecessors predCell ∧
    readAttribute after.heap (.reference self) "succ" = some (.reference successors) ∧
    readAttribute after.heap (.reference self) "pred" = some (.reference predecessors) ∧
    readAttribute after.heap (.reference self) "rejected_ops" = some (.integer 0) := by
  have fields := sourceUfInitGraphPrefix_graphReceiverReads run
  cases run with
  | @initializeRun rooted factored successored succBound predecessored predBound rebuildsBound fastBound fallbackBound after rootWrite factorWrite succAllocate succWrite predAllocate predWrite rebuildsWrite fastWrite fallbackWrite rejectedWrite =>
    have factoredLive := ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live live rootWrite) factorWrite
    have successorLive := root_live factoredLive succAllocate
    have boundLive := ownedTreeAttributeAssign_live successorLive succWrite
    have predecessorLive := root_live boundLive predAllocate
    have successorMemory := assign_memory (sourceCallerRootGraphRun_memory factoredLive succAllocate) succWrite
    have successorAtPred := sourceCallerRootGraphRun_otherMemory boundLive successorMemory predAllocate
    have predecessorMemory := sourceCallerRootGraphRun_memory boundLive predAllocate
    have finish : ∀ {dictionary cell}, SourceCallerRootGraphMemory predecessored root dictionary cell →
        SourceCallerRootGraphMemory after root dictionary cell := by
      intro dictionary cell memory
      exact assign_memory (assign_memory (assign_memory (assign_memory (assign_memory memory predWrite)
        rebuildsWrite) fastWrite) fallbackWrite) rejectedWrite
    have afterLive := ownedTreeAttributeAssign_live
      (ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live
        (ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live predecessorLive predWrite)
          rebuildsWrite) fastWrite) fallbackWrite) rejectedWrite
    exact ⟨afterLive,finish successorAtPred,finish predecessorMemory,fields⟩

end LNF.Reducible.DfsD3
