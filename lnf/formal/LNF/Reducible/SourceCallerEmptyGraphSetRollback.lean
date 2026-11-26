module

public import LNF.Reducible.SourceCallerFreshGraphSetData

public section

/-! Actual rejected insertion recovers EMPTY fresh sets as objects, not just
    membership. Integer-only contents derive through actual set methods;
    probe/restore/mutable crosscheck frames and withdrawal remain literal. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceNativeGraphSetRun_intSet {heap after : Heap} {address : Nat} {values : List Int}
    {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
    (typed : heap address = some (.set (values.map Value.integer)))
    (run : SourceNativeGraphSetRun method heap receiver value after) :
    ∃ next : List Int, after address = some (.set (next.map Value.integer)) := by
  obtain ⟨actual,previous,current,reference,oldTyped,nextTyped,oldUnique,nextUnique,members⟩ := sourceNativeGraphSetRun_membership run
  by_cases same : address = actual
  · subst actual; exact ⟨current,nextTyped⟩
  · rw [reference] at run
    exact ⟨values,(sourceNativeGraphSetRun_addressFrame same run).trans typed⟩

theorem sourceCallerEdgeRun_intSet {before after : OwnedHeap} {method : NativeGraphSetMethod} {succ pred address : Nat}
    {source target : Int} {values : List Int}
    (typed : before.heap address = some (.set (values.map Value.integer)))
    (run : SourceCallerEdgeRun method succ pred source target before after) :
    ∃ next : List Int, after.heap address = some (.set (next.map Value.integer)) := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    obtain ⟨middleValues,middleTyped⟩ := sourceNativeGraphSetRun_intSet typed successorCall
    exact sourceNativeGraphSetRun_intSet middleTyped predecessorCall

theorem nativeIntSet_noMembers_empty {heap : Heap} {address : Nat} {values : List Int}
    (typed : heap address = some (.set (values.map Value.integer)))
    (absent : ∀ candidate, ¬ nativeSetMembers heap address candidate) : heap address = some (.set []) := by
  cases values with
  | nil => simpa using typed
  | cons first rest =>
    have member : nativeSetMembers heap address first := by simp [nativeSetMembers,nativeIntSetContains,typed]
    exact False.elim (absent first member)

theorem sourceRedSeqInsertionRollbackRun_emptyGraphSet {before inserted after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {source target : Int} {successor predecessor cell : Nat}
    (memory : SourceJointCallerMemory before layout)
    (successorRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (owned : before.owners cell = some graphSuccessorRole) (empty : before.heap cell = some (.set []))
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target before inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted after) : after.heap cell = some (.set []) := by
  have oldTyped : before.heap cell = some (.set (([] : List Int).map Value.integer)) := empty
  obtain ⟨insertedValues,insertedTyped⟩ := sourceCallerEdgeRun_intSet oldTyped insert
  have insertedMemory := sourceJointCallerMemory_edge memory insert
  obtain ⟨checked,frame,current,withdraw⟩ := sourceRedSeqInsertionRollbackRun_graphPrefix insertedMemory rollback
  have insertedOwned : inserted.owners cell = some graphSuccessorRole := by rw [sourceCallerEdgeRun_owners insert]; exact owned
  have checkedHeap := (frame cell graphSuccessorRole insertedOwned (by simp [GraphPayloadRegion,graphSuccessorRole])).1
  obtain ⟨finalValues,finalTyped⟩ := sourceCallerEdgeRun_intSet (checkedHeap.trans insertedTyped) withdraw
  have recovered := sourceRedSeqInsertionRollbackRun_graphMembership memory successorRead predecessorRead successorAbsent predecessorAbsent insert rollback
  apply nativeIntSet_noMembers_empty finalTyped
  intro candidate member
  rw [recovered cell owned] at member
  simp [nativeSetMembers,nativeIntSetContains,empty] at member

theorem sourceCallerInsertionRegisterLoop_oldSets {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    StoredRegionFrame before after (fun role => role = graphSuccessorRole) := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl,rfl⟩
  | present guard tail ih => exact ih memory
  | fresh guard head tail ih =>
    exact storedRegionFrame_trans (sourceCallerInsertionRegisterRun_oldSets memory head)
      (ih (sourceCallerInsertionRegisterRun_memory memory head))

theorem sourceCallerInsertionCleanupLoop_oldSets {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionCleanupLoop layout nodes before after) :
    StoredRegionFrame before after (fun role => role = graphSuccessorRole) := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl,rfl⟩
  | skip guard tail ih => exact ih memory
  | remove guard head tail ih =>
    exact storedRegionFrame_trans (sourceCallerInsertionCleanupRun_oldSets memory head)
      (ih (sourceCallerInsertionCleanupRun_memory memory head))

end LNF.Reducible.DfsD3
