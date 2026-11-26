import LNF.Reducible.SourceUfSweepSeedDsuPrivateMemory
import LNF.Reducible.SourceOfflineTarjanLoop

/-! Actual UF header: private comprehension, SELF/REDUCIBLE writes, work loop.
    A false work verdict represents the source ValueError escape, not a return.
    The outer parent writes/union and result tuple are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfSweepSelfMarkRun (work types : Nat) (head : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | absent (guard : nativeIntSetContains before.heap (.reference work) head = some false) :
      SourceUfSweepSelfMarkRun work types head before before
  | present {removed written : Heap}
      (guard : nativeIntSetContains before.heap (.reference work) head = some true)
      (remove : SourceNativeGraphSetRun .remove before.heap (.reference work) head removed)
      (write : dictionaryWrite removed (.reference types) head (.integer 3) = some written) :
      SourceUfSweepSelfMarkRun work types head before ⟨written,before.owners⟩

inductive SourceUfSweepReducibleMarkRun (work types : Nat) (head : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | empty (guard : deletionSetLength before.heap work = some 0) :
      SourceUfSweepReducibleMarkRun work types head before before
  | nonempty {size : Nat} {written : Heap}
      (guard : deletionSetLength before.heap work = some size) (positive : 0 < size)
      (write : dictionaryWrite before.heap (.reference types) head (.integer 1) = some written) :
      SourceUfSweepReducibleMarkRun work types head before ⟨written,before.owners⟩

private theorem selfMark_memory {origin before after : OwnedHeap} {work types : Nat} {head : Int}
    (memory : SourceOfflinePrivateMemory origin before)
    (workFresh : origin.heap work = none) (typesFresh : origin.heap types = none)
    (run : SourceUfSweepSelfMarkRun work types head before after) :
    SourceOfflinePrivateMemory origin after := by
  cases run with
  | absent guard => exact memory
  | @present removed written guard remove write =>
    have first := sourceOfflinePrivateMemory_set memory workFresh remove
    exact sourceOfflinePrivateMemory_dictionaryWrite (before := ⟨removed,before.owners⟩)
      first typesFresh write (by trivial)

private theorem reducibleMark_memory {origin before after : OwnedHeap} {work types : Nat} {head : Int}
    (memory : SourceOfflinePrivateMemory origin before) (typesFresh : origin.heap types = none)
    (run : SourceUfSweepReducibleMarkRun work types head before after) :
    SourceOfflinePrivateMemory origin after := by
  cases run with
  | empty guard => exact memory
  | nonempty guard positive write =>
    exact sourceOfflinePrivateMemory_dictionaryWrite memory typesFresh write (by trivial)

inductive SourceUfSweepHeaderRun (self pred tree intervals types : Nat) (head : Int)
    (before : OwnedHeap) : Nat → OwnedHeap → Bool → Prop where
  | header {body work : Nat} {nodes : List Int}
      {bodied started seeded selfMarked classified after : OwnedHeap} {accepted : Bool}
      (allocateBody : allocateOwned before body (.privateStorage 74) (.set []) = some bodied)
      (enumerate : sourceOfflinePredNodes bodied.heap pred head = some nodes)
      (allocateWork : allocateOwned bodied work (.privateStorage 75) (.set []) = some started)
      (seeds : SourceOfflineSeedRun self tree intervals work head nodes started seeded)
      (markSelf : SourceUfSweepSelfMarkRun work types head seeded selfMarked)
      (markReducible : SourceUfSweepReducibleMarkRun work types head selfMarked classified)
      (loop : SourceOfflineWorkLoopRun self pred tree intervals body work head classified after accepted) :
      SourceUfSweepHeaderRun self pred tree intervals types head before body after accepted

theorem sourceUfSweep_headerRunMemory {origin before after : OwnedHeap}
    {self pred tree intervals types body : Nat} {head : Int} {accepted : Bool}
    (memory : SourceOfflinePrivateMemory origin before)
    (selfFresh : origin.heap self = none) (typesFresh : origin.heap types = none)
    (run : SourceUfSweepHeaderRun self pred tree intervals types head before body after accepted) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap body = none := by
  cases run with
  | header allocateBody enumerate allocateWork seeds markSelf markReducible loop =>
    have first := sourceOfflinePrivateMemory_allocate memory trivial allocateBody
    have second := sourceOfflinePrivateMemory_allocate first.1 trivial allocateWork
    have third := sourceOfflineSeedRun_memory second.1 selfFresh second.2 seeds
    have fourth := selfMark_memory third second.2 typesFresh markSelf
    have fifth := reducibleMark_memory fourth typesFresh markReducible
    exact ⟨sourceOfflineWorkLoopRun_memory fifth selfFresh first.2 second.2 loop,first.2⟩

theorem sourceUfSweep_seedHeaderMemory {before prefixed after : OwnedHeap}
    {pred parents types self forest tree intervals body : Nat} {head : Int} {accepted : Bool}
    (live : StorageLive before)
    (prefixRun : SourceUfSweepSeedDsuPrefixRun pred parents types self forest before prefixed)
    (header : SourceUfSweepHeaderRun self pred tree intervals types head prefixed body after accepted) :
    SourceOfflinePrivateMemory before after ∧ before.heap parents = none ∧
      before.heap types = none ∧ before.heap self = none ∧ before.heap forest = none ∧
      before.heap body = none := by
  have first := sourceUfSweep_seedDsuPrivateMemory live prefixRun
  have second := sourceUfSweep_headerRunMemory first.1 first.2.2.2.1 first.2.2.1 header
  exact ⟨second.1,first.2.1,first.2.2.1,first.2.2.2.1,first.2.2.2.2,second.2⟩

end LNF.Reducible.DfsD3
