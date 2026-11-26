module

public import LNF.Reducible.SourceUfSweepSeedDsuPrivateMemory
import LNF.Reducible.SourceOfflineTarjanLoop

public section

/-! Actual UF header: private comprehension, SELF/REDUCIBLE writes, work loop.
    A false work verdict represents the source ValueError escape, not a return.
    The outer parent writes/union and result tuple are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceUfSweepEnqueueGuard (heap : Heap) (body work : Nat) (prime head : Int) : Option Bool := do
  let candidate ← sourceOfflineEnqueueGuard heap body prime head
  if candidate then
    let member ← nativeIntSetContains heap (.reference work) prime
    pure (!member)
  else pure false

inductive SourceUfSweepEnqueueRun (body work : Nat) (prime head : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | skip (guard : sourceUfSweepEnqueueGuard before.heap body work prime head = some false) : SourceUfSweepEnqueueRun body work prime head before before
  | add {after : Heap} (guard : sourceUfSweepEnqueueGuard before.heap body work prime head = some true)
      (call : SourceNativeGraphSetRun .add before.heap (.reference work) prime after) :
      SourceUfSweepEnqueueRun body work prime head before ⟨after, before.owners⟩

private theorem ufSweepEnqueue_memory {origin before after : OwnedHeap} {body work : Nat} {prime head : Int}
    (memory : SourceOfflinePrivateMemory origin before) (fresh : origin.heap work = none)
    (run : SourceUfSweepEnqueueRun body work prime head before after) : SourceOfflinePrivateMemory origin after := by
  cases run with
  | skip => exact memory
  | add guard call => exact sourceOfflinePrivateMemory_set memory fresh call


inductive SourceUfSweepPredScanRun (self tree intervals body work : Nat) (head node : Int) : List Int → OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) : SourceUfSweepPredScanRun self tree intervals body work head node [] state state true
  | skip {predecessor : Int} {rest : List Int} {before after : OwnedHeap} {accepted : Bool}
      (guard : sourceOfflinePredSkip before.heap tree intervals node predecessor = some true)
      (tail : SourceUfSweepPredScanRun self tree intervals body work head node rest before after accepted) :
      SourceUfSweepPredScanRun self tree intervals body work head node (predecessor :: rest) before after accepted
  | reject {predecessor prime : Int} {rest : List Int} {before found : OwnedHeap}
      (guard : sourceOfflinePredSkip before.heap tree intervals node predecessor = some false)
      (find : SourceOfflineDsuFindRun self predecessor before prime found)
      (ancestor : sourceCallerAncestor found.heap intervals head prime = some false) :
      SourceUfSweepPredScanRun self tree intervals body work head node (predecessor :: rest) before found false
  | next {predecessor prime : Int} {rest : List Int} {before found queued after : OwnedHeap} {accepted : Bool}
      (guard : sourceOfflinePredSkip before.heap tree intervals node predecessor = some false)
      (find : SourceOfflineDsuFindRun self predecessor before prime found)
      (ancestor : sourceCallerAncestor found.heap intervals head prime = some true)
      (enqueue : SourceUfSweepEnqueueRun body work prime head found queued)
      (tail : SourceUfSweepPredScanRun self tree intervals body work head node rest queued after accepted) :
      SourceUfSweepPredScanRun self tree intervals body work head node (predecessor :: rest) before after accepted

private theorem ufSweepScan_memory {origin before after : OwnedHeap} {self tree intervals body work : Nat}
    {head node : Int} {nodes : List Int} {accepted : Bool}
    (memory : SourceOfflinePrivateMemory origin before) (selfFresh : origin.heap self = none)
    (workFresh : origin.heap work = none) (run : SourceUfSweepPredScanRun self tree intervals body work head node nodes before after accepted) :
    SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | skip guard tail ih => exact ih memory
  | reject guard find ancestor => exact sourceOfflineDsuFindRun_memory memory selfFresh find
  | next guard find ancestor enqueue tail ih =>
    exact ih (ufSweepEnqueue_memory (sourceOfflineDsuFindRun_memory memory selfFresh find) workFresh enqueue)

inductive SourceUfSweepWorkLoopRun (self pred tree intervals body work : Nat) (head : Int) : OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) (empty : deletionSetLength state.heap work = some 0) : SourceUfSweepWorkLoopRun self pred tree intervals body work head state state true
  | reject {before popped after : OwnedHeap} {added : Heap} {node : Int} {size : Nat} {nodes : List Int}
      (length : deletionSetLength before.heap work = some size) (nonempty : 0 < size)
      (pop : SourceLnfSetPopRun work before node popped)
      (add : SourceNativeGraphSetRun .add popped.heap (.reference body) node added)
      (enumerate : sourceOfflinePredNodes added pred node = some nodes)
      (scan : SourceUfSweepPredScanRun self tree intervals body work head node nodes ⟨added, popped.owners⟩ after false) :
      SourceUfSweepWorkLoopRun self pred tree intervals body work head before after false
  | next {before popped scanned after : OwnedHeap} {added : Heap} {node : Int} {size : Nat} {nodes : List Int}
      (length : deletionSetLength before.heap work = some size) (nonempty : 0 < size)
      (pop : SourceLnfSetPopRun work before node popped)
      (add : SourceNativeGraphSetRun .add popped.heap (.reference body) node added)
      (enumerate : sourceOfflinePredNodes added pred node = some nodes)
      (scan : SourceUfSweepPredScanRun self tree intervals body work head node nodes ⟨added, popped.owners⟩ scanned true)
      {accepted : Bool} (tail : SourceUfSweepWorkLoopRun self pred tree intervals body work head scanned after accepted) :
      SourceUfSweepWorkLoopRun self pred tree intervals body work head before after accepted

private theorem ufSweepWork_memory {origin before after : OwnedHeap} {self pred tree intervals body work : Nat}
    {head : Int} {accepted : Bool} (memory : SourceOfflinePrivateMemory origin before)
    (selfFresh : origin.heap self = none) (bodyFresh : origin.heap body = none) (workFresh : origin.heap work = none)
    (run : SourceUfSweepWorkLoopRun self pred tree intervals body work head before after accepted) : SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | reject length nonempty pop add enumerate scan =>
    cases pop with
    | pop remove =>
      exact ufSweepScan_memory
        (sourceOfflinePrivateMemory_set (sourceOfflinePrivateMemory_set memory workFresh remove) bodyFresh add) selfFresh workFresh scan
  | next length nonempty pop add enumerate scan tail ih =>
    cases pop with
    | pop remove =>
      exact ih (ufSweepScan_memory
        (sourceOfflinePrivateMemory_set (sourceOfflinePrivateMemory_set memory workFresh remove) bodyFresh add) selfFresh workFresh scan)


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
      (loop : SourceUfSweepWorkLoopRun self pred tree intervals body work head classified after accepted) :
      SourceUfSweepHeaderRun self pred tree intervals types head before body after accepted

theorem sourceUfSweep_headerRunMemory {origin before after : OwnedHeap}
    {self pred tree intervals types body : Nat} {head : Int} {accepted : Bool}
    (memory : SourceOfflinePrivateMemory origin before)
    (selfFresh : origin.heap self = none) (typesFresh : origin.heap types = none)
    (run : SourceUfSweepHeaderRun self pred tree intervals types head before body after accepted) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap body = none := by
  cases run with
  | header allocateBody enumerate allocateWork seeds markSelf markReducible loop =>
    have first := sourceOfflinePrivateMemory_allocate (object := .set []) memory trivial allocateBody
    have second := sourceOfflinePrivateMemory_allocate (object := .set []) first.1 trivial allocateWork
    have third := sourceOfflineSeedRun_memory second.1 selfFresh second.2 seeds
    have fourth := selfMark_memory third second.2 typesFresh markSelf
    have fifth := reducibleMark_memory fourth typesFresh markReducible
    exact ⟨ufSweepWork_memory fifth selfFresh first.2 second.2 loop,first.2⟩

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
