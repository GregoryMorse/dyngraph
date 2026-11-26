module

public import LNF.Reducible.SourceOfflineDsuOperations

public section

/-! The actual do_tarjan_is_reducible nested loops, including private mutable
    find calls, early False and ordered union. All enumerations/guards read
    the SAME current heap. Both verdicts are retained; no oracle agreement. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceOfflineDictKeys (heap : Heap) (address : Nat) : Option (List Int) :=
  match heap address with | some (.dictionary _ order) => some order | _ => none

@[expose] def sourceOfflinePredNodes (heap : Heap) (pred : Nat) (node : Int) : Option (List Int) := do
  let .reference row ← readSubscript heap (.reference pred) (.integer node) | none
  deletionSetInts heap (.reference row)

@[expose] def sourceOfflineSkip (heap : Heap) (intervals : Nat) (node index : Int) : Option Bool := do
  if node = 0 then return true
  let exit ← deletionSlotInt heap intervals node 1
  pure (decide (exit = index))

@[expose] def sourceOfflinePredSkip (heap : Heap) (tree intervals : Nat) (node predecessor : Int) : Option Bool := do
  if predecessor = node then return true
  sourceCallerBackEdge heap tree intervals predecessor node

@[expose] def sourceOfflineEnqueueGuard (heap : Heap) (body : Nat) (prime head : Int) : Option Bool := do
  let member ← nativeIntSetContains heap (.reference body) prime
  if member then return false
  pure (decide (prime ≠ head))

inductive SourceOfflineEnqueueRun (body work : Nat) (prime head : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | skip (guard : sourceOfflineEnqueueGuard before.heap body prime head = some false) : SourceOfflineEnqueueRun body work prime head before before
  | add {after : Heap} (guard : sourceOfflineEnqueueGuard before.heap body prime head = some true)
      (call : SourceNativeGraphSetRun .add before.heap (.reference work) prime after) :
      SourceOfflineEnqueueRun body work prime head before ⟨after, before.owners⟩

theorem sourceOfflineEnqueueRun_memory {origin before after : OwnedHeap} {body work : Nat} {prime head : Int}
    (memory : SourceOfflinePrivateMemory origin before) (fresh : origin.heap work = none)
    (run : SourceOfflineEnqueueRun body work prime head before after) : SourceOfflinePrivateMemory origin after := by
  cases run with
  | skip => exact memory
  | add guard call => exact sourceOfflinePrivateMemory_set memory fresh call

inductive SourceOfflineSeedRun (self tree intervals work : Nat) (head : Int) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceOfflineSeedRun self tree intervals work head [] state state
  | skip {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceCallerBackEdge before.heap tree intervals node head = some false)
      (tail : SourceOfflineSeedRun self tree intervals work head rest before after) :
      SourceOfflineSeedRun self tree intervals work head (node :: rest) before after
  | add {node prime : Int} {rest : List Int} {before found after : OwnedHeap} {added : Heap}
      (guard : sourceCallerBackEdge before.heap tree intervals node head = some true)
      (find : SourceOfflineDsuFindRun self node before prime found)
      (add : SourceNativeGraphSetRun .add found.heap (.reference work) prime added)
      (tail : SourceOfflineSeedRun self tree intervals work head rest ⟨added, found.owners⟩ after) :
      SourceOfflineSeedRun self tree intervals work head (node :: rest) before after

theorem sourceOfflineSeedRun_memory {origin before after : OwnedHeap} {self tree intervals work : Nat} {head : Int} {nodes : List Int}
    (memory : SourceOfflinePrivateMemory origin before) (selfFresh : origin.heap self = none)
    (workFresh : origin.heap work = none) (run : SourceOfflineSeedRun self tree intervals work head nodes before after) :
    SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | skip guard tail ih => exact ih memory
  | add guard find add tail ih =>
    exact ih (sourceOfflinePrivateMemory_set (sourceOfflineDsuFindRun_memory memory selfFresh find) workFresh add)

inductive SourceOfflineRemoveHeadRun (work : Nat) (head : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | absent (guard : nativeIntSetContains before.heap (.reference work) head = some false) : SourceOfflineRemoveHeadRun work head before before
  | present {after : Heap} (guard : nativeIntSetContains before.heap (.reference work) head = some true)
      (remove : SourceNativeGraphSetRun .remove before.heap (.reference work) head after) :
      SourceOfflineRemoveHeadRun work head before ⟨after, before.owners⟩

theorem sourceOfflineRemoveHeadRun_memory {origin before after : OwnedHeap} {work : Nat} {head : Int}
    (memory : SourceOfflinePrivateMemory origin before) (fresh : origin.heap work = none)
    (run : SourceOfflineRemoveHeadRun work head before after) : SourceOfflinePrivateMemory origin after := by
  cases run with
  | absent => exact memory
  | present guard remove => exact sourceOfflinePrivateMemory_set memory fresh remove

inductive SourceOfflinePredScanRun (self tree intervals body work : Nat) (head node : Int) : List Int → OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) : SourceOfflinePredScanRun self tree intervals body work head node [] state state true
  | skip {predecessor : Int} {rest : List Int} {before after : OwnedHeap} {accepted : Bool}
      (guard : sourceOfflinePredSkip before.heap tree intervals node predecessor = some true)
      (tail : SourceOfflinePredScanRun self tree intervals body work head node rest before after accepted) :
      SourceOfflinePredScanRun self tree intervals body work head node (predecessor :: rest) before after accepted
  | reject {predecessor prime : Int} {rest : List Int} {before found : OwnedHeap}
      (guard : sourceOfflinePredSkip before.heap tree intervals node predecessor = some false)
      (find : SourceOfflineDsuFindRun self predecessor before prime found)
      (ancestor : sourceCallerAncestor found.heap intervals head prime = some false) :
      SourceOfflinePredScanRun self tree intervals body work head node (predecessor :: rest) before found false
  | next {predecessor prime : Int} {rest : List Int} {before found queued after : OwnedHeap} {accepted : Bool}
      (guard : sourceOfflinePredSkip before.heap tree intervals node predecessor = some false)
      (find : SourceOfflineDsuFindRun self predecessor before prime found)
      (ancestor : sourceCallerAncestor found.heap intervals head prime = some true)
      (enqueue : SourceOfflineEnqueueRun body work prime head found queued)
      (tail : SourceOfflinePredScanRun self tree intervals body work head node rest queued after accepted) :
      SourceOfflinePredScanRun self tree intervals body work head node (predecessor :: rest) before after accepted

theorem sourceOfflinePredScanRun_memory {origin before after : OwnedHeap} {self tree intervals body work : Nat}
    {head node : Int} {nodes : List Int} {accepted : Bool}
    (memory : SourceOfflinePrivateMemory origin before) (selfFresh : origin.heap self = none)
    (workFresh : origin.heap work = none) (run : SourceOfflinePredScanRun self tree intervals body work head node nodes before after accepted) :
    SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | skip guard tail ih => exact ih memory
  | reject guard find ancestor => exact sourceOfflineDsuFindRun_memory memory selfFresh find
  | next guard find ancestor enqueue tail ih =>
    exact ih (sourceOfflineEnqueueRun_memory (sourceOfflineDsuFindRun_memory memory selfFresh find) workFresh enqueue)

inductive SourceOfflineWorkLoopRun (self pred tree intervals body work : Nat) (head : Int) : OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) (empty : deletionSetLength state.heap work = some 0) : SourceOfflineWorkLoopRun self pred tree intervals body work head state state true
  | reject {before popped after : OwnedHeap} {added : Heap} {node : Int} {size : Nat} {nodes : List Int}
      (length : deletionSetLength before.heap work = some size) (nonempty : 0 < size)
      (pop : SourceLnfSetPopRun work before node popped)
      (add : SourceNativeGraphSetRun .add popped.heap (.reference body) node added)
      (enumerate : sourceOfflinePredNodes added pred node = some nodes)
      (scan : SourceOfflinePredScanRun self tree intervals body work head node nodes ⟨added, popped.owners⟩ after false) :
      SourceOfflineWorkLoopRun self pred tree intervals body work head before after false
  | next {before popped scanned after : OwnedHeap} {added : Heap} {node : Int} {size : Nat} {nodes : List Int}
      (length : deletionSetLength before.heap work = some size) (nonempty : 0 < size)
      (pop : SourceLnfSetPopRun work before node popped)
      (add : SourceNativeGraphSetRun .add popped.heap (.reference body) node added)
      (enumerate : sourceOfflinePredNodes added pred node = some nodes)
      (scan : SourceOfflinePredScanRun self tree intervals body work head node nodes ⟨added, popped.owners⟩ scanned true)
      {accepted : Bool} (tail : SourceOfflineWorkLoopRun self pred tree intervals body work head scanned after accepted) :
      SourceOfflineWorkLoopRun self pred tree intervals body work head before after accepted

theorem sourceOfflineWorkLoopRun_memory {origin before after : OwnedHeap} {self pred tree intervals body work : Nat}
    {head : Int} {accepted : Bool} (memory : SourceOfflinePrivateMemory origin before)
    (selfFresh : origin.heap self = none) (bodyFresh : origin.heap body = none) (workFresh : origin.heap work = none)
    (run : SourceOfflineWorkLoopRun self pred tree intervals body work head before after accepted) : SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | reject length nonempty pop add enumerate scan =>
    cases pop with
    | pop remove =>
      exact sourceOfflinePredScanRun_memory
        (sourceOfflinePrivateMemory_set (sourceOfflinePrivateMemory_set memory workFresh remove) bodyFresh add) selfFresh workFresh scan
  | next length nonempty pop add enumerate scan tail ih =>
    cases pop with
    | pop remove =>
      exact ih (sourceOfflinePredScanRun_memory
        (sourceOfflinePrivateMemory_set (sourceOfflinePrivateMemory_set memory workFresh remove) bodyFresh add) selfFresh workFresh scan)

inductive SourceOfflineUnionListRun (self : Nat) (head : Int) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceOfflineUnionListRun self head [] state state
  | next {node : Int} {rest : List Int} {before middle after : OwnedHeap}
      (union : SourceOfflineDsuOrderedUnionRun self head node before middle)
      (tail : SourceOfflineUnionListRun self head rest middle after) : SourceOfflineUnionListRun self head (node :: rest) before after

theorem sourceOfflineUnionListRun_memory {origin before after : OwnedHeap} {self : Nat} {head : Int} {nodes : List Int}
    (memory : SourceOfflinePrivateMemory origin before) (selfFresh : origin.heap self = none)
    (run : SourceOfflineUnionListRun self head nodes before after) : SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | next union tail ih => exact ih (sourceOfflineDsuOrderedUnionRun_memory memory selfFresh union)

inductive SourceOfflineHeaderRun (self pred tree intervals : Nat) (head : Int) (before : OwnedHeap) : Nat → OwnedHeap → Bool → Prop where
  | header {body work : Nat} {nodes : List Int} {bodied started seeded ready scanned : OwnedHeap} {accepted : Bool}
      (allocateBody : allocateOwned before body (.privateStorage 74) (.set []) = some bodied)
      (enumerate : sourceOfflinePredNodes bodied.heap pred head = some nodes)
      (allocateWork : allocateOwned bodied work (.privateStorage 75) (.set []) = some started)
      (seeds : SourceOfflineSeedRun self tree intervals work head nodes started seeded)
      (removeHead : SourceOfflineRemoveHeadRun work head seeded ready)
      (loop : SourceOfflineWorkLoopRun self pred tree intervals body work head ready scanned accepted) :
      SourceOfflineHeaderRun self pred tree intervals head before body scanned accepted

theorem sourceOfflineHeaderRun_memory {origin before after : OwnedHeap} {self pred tree intervals body : Nat} {head : Int} {accepted : Bool}
    (memory : SourceOfflinePrivateMemory origin before) (selfFresh : origin.heap self = none)
    (run : SourceOfflineHeaderRun self pred tree intervals head before body after accepted) : SourceOfflinePrivateMemory origin after := by
  cases run with
  | header body enumerate work seeds removeHead loop =>
    have first := sourceOfflinePrivateMemory_allocate (object := .set []) memory trivial body
    have second := sourceOfflinePrivateMemory_allocate (object := .set []) first.1 trivial work
    have third := sourceOfflineSeedRun_memory second.1 selfFresh second.2 seeds
    exact sourceOfflineWorkLoopRun_memory (sourceOfflineRemoveHeadRun_memory third second.2 removeHead) selfFresh first.2 second.2 loop

end LNF.Reducible.DfsD3
