module

public import LNF.Reducible.SourceLnfOverlayReads

public section

/-! Plain integer set(seeds), pop, and exact short circuit enqueue guard.
    Pop permits any selected present native element; physical selection/order
    correspondence is not claimed. Frames use actual original allocation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfSetCopyRun (seeds work : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | copy {values copied : List Int} {after : OwnedHeap}
      (read : deletionSetInts before.heap (.reference seeds) = some values)
      (unique : values.Nodup) (enumeration : copied.Perm values)
      (allocate : allocateOwned before work (.privateStorage 57) (.set (copied.map Value.integer)) = some after) :
      SourceLnfSetCopyRun seeds work before after

theorem sourceLnfSetCopyRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {seeds work : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfSetCopyRun seeds work before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout ∧ origin work = none := by
  cases run with
  | copy read unique enumeration allocate =>
    exact ⟨existingObjects_trans oldFrame (allocateOwned_existingObjects allocate),
      sourceLnfOverlayMemory_allocate memory allocate, sourceAllocation_originalFresh oldFrame allocate⟩

inductive SourceLnfSetPopRun (work : Nat) (before : OwnedHeap) : Int → OwnedHeap → Prop where
  | pop {node : Int} {after : Heap}
      (remove : SourceNativeGraphSetRun .remove before.heap (.reference work) node after) :
      SourceLnfSetPopRun work before node ⟨after, before.owners⟩

theorem sourceLnfSetPopRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {work : Nat} {node : Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin work = none)
    (oldFrame : ExistingObjectFrame origin before.heap) (run : SourceLnfSetPopRun work before node after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | pop remove => exact ⟨sourceLnfFreshSet_oldFrame fresh oldFrame remove, sourceLnfOverlayMemory_nativeSet memory remove⟩

theorem sourceLnfSetPopRun_selectedPresent {before after : OwnedHeap} {work : Nat} {node : Int}
    (run : SourceLnfSetPopRun work before node after) : nativeIntSetContains before.heap (.reference work) node = some true := by
  cases run with
  | pop remove => exact sourceNativeGraphSetRemove_requiresMember remove

theorem sourceLnfSetPopRun_selectedAbsent {before after : OwnedHeap} {work : Nat} {node : Int}
    (run : SourceLnfSetPopRun work before node after) : nativeIntSetContains after.heap (.reference work) node = some false := by
  cases run with
  | pop remove =>
    obtain ⟨address, previous, current, reference, previousTyped, currentTyped, previousUnique, currentUnique, members⟩ :=
      sourceNativeGraphSetRun_membership remove
    have equal : work = address := Value.reference.inj reference
    subst address
    have absent : node ∉ current := by
      intro member
      have impossible : node ≠ node ∧ node ∈ previous := by simpa using (members node).mp member
      exact impossible.1 rfl
    simp [nativeIntSetContains, currentTyped, List.mem_map, absent]

@[expose] def sourceLnfEnqueueGuard (heap : Heap) (layout : SourceLnfOverlayLayout) (body : Nat) (prime head : Int) : Option Bool := do
  if prime = head then return false
  let effective ← sourceLnfEff heap layout prime
  if effective = head then return false
  let included ← nativeIntSetContains heap (.reference body) prime
  return !included

inductive SourceLnfEnqueueRun (layout : SourceLnfOverlayLayout) (body work : Nat) (prime head : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | skip (guard : sourceLnfEnqueueGuard before.heap layout body prime head = some false) :
      SourceLnfEnqueueRun layout body work prime head before before
  | add {after : Heap} (guard : sourceLnfEnqueueGuard before.heap layout body prime head = some true)
      (call : SourceNativeGraphSetRun .add before.heap (.reference work) prime after) :
      SourceLnfEnqueueRun layout body work prime head before ⟨after, before.owners⟩

theorem sourceLnfEnqueueRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {body work : Nat} {prime head : Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin work = none)
    (oldFrame : ExistingObjectFrame origin before.heap) (run : SourceLnfEnqueueRun layout body work prime head before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | skip => exact ⟨oldFrame, memory⟩
  | add guard call => exact ⟨sourceLnfFreshSet_oldFrame fresh oldFrame call, sourceLnfOverlayMemory_nativeSet memory call⟩

end LNF.Reducible.DfsD3
