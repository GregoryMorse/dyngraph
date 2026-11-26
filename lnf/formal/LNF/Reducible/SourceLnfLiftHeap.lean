module

public import LNF.Reducible.SourceLnfOverlayMemory

public section

/-! Complete literal _rehang_repair.lift: native get/default, readonly header
    walk, guarded overlay write, actual singleton/record allocation and list
    append in source order. This is the clearing callback; later collapse/
    recomputation and the whole rejection path are still separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfHeaderGet (heap : Heap) (headers : Nat) (node : Int) : Option Int :=
  match heap headers with
  | some (.dictionary entries _) =>
    match entries node with
    | none => some 0
    | some (.integer header) => some header
    | _ => none
  | _ => none

def sourceLnfLiftGuard (heap : Heap) (affected intervals : Nat) (header node : Int) : Option Bool := do
  if header = 0 then return false
  let included ← nativeIntSetContains heap (.reference affected) header
  if included then return true
  let ancestor ← sourceCallerAncestor heap intervals header node
  return !ancestor

inductive SourceLnfLiftWalk (heap : Heap) (headers affected intervals : Nat) (node : Int) : Int → Int → Prop where
  | done {header : Int} (guard : sourceLnfLiftGuard heap affected intervals header node = some false) :
      SourceLnfLiftWalk heap headers affected intervals node header header
  | step {header next final : Int}
      (guard : sourceLnfLiftGuard heap affected intervals header node = some true)
      (parent : readSubscript heap (.reference headers) (.integer header) = some (.integer next))
      (tail : SourceLnfLiftWalk heap headers affected intervals node next final) :
      SourceLnfLiftWalk heap headers affected intervals node header final

inductive SourceLnfLiftRun (layout : SourceLnfOverlayLayout) (affected : Nat) (node : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | unchanged {initial : Int}
      (get : sourceLnfHeaderGet before.heap layout.headers node = some initial)
      (walk : SourceLnfLiftWalk before.heap layout.headers affected layout.intervals node initial initial) :
      SourceLnfLiftRun layout affected node before before
  | changed {initial final : Int} {written afterHeap : Heap} {singled paired : OwnedHeap} {body record : Nat}
      (get : sourceLnfHeaderGet before.heap layout.headers node = some initial)
      (walk : SourceLnfLiftWalk before.heap layout.headers affected layout.intervals node initial final)
      (different : final ≠ initial)
      (write : dictionaryWrite before.heap (.reference layout.heads) node (.integer final) = some written)
      (singleton : allocateOwned ⟨written, before.owners⟩ body (.privateStorage 53) (.set [.integer node]) = some singled)
      (tuple : allocateOwned singled record (.privateStorage 54) (.array [.none, .reference body]) = some paired)
      (append : arrayAppend paired.heap (.reference layout.committed) (.reference record) = some afterHeap) :
      SourceLnfLiftRun layout affected node before ⟨afterHeap, paired.owners⟩

theorem sourceLnfLiftRun_protect {origin : Heap} {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {affected : Nat} {node : Int} (memory : SourceLnfOverlayMemory origin before layout)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfLiftRun layout affected node before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | unchanged => exact ⟨oldFrame, memory⟩
  | changed get walk different write singleton tuple append =>
    have first := sourceLnfFreshDictionary_oldFrame memory.headsFresh oldFrame write
    have writtenMemory := sourceLnfOverlayMemory_write memory write
    have second := existingObjects_trans first (allocateOwned_existingObjects singleton)
    have singledMemory := sourceLnfOverlayMemory_allocate writtenMemory singleton
    have third := existingObjects_trans second (allocateOwned_existingObjects tuple)
    have pairedMemory := sourceLnfOverlayMemory_allocate singledMemory tuple
    exact ⟨sourceLnfFreshArrayAppend_oldFrame pairedMemory.committedFresh third append,
      sourceLnfOverlayMemory_append pairedMemory append⟩

inductive SourceLnfLiftListRun (layout : SourceLnfOverlayLayout) (affected : Nat) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfLiftListRun layout affected [] state state
  | step {node : Int} {rest : List Int} {before middle after : OwnedHeap}
      (lift : SourceLnfLiftRun layout affected node before middle)
      (tail : SourceLnfLiftListRun layout affected rest middle after) : SourceLnfLiftListRun layout affected (node :: rest) before after

theorem sourceLnfLiftListRun_protect {origin : Heap} {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {affected : Nat} {nodes : List Int} (memory : SourceLnfOverlayMemory origin before layout)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfLiftListRun layout affected nodes before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | step lift tail ih =>
    have first := sourceLnfLiftRun_protect memory oldFrame lift
    exact ih first.2 first.1

theorem sourceMakeOverlay_lifts_originalFields {before made after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {affected : Nat} {nodes : List Int} (live : StorageLive before)
    (make : SourceMakeLnfOverlayRun layout before made)
    (lifts : SourceLnfLiftListRun layout affected nodes made after) :
    ExistingObjectFrame before.heap after.heap ∧ SourceLnfOverlayMemory before.heap after layout :=
  sourceLnfLiftListRun_protect (sourceMakeLnfOverlay_memory live make) (sourceMakeLnfOverlay_existingFrame make) lifts

theorem sourceMakeOverlay_lifts_DFSData {before made after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {affected tree children intervals reverse : Nat} {nodes : List Int} {data : DfsSnapshotPayload}
    (live : StorageLive before) (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (make : SourceMakeLnfOverlayRun layout before made)
    (lifts : SourceLnfLiftListRun layout affected nodes made after) : DfsSnapshotReads after.heap tree children intervals reverse data := by
  have frame := (sourceMakeOverlay_lifts_originalFields live make lifts).1
  exact dfsSnapshotReads_nonSetFrame reads (fun address object typed nonSet => frame address object typed)

end LNF.Reducible.DfsD3
