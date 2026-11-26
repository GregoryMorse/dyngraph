module

public import LNF.Reducible.SourceLnfLiftHeap

public section

/-! Actual moved and header-key clearing loops, including current overlay
    membership skip and affected-empty short circuit. Affected construction,
    collapse/recomputation and final rejection/commit remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfClearSkip (heap : Heap) (moved heads : Nat) (node : Int) : Option Bool := do
  if node = 0 then return true
  let movedMember ← nativeIntSetContains heap (.reference moved) node
  if movedMember then return true
  sourceGraphKeyContains heap heads node

@[expose] def sourceLnfHeaderKeys (heap : Heap) (headers : Nat) : Option (List Int) :=
  match heap headers with | some (.dictionary _ order) => some order | _ => none

inductive SourceLnfHeaderClearRun (layout : SourceLnfOverlayLayout) (moved affected : Nat) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfHeaderClearRun layout moved affected [] state state
  | skip {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceLnfClearSkip before.heap moved layout.heads node = some true)
      (tail : SourceLnfHeaderClearRun layout moved affected rest before after) :
      SourceLnfHeaderClearRun layout moved affected (node :: rest) before after
  | lift {node : Int} {rest : List Int} {before middle after : OwnedHeap}
      (guard : sourceLnfClearSkip before.heap moved layout.heads node = some false)
      (call : SourceLnfLiftRun layout affected node before middle)
      (tail : SourceLnfHeaderClearRun layout moved affected rest middle after) :
      SourceLnfHeaderClearRun layout moved affected (node :: rest) before after

theorem sourceLnfHeaderClearRun_protect {origin : Heap} {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {moved affected : Nat} {keys : List Int} (memory : SourceLnfOverlayMemory origin before layout)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfHeaderClearRun layout moved affected keys before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | skip guard tail ih => exact ih memory oldFrame
  | lift guard call tail ih =>
    have first := sourceLnfLiftRun_protect memory oldFrame call
    exact ih first.2 first.1

inductive SourceLnfClearRun (layout : SourceLnfOverlayLayout) (moved affected : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | affectedEmpty {nodes : List Int} {middle : OwnedHeap}
      (movedRead : deletionSetInts before.heap (.reference moved) = some nodes)
      (movedLifts : SourceLnfLiftListRun layout affected nodes before middle)
      (empty : deletionSetLength middle.heap affected = some 0) : SourceLnfClearRun layout moved affected before middle
  | headerScan {nodes keys : List Int} {middle after : OwnedHeap} {size : Nat}
      (movedRead : deletionSetInts before.heap (.reference moved) = some nodes)
      (movedLifts : SourceLnfLiftListRun layout affected nodes before middle)
      (sizeRead : deletionSetLength middle.heap affected = some size) (positive : 0 < size)
      (headerRead : sourceLnfHeaderKeys middle.heap layout.headers = some keys)
      (headers : SourceLnfHeaderClearRun layout moved affected keys middle after) : SourceLnfClearRun layout moved affected before after

theorem sourceLnfClearRun_protect {origin : Heap} {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {moved affected : Nat} (memory : SourceLnfOverlayMemory origin before layout)
    (oldFrame : ExistingObjectFrame origin before.heap) (run : SourceLnfClearRun layout moved affected before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | affectedEmpty movedRead movedLifts empty => exact sourceLnfLiftListRun_protect memory oldFrame movedLifts
  | headerScan movedRead movedLifts sizeRead positive headerRead headers =>
    have first := sourceLnfLiftListRun_protect memory oldFrame movedLifts
    exact sourceLnfHeaderClearRun_protect first.2 first.1 headers

theorem sourceMakeOverlay_clear_originalFields {before made after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {moved affected : Nat} (live : StorageLive before)
    (make : SourceMakeLnfOverlayRun layout before made) (clear : SourceLnfClearRun layout moved affected made after) :
    ExistingObjectFrame before.heap after.heap ∧ SourceLnfOverlayMemory before.heap after layout :=
  sourceLnfClearRun_protect (sourceMakeLnfOverlay_memory live make) (sourceMakeLnfOverlay_existingFrame make) clear

theorem sourceMakeOverlay_clear_maintainedLNF {before made after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {moved affected counts types : Nat} {countValues : List Value}
    {headerValues typeValues : Int → Option Value} {headerOrder typeOrder : List Int}
    (live : StorageLive before)
    (countsRead : before.heap counts = some (.array countValues))
    (headersRead : before.heap layout.headers = some (.dictionary headerValues headerOrder))
    (typesRead : before.heap types = some (.dictionary typeValues typeOrder))
    (make : SourceMakeLnfOverlayRun layout before made) (clear : SourceLnfClearRun layout moved affected made after) :
    after.heap counts = before.heap counts ∧ after.heap layout.headers = before.heap layout.headers ∧ after.heap types = before.heap types := by
  have frame := (sourceMakeOverlay_clear_originalFields live make clear).1
  exact ⟨frame _ _ countsRead, frame _ _ headersRead, frame _ _ typesRead⟩

end LNF.Reducible.DfsD3
