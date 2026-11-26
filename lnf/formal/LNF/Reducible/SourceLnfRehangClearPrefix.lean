module

public import LNF.Reducible.SourceLnfAffectedRun

public section

/-! Actual initializer, interposed affected construction, moved/header clearing.
    This complete prefix preserves every original object, including set aliases.
    Later collapse/recomputation and caller rejection control remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfRehangClearPrefixRun (layout : SourceLnfOverlayLayout) (types moved affected : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | execute {made collected after : OwnedHeap}
      (make : SourceMakeLnfOverlayRun layout before made)
      (collect : SourceLnfAffectedRun layout types moved affected made collected)
      (clear : SourceLnfClearRun layout moved affected collected after) :
      SourceLnfRehangClearPrefixRun layout types moved affected before after

theorem sourceLnfRehangClearPrefix_originalFields {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {types moved affected : Nat} (live : StorageLive before)
    (run : SourceLnfRehangClearPrefixRun layout types moved affected before after) :
    ExistingObjectFrame before.heap after.heap ∧ SourceLnfOverlayMemory before.heap after layout ∧ before.heap affected = none := by
  cases run with
  | execute make collect clear =>
    have first := sourceLnfAffectedRun_protect (sourceMakeLnfOverlay_memory live make)
      (sourceMakeLnfOverlay_existingFrame make) collect
    have second := sourceLnfClearRun_protect first.2.1 first.1 clear
    exact ⟨second.1, second.2, first.2.2⟩

theorem sourceLnfRehangClearPrefix_maintainedLNF {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {types moved affected counts : Nat} {countValues : List Value}
    {headerValues typeValues : Int → Option Value} {headerOrder typeOrder : List Int}
    (live : StorageLive before) (countsRead : before.heap counts = some (.array countValues))
    (headersRead : before.heap layout.headers = some (.dictionary headerValues headerOrder))
    (typesRead : before.heap types = some (.dictionary typeValues typeOrder))
    (run : SourceLnfRehangClearPrefixRun layout types moved affected before after) :
    after.heap counts = before.heap counts ∧ after.heap layout.headers = before.heap layout.headers ∧ after.heap types = before.heap types := by
  have frame := (sourceLnfRehangClearPrefix_originalFields live run).1
  exact ⟨frame _ _ countsRead, frame _ _ headersRead, frame _ _ typesRead⟩

theorem sourceLnfRehangClearPrefix_DFSData {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {types moved affected tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    (live : StorageLive before) (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceLnfRehangClearPrefixRun layout types moved affected before after) :
    DfsSnapshotReads after.heap tree children intervals reverse data :=
  dfsSnapshotReads_nonSetFrame reads (fun address object typed _ =>
    (sourceLnfRehangClearPrefix_originalFields live run).1 address object typed)

end LNF.Reducible.DfsD3
