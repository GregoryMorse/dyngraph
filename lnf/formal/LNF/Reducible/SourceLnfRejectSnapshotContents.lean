module

public import LNF.Reducible.SourceLnfDeletionReject

public section

/-! Saved snapshot contents follow the callback's own actual all-object
    frame. No wanted after-payload premise. Metadata owner transport through
    the same callback is still needed before whole restore composition. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotLevelContents_existingObjects {heap after : Heap} {value : Value}
    {level : Option ((Int → Option Value) × List Int)}
    (contents : SnapshotLevelContents heap value level) (frame : ExistingObjectFrame heap after) :
    SnapshotLevelContents after value level := by
  cases level with
  | none => exact contents
  | some payload =>
    cases payload with
    | mk entries order =>
      obtain ⟨address, reference, typed⟩ := contents
      exact ⟨address, reference, (frame _ _ typed).trans typed⟩

theorem snapshotContents_existingObjects {heap after : Heap} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (contents : DfsSnapshotContents heap snapshot data) (frame : ExistingObjectFrame heap after) :
    DfsSnapshotContents after snapshot data :=
  ⟨snapshotDictionaryLists_nonSetFrame contents.children (fun address object typed _ => frame address object typed),
    (frame _ _ contents.parents).trans contents.parents, (frame _ _ contents.roots).trans contents.roots,
    snapshotLevelContents_existingObjects contents.level frame,
    snapshotDictionaryLists_nonSetFrame contents.intervals (fun address object typed _ => frame address object typed),
    (frame _ _ contents.reverse).trans contents.reverse⟩

theorem sourceLnfDeletionRejectRun_snapshotContents {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (live : StorageLive before) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceLnfDeletionRejectRun capture args before after) : DfsSnapshotContents after.heap snapshot data :=
  snapshotContents_existingObjects contents (sourceLnfDeletionRejectRun_originalFields live run)

end LNF.Reducible.DfsD3
