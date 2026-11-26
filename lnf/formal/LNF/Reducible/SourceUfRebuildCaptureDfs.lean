module

public import LNF.Reducible.SourceUfRebuildSweepSnapshot
import LNF.Reducible.SourceUfInsertionValues
import LNF.Reducible.SourceCallerRootSnapshotReads

public section

/-! Actual normal rebuild tail followed by prepared insertion capture.
    The saved DFS payload is derived from BEFORE-sweep native reads, not an
    assumed full payload at the capture boundary. Other UF fields are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRebuild_sweepCounterCaptureDfs {before swept rebuilt captured : OwnedHeap}
    {self succ pred parents types lp forest tuple counter counts token : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (reads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse data)
    (sweep : SourceUfRebuildSweepRun self pred targets.tree targets.intervals targets.reverse
      parents types lp forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter counts swept rebuilt)
    (capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured) :
    DfsSnapshotContents captured.heap saved.dfs data ∧
    captured.heap saved.dfsTuple = some (.array (snapshotTupleValues saved.dfs)) ∧
    DfsSnapshotReads captured.heap targets.tree targets.children targets.intervals targets.reverse data := by
  have current := (sourceUfRebuild_sweepCounterSnapshotReads storage owned reads sweep suffix).2.2
  have finalReads := dfsSnapshotReads_existingObjects current (sourceUfInsertionCapture_existingFrame capture)
  cases capture with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have tailFrame := existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame intCopy)
        (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame forestCopy)
          (existingObjects_trans (sourceUfLinksCapture_existingFrame linkCopy)
            (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame parentsCopy)
              (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame typesCopy)
                (existingObjects_trans (sourceSnapshotList_existingFrame countsCopy)
                  (allocateOwned_existingObjects returnTuple)))))))
    have tupleRead := sourceDfsSnapshot_tupleContents dfs
    exact ⟨ufDfsSnapshotContents_frame (sourceDfsSnapshot_contents current dfs) tailFrame,
      (tailFrame _ _ tupleRead).trans tupleRead,finalReads⟩

end LNF.Reducible.DfsD3
