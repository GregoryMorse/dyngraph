from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfRebuildCapturePayload.lean').write_text('''import LNF.Reducible.SourceUfRebuildPayloadShapes

/-! Full native non-link UF payload at actual post-rebuild capture. The DFS
    component is the SAME pre-sweep data; UF dictionaries/counts are produced
    by the actual sweep/suffix. Link rows and whole rollback remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRebuild_sweepCounterPayloadReads {before swept rebuilt : OwnedHeap}
    {self succ pred tuple counter token : Nat} {targets : UfInsertionTargets} {dfs : DfsSnapshotPayload}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (reads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse dfs)
    (sweep : SourceUfRebuildSweepRun self pred targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt) :
    ∃ data : UfInsertionPayload, data.dfs = dfs ∧ UfInsertionPayloadReads rebuilt.heap targets data := by
  have current := (sourceUfRebuild_sweepCounterSnapshotReads storage owned reads sweep suffix).2.2
  obtain ⟨⟨pe,po,pt⟩,⟨te,to,tt⟩,⟨fe,fo,ft⟩⟩ :=
    sourceUfRebuild_sweepDictionaries ⟨storage.core,storage.successors⟩ storage.predecessors sweep
  have parentTyped := (sourceUfRebuild_counterSuffixDictionaryFrame pt suffix).trans pt
  have typeTyped := (sourceUfRebuild_counterSuffixDictionaryFrame tt suffix).trans tt
  have forestTyped := (sourceUfRebuild_counterSuffixDictionaryFrame ft suffix).trans ft
  obtain ⟨a,b,c,countsTyped⟩ := sourceUfRebuild_counterSuffixCounts suffix
  let data : UfInsertionPayload :=
    ⟨dfs,snapshotStoredEntries rebuilt.heap targets.children,dfs.childOrder,
      snapshotStoredEntries rebuilt.heap targets.intervals,dfs.intervalOrder,
      fe,fo,pe,po,te,to,[.integer a,.integer b,.integer c]⟩
  exact ⟨data,rfl,⟨current,current.childrenData.typed,current.intervalData.typed,
    forestTyped,parentTyped,typeTyped,countsTyped⟩⟩

theorem sourceUfRebuild_sweepCounterCapturePayload {before swept rebuilt captured : OwnedHeap}
    {self succ pred tuple counter token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {dfs : DfsSnapshotPayload}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (reads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse dfs)
    (sweep : SourceUfRebuildSweepRun self pred targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
    (capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured) :
    ∃ data : UfInsertionPayload, data.dfs = dfs ∧
      UfInsertionPayloadReads rebuilt.heap targets data ∧
      UfInsertionPayloadContents captured.heap saved data := by
  obtain ⟨data,same,current⟩ := sourceUfRebuild_sweepCounterPayloadReads storage owned reads sweep suffix
  exact ⟨data,same,current,sourceUfInsertionCapture_savedValues current capture⟩

end LNF.Reducible.DfsD3
''')
