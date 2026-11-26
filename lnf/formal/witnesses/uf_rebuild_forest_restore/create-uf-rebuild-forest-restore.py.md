from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfRebuildForestRestore.lean').write_text('''import LNF.Reducible.SourceUfForestOrderComplete
import LNF.Reducible.SourceUfRebuildCaptureLinks

/-! Actual normal rebuild supplies complete forest enumeration and live items
    to the existing prepared capture/operations/restore theorem. This covers
    the explicit DSU operation phase, not arbitrary caller interleavings. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRebuild_sweepForestOrderComplete {before after : OwnedHeap}
    {self pred tree children intervals reverse graph parents types lp forest tuple : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    ∃ entries order, after.heap forest = some (.dictionary entries order) ∧
      ∀ key, entries key ≠ none → key ∈ order := by
  cases run with
  | rebuild evaluated sweep unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    obtain ⟨entries,order,typed,complete⟩ := sourceUfSweep_returnForestOrderComplete storage registry sweep
    have first := (ufAttributeAssign_dictionaryFrame typed lpWrite).trans typed
    have second := (ufAttributeAssign_dictionaryFrame first parentWrite).trans first
    exact ⟨entries,order,(ufAttributeAssign_dictionaryFrame second typeWrite).trans second,complete⟩

theorem sourceUfRebuild_sweepCounterForestInputs {before swept rebuilt : OwnedHeap}
    {self pred tree children intervals reverse graph parents types lp forest tuple counter counts : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (sweep : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter counts swept rebuilt) :
    ∃ entries order, rebuilt.heap forest = some (.dictionary entries order) ∧
      (∀ key, entries key ≠ none → key ∈ order) ∧
      (∀ key item, entries key = some (.reference item) → ∃ object, rebuilt.heap item = some object) := by
  obtain ⟨entries,order,typed,complete⟩ := sourceUfRebuild_sweepForestOrderComplete storage registry sweep
  obtain ⟨actualEntries,actualOrder,actualTyped,values⟩ := sourceUfRebuild_sweepForestItems storage registry sweep
  rcases Object.dictionary.inj (Option.some.inj (typed.symm.trans actualTyped)) with ⟨rfl,rfl⟩
  refine ⟨entries,order,(sourceUfRebuild_counterSuffixDictionaryFrame actualTyped suffix).trans actualTyped,complete,?_⟩
  intro key item entry
  have read := sourceUfRebuild_counterSuffixValueFrame (values key item entry) suffix
  obtain ⟨fields,fieldOrder,itemTyped⟩ := ufReadAttribute_beforeType read
  exact ⟨_,itemTyped⟩

theorem sourceUfRebuild_captureOperations_restoreForest {before swept rebuilt captured changed after : OwnedHeap}
    {self pred graph tuple counter : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (registry : GraphCellRegistry before pred)
    (sweep : SourceUfRebuildSweepRun self pred targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
    (capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured)
    (operations : SourceUfOperationsRun captured changed)
    (restore : SourceUfRestoreValuesRun saved.linksList changed after) :
    ∀ key item, readSubscript rebuilt.heap (.reference targets.forest) (.integer key) = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent rebuilt.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank rebuilt.heap item := by
  obtain ⟨entries,order,typed,complete,items⟩ := sourceUfRebuild_sweepCounterForestInputs storage registry sweep suffix
  have result := sourceUfInsertionCapture_restore_forest typed complete items capture operations restore
  intro key item read
  exact result key item (by simpa only [readSubscript,typed] using read)

end LNF.Reducible.DfsD3
''')
