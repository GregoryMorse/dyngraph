from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfRebuildCaptureLinks.lean').write_text('''import LNF.Reducible.SourceUfSweepForestItems
import LNF.Reducible.SourceUfRebuildCapturePayload

/-! Actual rebuild output binds prepared saved links and non-link contents.
    Item identity comes from constructor/forest entries; parent/rank values
    are read by the actual capture. No pre-capture UF payload oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRebuild_sweepForestItems {before after : OwnedHeap}
    {self pred tree children intervals reverse graph parents types lp forest tuple : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    ∃ entries order, after.heap forest = some (.dictionary entries order) ∧
      ∀ key item, entries key = some (.reference item) →
        readAttribute after.heap (.reference item) "value" = some (.integer key) := by
  cases run with
  | rebuild evaluated sweep unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    obtain ⟨entries,order,typed,values,_⟩ := sourceUfSweep_returnForestItems storage registry sweep
    have first := (ufAttributeAssign_dictionaryFrame typed lpWrite).trans typed
    have second := (ufAttributeAssign_dictionaryFrame first parentWrite).trans first
    refine ⟨entries,order,(ufAttributeAssign_dictionaryFrame second typeWrite).trans second,?_⟩
    intro key item entry
    exact (ufAttributeAssign_namedFieldFrame (by decide : "value" ≠ "looptype") typeWrite).trans
      ((ufAttributeAssign_namedFieldFrame (by decide : "value" ≠ "loopParent") parentWrite).trans
        ((ufAttributeAssign_namedFieldFrame (by decide : "value" ≠ "lp") lpWrite).trans (values key item entry)))

theorem sourceUfRebuild_counterSuffixValueFrame {before after : OwnedHeap} {address self counter counts : Nat}
    {value : Value} (read : readAttribute before.heap (.reference address) "value" = some value)
    (run : SourceUfRebuildCounterSuffixRun self counter counts before after) :
    readAttribute after.heap (.reference address) "value" = some value := by
  cases run with
  | suffix typeRead valuesRead counterCall selfGet redGet irrGet listCall countsWrite workWrite sizeRead sizeWrite rebuildsRead rebuildsWrite =>
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType read
    have frame := existingObjects_trans (allocateOwned_existingObjects counterCall) (allocateOwned_existingObjects listCall)
    have listed := (existingObjects_attribute frame typed "value").trans read
    have first := (ufAttributeAssign_namedFieldFrame (by decide : "value" ≠ "loopcounts") countsWrite).trans listed
    have second := (ufAttributeAssign_namedFieldFrame (by decide : "value" ≠ "work") workWrite).trans first
    have third := (ufAttributeAssign_namedFieldFrame (by decide : "value" ≠ "last_size") sizeWrite).trans second
    exact (ufAttributeAssign_namedFieldFrame (by decide : "value" ≠ "rebuilds") rebuildsWrite).trans third

theorem sourceUfRebuild_sweepCounterCaptureLinks {before swept rebuilt captured : OwnedHeap}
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
      UfInsertionPayloadContents captured.heap saved data ∧
      UfCapturedLinksReads rebuilt.heap links ∧
      captured.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
      UfSavedLinksContents captured.heap links ∧
      UfCapturedForestRefs rebuilt.heap targets.forest links ∧ links.map UfSavedLink.key = data.forestOrder := by
  obtain ⟨data,same,current,contents⟩ := sourceUfRebuild_sweepCounterCapturePayload storage owned reads sweep suffix capture
  obtain ⟨entries,order,typed,values⟩ :=
    sourceUfRebuild_sweepForestItems ⟨storage.core,storage.successors⟩ storage.predecessors sweep
  have finalTyped := (sourceUfRebuild_counterSuffixDictionaryFrame typed suffix).trans typed
  have equal := Object.dictionary.inj (Option.some.inj (finalTyped.symm.trans current.forest))
  rcases equal with ⟨rfl,rfl⟩
  have items : ∀ key item, data.forest key = some (.reference item) → ∃ object, rebuilt.heap item = some object := by
    intro key item entry
    have read := sourceUfRebuild_counterSuffixValueFrame (values key item entry) suffix
    obtain ⟨fields,fieldOrder,itemTyped⟩ := ufReadAttribute_beforeType read
    exact ⟨_,itemTyped⟩
  exact ⟨data,same,current,contents,sourceUfInsertionCapture_links finalTyped items capture⟩

end LNF.Reducible.DfsD3
''')
