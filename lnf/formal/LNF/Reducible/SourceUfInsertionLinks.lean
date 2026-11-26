module

public import LNF.Reducible.SourceUfInsertionCapture

public section

/-! Bind saved links to the complete prepared insertion capture, with ordinary
    BEFORE forest/item typing. No correct saved-output premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionCapture_links {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {entries : Int → Option Value} {order : List Int}
    (forestTyped : before.heap targets.forest = some (.dictionary entries order))
    (items : ∀ key item, entries key = some (.reference item) → ∃ object, before.heap item = some object)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    UfCapturedLinksReads before.heap links ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    UfCapturedForestRefs before.heap targets.forest links ∧ links.map UfSavedLink.key = order := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have hf := existingObjects_trans (sourceDfsSnapshot_existingFrame dfs)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy)
        (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame intCopy)
          (sourceSnapshotShallowDictionary_existingFrame forestCopy)))
    have currentForest := (hf _ _ forestTyped).trans forestTyped
    have suffix := existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame parentsCopy)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame typesCopy)
        (existingObjects_trans (sourceSnapshotList_existingFrame countsCopy) (allocateOwned_existingObjects returnTuple)))
    have data := sourceUfLinksCapture_contents linkCopy
    have refs := sourceUfLinksCapture_forestRefs linkCopy
    have originalRefs : UfCapturedForestRefs before.heap targets.forest links := by
      intro link member
      simpa only [readSubscript,currentForest,forestTyped] using refs link member
    have reads : UfCapturedLinksReads before.heap links := by
      intro link member
      have entry : entries link.key = some (.reference link.item) := by
        simpa only [readSubscript,forestTyped] using originalRefs link member
      obtain ⟨object,typed⟩ := items link.key link.item entry
      have actual := sourceUfLinksCapture_reads linkCopy link member
      simpa only [sourceOfflineDsuParent,sourceOfflineDsuRank,
        existingObjects_attribute hf typed "parent",existingObjects_attribute hf typed "rank"] using actual
    refine ⟨reads,(suffix _ _ data.1).trans data.1,?_,originalRefs,sourceUfLinksCapture_keys currentForest linkCopy⟩
    intro link member
    exact (suffix _ _ (data.2 link member)).trans (data.2 link member)

theorem sourceUfInsertionCapture_restore_forest {before captured changed after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {entries : Int → Option Value} {order : List Int}
    (forestTyped : before.heap targets.forest = some (.dictionary entries order))
    (complete : ∀ key, entries key ≠ none → key ∈ order)
    (items : ∀ key item, entries key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured changed)
    (restore : SourceUfRestoreValuesRun saved.linksList changed after) :
    ∀ key item, entries key = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item := by
  obtain ⟨reads,listTyped,contents,refs,keys⟩ := sourceUfInsertionCapture_links forestTyped items capture
  have listFrame := sourceUfOperations_arrayFrame listTyped operations
  have savedContents : UfSavedLinksContents changed.heap links := by
    intro link member
    exact (sourceUfOperations_arrayFrame (contents link member) operations).trans (contents link member)
  have result := sourceUfRestoreValues_originalLinks reads (listFrame.trans listTyped) savedContents restore
  intro key item entry
  have member : key ∈ order := complete key (by rw [entry]; intro h; cases h)
  rw [← keys] at member
  obtain ⟨link,inList,equal⟩ := List.mem_map.mp member
  have lookup := refs link inList
  have same : link.item = item := by
    have equality : some (Value.reference link.item) = some (Value.reference item) :=
      lookup.symm.trans (by simp [readSubscript,forestTyped,equal,entry])
    exact Value.reference.inj (Option.some.inj equality)
  have old := reads link inList
  have restored := result link inList
  exact ⟨by simpa only [same] using restored.1.trans old.1.symm,
    by simpa only [same] using restored.2.trans old.2.symm⟩

end LNF.Reducible.DfsD3
