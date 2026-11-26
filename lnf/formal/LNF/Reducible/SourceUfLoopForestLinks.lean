module

public import LNF.Reducible.SourceUfLoopDfsFrames

public section

/-! Original forest and captured item fields survive the actual final helper tail. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfParent_readAttribute {heap : Heap} {item parent : Nat}
    (read : sourceOfflineDsuParent heap item = some parent) :
    readAttribute heap (.reference item) "parent" = some (.reference parent) := by
  cases field : readAttribute heap (.reference item) "parent" <;> simp [sourceOfflineDsuParent,field] at read
  rename_i value
  cases value <;> simp at read
  cases read
  rfl

theorem sourceUfLoopRestore_parentRankFrame {before after : OwnedHeap} {self item parent : Nat}
    {outer : List Value} (read : sourceOfflineDsuParent before.heap item = some parent)
    (run : SourceUfLoopRestoreRun self outer before after) :
    sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
    sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item := by
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType (sourceUfParent_readAttribute read)
  have parentFrame := sourceUfLoopRestore_namedFieldFrame (name := "parent") typed
    (by decide) (by decide) (by decide) (by decide) (by decide) run
  have rankFrame := sourceUfLoopRestore_namedFieldFrame (name := "rank") typed
    (by decide) (by decide) (by decide) (by decide) (by decide) run
  constructor
  · unfold sourceOfflineDsuParent
    rw [parentFrame]
  · unfold sourceOfflineDsuRank
    rw [rankFrame]

theorem sourceUfInsertionRestore_loopForestLinks
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {outer : List Value} {attrs : String → Option Value} {attrOrder : List String}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
    (forestOwnedBefore : before.owners targets.forest = some (.privateStorage 72))
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (lpTyped : before.heap targets.lp = some (.attributes attrs attrOrder))
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple probe outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childSelection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    final.heap targets.forest = before.heap targets.forest ∧
    readAttribute final.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent final.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank before.heap item) := by
  have forest := sourceUfInsertionRestore_forestLinks storage reads items lpTyped forestComplete capture operations
    outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave
    intervalRestore reverseRestore forestRun
  have dictionaries := sourceUfInsertionRestore_loopDictionaries forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have tupleCaptured := sourceUfInsertionCapture_tuple capture
  have tupleProbe := (sourceUfOperations_arrayFrame tupleCaptured operations).trans tupleCaptured
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans tupleProbe))
  have forestFinal : final.heap targets.forest = before.heap targets.forest := by
    by_cases parentAlias : targets.forest = targets.parents
    · simpa only [parentAlias] using dictionaries.1
    by_cases typeAlias : targets.forest = targets.types
    · simpa only [typeAlias] using dictionaries.2
    exact (sourceUfLoopRestore_dictionaryFrame outerValues (forest.1.trans reads.forest)
      parentAlias typeAlias loopRun).trans forest.1
  have lpFinal := sourceUfLoopRestore_pointerFrame forest.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide) loopRun
  refine ⟨forestFinal,lpFinal,?_⟩
  intro key item entry
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have inOrder : key ∈ data.forestOrder := forestComplete key (by rw [entry]; intro h; cases h)
  rw [← linkData.2.2.2.2] at inOrder
  obtain ⟨link,member,keyEqual⟩ := List.mem_map.mp inOrder
  have lookup := linkData.2.2.2.1 link member
  have itemSame : link.item = item := by
    have same : some (Value.reference link.item) = some (Value.reference item) :=
      lookup.symm.trans (by simp [readSubscript,reads.forest,keyEqual,entry])
    exact Value.reference.inj (Option.some.inj same)
  have originalParent : sourceOfflineDsuParent before.heap item = some link.parent := by
    simpa only [itemSame] using (linkData.1 link member).1
  have restored := forest.2.2 key item entry
  have parentAtTail := restored.1.trans originalParent
  have frame := sourceUfLoopRestore_parentRankFrame parentAtTail loopRun
  exact ⟨frame.1.trans restored.1,frame.2.trans restored.2⟩

end LNF.Reducible.DfsD3
