module

public import LNF.Reducible.SourceUfItemFrames

public section

/-! Entire original native UF items, including attribute map and native order.
BEFORE item/self separation remains an explicit constructor/caller obligation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRank_readAttribute {heap : Heap} {item : Nat} {rank : Int}
    (read : sourceOfflineDsuRank heap item = some rank) :
    readAttribute heap (.reference item) "rank" = some (.integer rank) := by
  cases field : readAttribute heap (.reference item) "rank" <;> simp [sourceOfflineDsuRank,field] at read
  rename_i value
  cases value <;> simp at read
  cases read
  rfl

theorem sourceUfInsertionRestore_wholeItems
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
    ∀ key item fields order, data.forest key = some (.reference item) →
      before.heap item = some (.attributes fields order) → item ≠ self →
      final.heap item = before.heap item := by
  have restored := sourceUfInsertionRestore_loopForestLinks forestOwnedBefore storage reads items lpTyped
    forestComplete capture operations outerUnpack prefixRun childSelection intervalSelection childComplete
    intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  intro key item fields order entry typed different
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
  have originalRank : sourceOfflineDsuRank before.heap item = some link.rank := by
    simpa only [itemSame] using (linkData.1 link member).2
  have parentBefore := sourceUfParent_readAttribute originalParent
  have rankBefore := sourceUfRank_readAttribute originalRank
  have parentPresent : fields "parent" ≠ none := by
    intro missing
    simp only [readAttribute,typed,missing] at parentBefore
    cases parentBefore
  have rankPresent : fields "rank" ≠ none := by
    intro missing
    simp only [readAttribute,typed,missing] at rankBefore
    cases rankBefore
  have frame := sourceUfCapture_restore_itemFrame ⟨fields,typed,parentPresent,rankPresent⟩ different
    capture operations prefixRun childRestore interleave intervalRestore reverseRestore forestRun loopRun
  obtain ⟨newFields,newTyped,newParent,newRank⟩ := frame.1
  have linkRestored := restored.2.2 key item entry
  have parentAfter := sourceUfParent_readAttribute (linkRestored.1.trans originalParent)
  have rankAfter := sourceUfRank_readAttribute (linkRestored.2.trans originalRank)
  have fieldsSame : newFields = fields := by
    funext name
    by_cases parentName : name = "parent"
    · subst name
      simpa only [readAttribute,newTyped,typed] using parentAfter.trans parentBefore.symm
    by_cases rankName : name = "rank"
    · subst name
      simpa only [readAttribute,newTyped,typed] using rankAfter.trans rankBefore.symm
    simpa only [readAttribute,newTyped,typed] using frame.2 name parentName rankName
  have finalOriginal : final.heap item = some (.attributes fields order) := by
    simpa only [fieldsSame] using newTyped
  exact finalOriginal.trans typed.symm

end LNF.Reducible.DfsD3
