module

public import LNF.Reducible.SourceUfLoopDfsContainers

public section

/-! Original pred/root/enabled-level receiver identity and contents at helper exit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfCapture_restore_pointerFrame
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self address target : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {childRows intervalRows : List UfSavedRow} {outer : List Value} {name : String}
    (field : readAttribute before.heap (.reference address) name = some (.reference target))
    (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (nonTree : name ≠ "dfs_tree") (nonIntervals : name ≠ "dfs_int") (nonReverse : name ≠ "dfs_revint")
    (nonLp : name ≠ "lp") (nonLoopParent : name ≠ "loopParent") (nonType : name ≠ "looptype")
    (nonCount : name ≠ "loopcounts") (nonWork : name ≠ "work") (nonSize : name ≠ "last_size")
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    readAttribute final.heap (.reference address) name = some (.reference target) := by
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType field
  have capturedFrame := sourceUfInsertionCapture_existingFrame capture _ _ typed
  have capturedField : readAttribute captured.heap (.reference address) name = some (.reference target) := by
    simpa only [readAttribute,capturedFrame] using field
  have probeFrame := sourceUfOperations_namedFieldFrame (address := address) nonParent nonRank operations
  have prefixFrame := sourceUfPrefix_namedFieldFrame (address := address) nonTree nonIntervals nonReverse prefixRun
  have prefixField := prefixFrame.trans (probeFrame.trans capturedField)
  obtain ⟨currentEntries,currentOrder,currentTyped⟩ := ufReadAttribute_beforeType prefixField
  have childFrame := sourceUfOldRowsRestore_attributeFrame currentTyped childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans currentTyped) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans currentTyped)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans currentTyped))) reverseRestore
  have atForest : readAttribute after.heap (.reference address) name = some (.reference target) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using prefixField
  have atLoop : readAttribute forestAfter.heap (.reference address) name = some (.reference target) := by
    cases forestRun with
    | restore lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
      exact sourceUfForestSuffix_pointerFrame atForest nonLp nonParent nonRank lpWrite forestRestore linksRestore
  exact sourceUfLoopRestore_pointerFrame atLoop nonLoopParent nonType nonCount nonWork nonSize loopRun

theorem sourceUfInsertionRestore_loopDfsFrames
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
    {outer : List Value} {lpAttrs : String → Option Value} {lpOrder : List String}
    (forestOwnedBefore : before.owners targets.forest = some (.privateStorage 72))
    (lpTyped : before.heap targets.lp = some (.attributes lpAttrs lpOrder))
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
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
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) : UfDfsAuxiliaryRestored final.heap targets.tree data.dfs := by
  have dfs := sourceUfInsertionRestore_forestLinks_dfsFrames forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave
    intervalRestore reverseRestore forestRun
  have dictionaries := sourceUfInsertionRestore_loopDictionaries forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have counts := sourceUfInsertionRestore_loopCountsAndSchedule forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have tupleCaptured := sourceUfInsertionCapture_tuple capture
  have tupleProbe := (sourceUfOperations_arrayFrame tupleCaptured operations).trans tupleCaptured
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans tupleProbe))
  have dictionaryFrame : ∀ address entries order,
      before.heap address = some (.dictionary entries order) →
      forestAfter.heap address = some (.dictionary entries order) →
      final.heap address = some (.dictionary entries order) := by
    intro address entries order typed restored
    by_cases parentAlias : address = targets.parents
    · have original : final.heap address = before.heap address := by simpa only [parentAlias] using dictionaries.1
      exact original.trans typed
    by_cases typeAlias : address = targets.types
    · have original : final.heap address = before.heap address := by simpa only [typeAlias] using dictionaries.2
      exact original.trans typed
    exact (sourceUfLoopRestore_dictionaryFrame outerValues restored parentAlias typeAlias loopRun).trans restored
  have arrayFrame : ∀ address values, before.heap address = some (.array values) →
      forestAfter.heap address = some (.array values) → final.heap address = some (.array values) := by
    intro address values typed restored
    by_cases countAlias : address = targets.counts
    · have original : final.heap address = before.heap address := by simpa only [countAlias] using counts.1
      exact original.trans typed
    exact (sourceUfLoopRestore_arrayFrame outerValues restored countAlias loopRun).trans restored
  have pointerFrame : ∀ name address,
      name ≠ "parent" → name ≠ "rank" → name ≠ "dfs_tree" → name ≠ "dfs_int" → name ≠ "dfs_revint" →
      name ≠ "lp" → name ≠ "loopParent" → name ≠ "looptype" → name ≠ "loopcounts" → name ≠ "work" → name ≠ "last_size" →
      readAttribute before.heap (.reference targets.tree) name = some (.reference address) →
      readAttribute final.heap (.reference targets.tree) name = some (.reference address) := by
    intro name address nonParent nonRank nonTree nonIntervals nonReverse nonLp nonLoopParent nonType nonCount nonWork nonSize field
    exact sourceUfCapture_restore_pointerFrame field nonParent nonRank nonTree nonIntervals nonReverse nonLp
      nonLoopParent nonType nonCount nonWork nonSize capture operations prefixRun childRestore interleave intervalRestore
      reverseRestore forestRun loopRun
  have bindReceiver : ∀ name old current,
      name ≠ "loopParent" → name ≠ "looptype" → name ≠ "loopcounts" → name ≠ "work" → name ≠ "last_size" →
      readAttribute final.heap (.reference targets.tree) name = some (.reference old) →
      readAttribute forestAfter.heap (.reference targets.tree) name = some (.reference current) → old = current := by
    intro name old current nonParent nonType nonCount nonWork nonSize finalField forestField
    have retained := sourceUfLoopRestore_pointerFrame forestField nonParent nonType nonCount nonWork nonSize loopRun
    exact Value.reference.inj (Option.some.inj (finalField.symm.trans retained))
  obtain ⟨parent,parentField,parentTyped⟩ := reads.dfs.parentsData
  obtain ⟨root,rootField,rootTyped⟩ := reads.dfs.rootsData
  obtain ⟨currentParent,currentParentField,currentParentTyped⟩ := dfs.1.parents
  obtain ⟨currentRoot,currentRootField,currentRootTyped⟩ := dfs.1.roots
  have finalParent := pointerFrame "pred" parent (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) parentField
  have finalRoot := pointerFrame "root_succ" root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rootField
  have parentSame := bindReceiver "pred" parent currentParent (by decide) (by decide) (by decide) (by decide) (by decide) finalParent currentParentField
  have rootSame := bindReceiver "root_succ" root currentRoot (by decide) (by decide) (by decide) (by decide) (by decide) finalRoot currentRootField
  subst currentParent currentRoot
  refine ⟨⟨parent,finalParent,dictionaryFrame _ _ _ parentTyped currentParentTyped⟩,
    ⟨root,finalRoot,arrayFrame _ _ rootTyped currentRootTyped⟩,?_⟩
  intro entries order present
  have levelInput : readAttribute before.heap (.reference targets.tree) "use_depth" = some (.boolean true) ∧
      ∃ address, readAttribute before.heap (.reference targets.tree) "level" = some (.reference address) ∧
        before.heap address = some (.dictionary entries order) := by
    simpa only [present,SnapshotLevelReads] using reads.dfs.levelData
  obtain ⟨level,levelField,levelTyped⟩ := levelInput.2
  obtain ⟨currentLevel,currentLevelField,currentLevelTyped⟩ := dfs.1.level entries order present
  have finalLevel := pointerFrame "level" level (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) levelField
  have levelSame := bindReceiver "level" level currentLevel (by decide) (by decide) (by decide) (by decide) (by decide) finalLevel currentLevelField
  subst currentLevel
  exact ⟨level,finalLevel,dictionaryFrame _ _ _ levelTyped currentLevelTyped⟩

end LNF.Reducible.DfsD3
