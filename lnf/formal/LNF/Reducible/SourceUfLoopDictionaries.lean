module

public import LNF.Reducible.SourceUfLoopCounts

public section

/-! Both literal loop dictionary restores recover original values and native
    order. Fresh capture supplies copy separation; original targets may alias. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionCapture_loopDictionariesFresh {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    before.heap saved.parentValues = none ∧ before.heap saved.typeValues = none := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have frame := existingObjects_trans (sourceDfsSnapshot_existingFrame dfs)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy)
        (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame intCopy)
          (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame forestCopy)
            (sourceUfLinksCapture_existingFrame linkCopy))))
    have parentFrame := existingObjects_trans frame (sourceSnapshotShallowDictionary_existingFrame parentsCopy)
    constructor
    · cases parentsCopy with
      | copy read allocate => exact ufFresh_existingFrame frame (allocateOwned_fresh allocate)
    · cases typesCopy with
      | copy read allocate => exact ufFresh_existingFrame parentFrame (allocateOwned_fresh allocate)

theorem sourceUfShallowRestore_addressFrame {before after : OwnedHeap} {target source address : Nat}
    (different : address ≠ target)
    (run : SourceShallowDictionaryRestoreRun target source before after) : after.heap address = before.heap address := by
  cases run with
  | @restore cleared afterHeap clear update =>
    obtain ⟨entries,order,typed⟩ := snapshotDictionaryClear_beforeType clear
    have first : cleared address = before.heap address := by
      rw [dictionaryClear_result typed clear]
      exact replaceObject_other _ _ _ _ different
    have second : afterHeap address = cleared address := by
      cases targetTyped : cleared target <;> simp [dictionaryUpdate,targetTyped] at update
      rename_i object
      cases object <;> try simp at update
      cases sourceTyped : cleared source <;> simp [sourceTyped] at update
      rename_i sourceObject
      cases sourceObject <;> try simp at update
      rw [← update]
      exact replaceObject_other _ _ _ _ different
    exact second.trans first

theorem sourceUfLoopRestore_dictionaries {before after : OwnedHeap} {self : Nat}
    {outer : List Value} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {data : UfInsertionPayload}
    (outerValues : outer = ufInsertionTupleValues targets saved)
    (parentCopy : before.heap saved.parentValues = some (.dictionary data.parents data.parentOrder))
    (typeCopy : before.heap saved.typeValues = some (.dictionary data.types data.typeOrder))
    (parentSeparate : saved.parentValues ≠ targets.parents)
    (typeParentSeparate : saved.typeValues ≠ targets.parents)
    (typeSeparate : saved.typeValues ≠ targets.types)
    (originalAlias : targets.parents = targets.types →
      Object.dictionary data.parents data.parentOrder = .dictionary data.types data.typeOrder)
    (run : SourceUfLoopRestoreRun self outer before after) :
    after.heap targets.parents = some (.dictionary data.parents data.parentOrder) ∧
    after.heap targets.types = some (.dictionary data.types data.typeOrder) := by
  subst outer
  cases run with
  | @restore parents parentSource types typeSource counts countSource work lastSize parentBound typeBound countBound parentRestored typeRestored workBound after sliced parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    have parentSame : parents = targets.parents := by simpa [ufInsertionTupleValues] using parentLocal.symm
    have parentSourceSame : parentSource = saved.parentValues := by simpa [ufInsertionTupleValues] using parentSourceLocal.symm
    have typeSame : types = targets.types := by simpa [ufInsertionTupleValues] using typeLocal.symm
    have typeSourceSame : typeSource = saved.typeValues := by simpa [ufInsertionTupleValues] using typeSourceLocal.symm
    subst parents parentSource types typeSource
    have parentFirst := (ufAttributeAssign_dictionaryFrame parentCopy parentWrite).trans parentCopy
    have parentSecond := (ufAttributeAssign_dictionaryFrame parentFirst typeWrite).trans parentFirst
    have parentThird := (ufAttributeAssign_dictionaryFrame parentSecond countWrite).trans parentSecond
    have typeFirst := (ufAttributeAssign_dictionaryFrame typeCopy parentWrite).trans typeCopy
    have typeSecond := (ufAttributeAssign_dictionaryFrame typeFirst typeWrite).trans typeFirst
    have typeThird := (ufAttributeAssign_dictionaryFrame typeSecond countWrite).trans typeSecond
    have restoredParent := sourceShallowRestore_data parentThird parentSeparate parentRestore
    have typeAtParent := (sourceUfShallowRestore_addressFrame typeParentSeparate parentRestore).trans typeThird
    have restoredType := sourceShallowRestore_data typeAtParent typeSeparate typeRestore
    have parentAtType : typeRestored.heap targets.parents = some (.dictionary data.parents data.parentOrder) := by
      by_cases same : targets.parents = targets.types
      · rw [same]
        exact restoredType.trans (congrArg some (originalAlias same).symm)
      · exact (sourceUfShallowRestore_addressFrame same typeRestore).trans restoredParent
    have parentAtSlice := (arrayMutation_dictionary _ _ (arraySliceAssign_mutation countsRestore) _ _ _ parentAtType).trans parentAtType
    have typeAtSlice := (arrayMutation_dictionary _ _ (arraySliceAssign_mutation countsRestore) _ _ _ restoredType).trans restoredType
    have parentAtWork := (ufAttributeAssign_dictionaryFrame parentAtSlice workWrite).trans parentAtSlice
    have typeAtWork := (ufAttributeAssign_dictionaryFrame typeAtSlice workWrite).trans typeAtSlice
    exact ⟨(ufAttributeAssign_dictionaryFrame parentAtWork sizeWrite).trans parentAtWork,
      (ufAttributeAssign_dictionaryFrame typeAtWork sizeWrite).trans typeAtWork⟩

theorem sourceUfInsertionRestore_loopDictionaries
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
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    final.heap targets.parents = before.heap targets.parents ∧
    final.heap targets.types = before.heap targets.types := by
  have inputs := sourceUfInsertionRestore_forestOuterMemory forestOwnedBefore lpTyped storage reads capture operations
    outerUnpack prefixRun childSelection intervalSelection childRestore interleave intervalRestore reverseRestore forestRun
  have fresh := sourceUfInsertionCapture_loopDictionariesFresh capture
  have parentSeparate : saved.parentValues ≠ targets.parents := by
    intro same
    rw [same,reads.parents] at fresh
    cases fresh.1
  have typeParentSeparate : saved.typeValues ≠ targets.parents := by
    intro same
    rw [same,reads.parents] at fresh
    cases fresh.2
  have typeSeparate : saved.typeValues ≠ targets.types := by
    intro same
    rw [same,reads.types] at fresh
    cases fresh.2
  have originalAlias : targets.parents = targets.types →
      Object.dictionary data.parents data.parentOrder = .dictionary data.types data.typeOrder := by
    intro same
    exact Option.some.inj (reads.parents.symm.trans (by rw [same]; exact reads.types))
  have tupleCaptured := sourceUfInsertionCapture_tuple capture
  have tupleProbe := (sourceUfOperations_arrayFrame tupleCaptured operations).trans tupleCaptured
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans tupleProbe))
  have results := sourceUfLoopRestore_dictionaries outerValues inputs.1 inputs.2.1
    parentSeparate typeParentSeparate typeSeparate originalAlias loopRun
  exact ⟨results.1.trans reads.parents.symm,results.2.trans reads.types.symm⟩

end LNF.Reducible.DfsD3
