module

public import LNF.Reducible.SourceUfNamedFields

public section

/-! Bind the original lp forest receiver and outer locals through actual UF
    writes and DFS restores. No unchanged receiver after-state is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfForest_readField {heap : Heap} {self forest : Nat}
    (read : sourceOfflineDsuForest heap self = some forest) :
    readAttribute heap (.reference self) "djs_forest" = some (.reference forest) := by
  cases field : readAttribute heap (.reference self) "djs_forest" <;> simp [sourceOfflineDsuForest,field] at read
  rename_i value
  cases value <;> simp at read
  cases read
  rfl

theorem ufReadAttribute_beforeType {heap : Heap} {address : Nat} {name : String} {value : Value}
    (read : readAttribute heap (.reference address) name = some value) :
    ∃ entries order, heap address = some (.attributes entries order) := by
  cases typed : heap address <;> simp [readAttribute,typed] at read
  rename_i object
  cases object <;> simp at read
  exact ⟨_,_,rfl⟩

theorem sourceUfInsertionCapture_forestField {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {attrs : String → Option Value} {order : List String}
    (typed : before.heap targets.lp = some (.attributes attrs order))
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    readAttribute before.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have frame := existingObjects_trans (sourceDfsSnapshot_existingFrame dfs)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy) (sourceSnapshotShallowDictionary_existingFrame intCopy))
    simpa only [existingObjects_attribute frame typed "djs_forest"] using sourceUfForest_readField forestRead

theorem sourceUfSavedRowsRestoreLoop_attributeFrame {before after : OwnedHeap} {oldRows savedRows address : Nat}
    {rows : List UfSavedRow} {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next head tail ih =>
    cases head with
    | restore targetRead sourceRead slice =>
      have first := arrayMutation_attributes _ _ (arraySliceAssign_mutation slice) _ _ _ typed
      exact (ih (first.trans typed)).trans first

theorem sourceUfOldRowsRestore_attributeFrame {before after : OwnedHeap} {target oldRows savedRows address : Nat}
    {rows : List UfSavedRow} {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore rowsRun dictionaryRun =>
    cases rowsRun with
    | restore iteration keys loop =>
      have first := sourceUfSavedRowsRestoreLoop_attributeFrame typed loop
      exact (sourceShallowRestore_attributeFrame (first.trans typed) dictionaryRun).trans first

theorem sourceUfOptionalLevel_attributeFrame {before after : OwnedHeap} {tree address : Nat} {source : Value}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : SourceOptionalLevelRestoreRun tree source before after) : after.heap address = before.heap address := by
  cases run with
  | skipped => rfl
  | enabled field restore => exact sourceShallowRestore_attributeFrame typed restore

theorem sourceUfInterleave_attributeFrame {before after : OwnedHeap} {tree address : Nat} {snapshot : DfsRestoreInputs}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : SourceUfDfsInterleaveRun tree snapshot before after) : after.heap address = before.heap address := by
  cases run with
  | restore parentField pred rootField roots level =>
    have first := sourceShallowRestore_attributeFrame typed pred
    have second := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (first.trans typed)
    have third : _ := second.trans (first.trans typed)
    exact (sourceUfOptionalLevel_attributeFrame third level).trans (second.trans first)

theorem sourceUfInsertionRestore_forestReceiver
    {before captured probe prefixState childState interState rowState after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {childRows intervalRows : List UfSavedRow} {outer : List Value}
    {attrs : String → Option Value} {order : List String}
    (typed : before.heap targets.lp = some (.attributes attrs order))
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple probe outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after) :
    outer[6]? = some (.reference targets.lp) ∧
    outer[7]? = some (.reference saved.forestValues) ∧
    outer[8]? = some (.reference saved.linksList) ∧
    readAttribute after.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  have original := sourceUfInsertionCapture_forestField typed capture
  have capturedFrame := sourceUfInsertionCapture_existingFrame capture _ _ typed
  have capturedField : readAttribute captured.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,capturedFrame] using original
  have probeFrame := sourceUfOperations_namedFieldFrame (address := targets.lp) (name := "djs_forest") (by decide) (by decide) operations
  have prefixFrame := sourceUfPrefix_namedFieldFrame (address := targets.lp) (name := "djs_forest") (by decide) (by decide) (by decide) prefixRun
  have prefixField := prefixFrame.trans (probeFrame.trans capturedField)
  obtain ⟨currentEntries,currentOrder,currentTyped⟩ := ufReadAttribute_beforeType prefixField
  have childFrame := sourceUfOldRowsRestore_attributeFrame currentTyped childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans currentTyped) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans currentTyped)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans currentTyped))) reverseRestore
  have field : readAttribute after.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using prefixField
  have tupleTyped := sourceUfInsertionCapture_tuple capture
  have tupleProbe := (sourceUfOperations_arrayFrame tupleTyped operations).trans tupleTyped
  cases outerUnpack with
  | unpack read length =>
    have equal := Object.array.inj (Option.some.inj (read.symm.trans tupleProbe))
    exact ⟨by simp [equal,ufInsertionTupleValues],by simp [equal,ufInsertionTupleValues],
      by simp [equal,ufInsertionTupleValues],field⟩

end LNF.Reducible.DfsD3
