module

public import LNF.Reducible.SourceUfForestReceiver
import LNF.Reducible.SourceDfsRestoreTargetAliases

public section

/-! Actual lp assignment, forest clear/update and arbitrary saved-value
    restore loop. Original receiver/local values and saved inputs are derived
    from capture and intervening runs; source reads bind the actual loop. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfForestRestoreRun (self : Nat) (outer : List Value) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {lp forest source list : Nat} {bound restored after : OwnedHeap}
      (lpLocal : outer[6]? = some (.reference lp))
      (forestLocal : outer[7]? = some (.reference source))
      (linksLocal : outer[8]? = some (.reference list))
      (lpWrite : ownedTreeAttributeAssign before self "lp" (.reference lp) = some bound)
      (forestField : sourceOfflineDsuForest bound.heap lp = some forest)
      (forestRestore : SourceShallowDictionaryRestoreRun forest source bound restored)
      (linksRestore : SourceUfRestoreValuesRun list restored after) : SourceUfForestRestoreRun self outer before after

theorem sourceUfInsertionCapture_forestSeparate {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap targets.forest = some (.dictionary entries order))
    (capture : SourceUfInsertionCaptureRun self targets saved before links after) : saved.forestValues ≠ targets.forest := by
  cases capture with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have frame := existingObjects_trans (sourceDfsSnapshot_existingFrame dfs)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy) (sourceSnapshotShallowDictionary_existingFrame intCopy))
    have current := (frame _ _ typed).trans typed
    cases forestCopy with
    | copy read allocate =>
      intro same
      have fresh := allocateOwned_fresh allocate
      rw [same,current] at fresh
      cases fresh

theorem sourceUfRestoreValuesLoop_dictionaryFrame {before after : OwnedHeap} {values : List Value} {address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfRestoreValuesLoop values before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next reference head tail ih =>
    cases head with
    | restore itemRead parentRead rankRead parentWrite rankWrite =>
      have first := ufAttributeAssign_dictionaryFrame typed parentWrite
      have second := ufAttributeAssign_dictionaryFrame (first.trans typed) rankWrite
      exact (ih (second.trans (first.trans typed))).trans (second.trans first)

theorem sourceUfRestoreValuesLoop_namedFieldFrame {before after : OwnedHeap} {values : List Value} {address : Nat} {name : String}
    (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (run : SourceUfRestoreValuesLoop values before after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  induction run with
  | done => rfl
  | next reference head tail ih =>
    cases head with
    | restore itemRead parentRead rankRead parentWrite rankWrite =>
      exact ih.trans ((ufAttributeAssign_namedFieldFrame nonRank rankWrite).trans (ufAttributeAssign_namedFieldFrame nonParent parentWrite))

theorem sourceUfInsertionRestore_forestLinks
    {before captured probe prefixState childState interState rowState after forestAfter : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {outer : List Value} {attrs : String → Option Value} {attrOrder : List String}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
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
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter) :
    forestAfter.heap targets.forest = before.heap targets.forest ∧
    readAttribute forestAfter.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent forestAfter.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank forestAfter.heap item = sourceOfflineDsuRank before.heap item) := by
  have inputs := sourceUfInsertionRestore_forestInputs storage reads items capture operations prefixRun
    childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have receiver := sourceUfInsertionRestore_forestReceiver lpTyped capture operations outerUnpack prefixRun
    childRestore interleave intervalRestore reverseRestore
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have separate := sourceUfInsertionCapture_forestSeparate reads.forest capture
  cases forestRun with
  | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestField forestRestore linksRestore =>
    have lpSame : lp = targets.lp := Value.reference.inj (Option.some.inj (lpLocal.symm.trans receiver.1))
    have sourceSame : source = saved.forestValues := Value.reference.inj (Option.some.inj (forestLocal.symm.trans receiver.2.1))
    have listSame : list = saved.linksList := Value.reference.inj (Option.some.inj (linksLocal.symm.trans receiver.2.2.1))
    subst lp source list
    have boundField := (ufAttributeAssign_namedFieldFrame (address := targets.lp) (by decide : "djs_forest" ≠ "lp") lpWrite).trans receiver.2.2.2
    have actualField := sourceUfForest_readField forestField
    have forestSame : forest = targets.forest := Value.reference.inj (Option.some.inj (actualField.symm.trans boundField))
    subst forest
    have savedForest := (ufAttributeAssign_dictionaryFrame inputs.1 lpWrite).trans inputs.1
    have restoredForest := sourceShallowRestore_data savedForest separate forestRestore
    have listBound := (ufAttributeAssign_arrayFrame inputs.2.1 lpWrite).trans inputs.2.1
    have listRestored := (sourceShallowRestore_arrayFrame listBound forestRestore).trans listBound
    have rowsRestored : UfSavedLinksContents restored.heap links := by
      intro link member
      have typed := inputs.2.2.1 link member
      have boundTyped := (ufAttributeAssign_arrayFrame typed lpWrite).trans typed
      exact (sourceShallowRestore_arrayFrame boundTyped forestRestore).trans boundTyped
    have restoredLinks := sourceUfRestoreValues_originalLinks linkData.1 listRestored rowsRestored linksRestore
    have lpRead : readAttribute bound.heap (.reference self) "lp" = some (.reference targets.lp) := by
      rw [ufAttributeAssign_read lpWrite "lp"]
      simp only [ite_true]
    obtain ⟨selfEntries,selfOrder,selfTyped⟩ := ufReadAttribute_beforeType lpRead
    have selfFrame := sourceShallowRestore_attributeFrame selfTyped forestRestore
    have lpAtRestored : readAttribute restored.heap (.reference self) "lp" = some (.reference targets.lp) := by
      simpa only [readAttribute,selfFrame] using lpRead
    have dictionaryFrame : forestAfter.heap targets.forest = restored.heap targets.forest := by
      cases linksRestore with
      | restore iteration loop => exact sourceUfRestoreValuesLoop_dictionaryFrame restoredForest loop
    have lpFinal : readAttribute forestAfter.heap (.reference self) "lp" = some (.reference targets.lp) := by
      cases linksRestore with
      | restore iteration loop =>
        exact (sourceUfRestoreValuesLoop_namedFieldFrame (by decide) (by decide) loop).trans lpAtRestored
    refine ⟨dictionaryFrame.trans (restoredForest.trans reads.forest.symm),lpFinal,?_⟩
    intro key item entry
    have inOrder : key ∈ data.forestOrder := forestComplete key (by rw [entry]; intro h; cases h)
    rw [← linkData.2.2.2.2] at inOrder
    obtain ⟨link,member,keyEqual⟩ := List.mem_map.mp inOrder
    have lookup := linkData.2.2.2.1 link member
    have itemSame : link.item = item := by
      have same : some (Value.reference link.item) = some (Value.reference item) :=
        lookup.symm.trans (by simp [readSubscript,reads.forest,keyEqual,entry])
      exact Value.reference.inj (Option.some.inj same)
    have old := linkData.1 link member
    have final := restoredLinks link member
    exact ⟨by simpa only [itemSame] using final.1.trans old.1.symm,
      by simpa only [itemSame] using final.2.trans old.2.symm⟩

end LNF.Reducible.DfsD3
