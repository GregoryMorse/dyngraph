module

public import LNF.Reducible.SourceUfForestDfsFrames

public section

/-! Capture-derived parent/type/count copies and outer locals survive the
    literal UF/DFS/forest/link sequence. No protected input oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRestoreValuesLoop_owners {before after : OwnedHeap} {values : List Value}
    (run : SourceUfRestoreValuesLoop values before after) : after.owners = before.owners := by
  induction run with
  | done => rfl
  | next reference head tail ih =>
    cases head with
    | restore itemRead parentRead rankRead parentWrite rankWrite =>
      exact ih.trans ((ownedTreeAttributeAssign_owners rankWrite).trans
        (ownedTreeAttributeAssign_owners parentWrite))

theorem sourceUfForestSuffix_owners {before bound restored after : OwnedHeap}
    {self lp forest source list : Nat}
    (lpWrite : ownedTreeAttributeAssign before self "lp" (.reference lp) = some bound)
    (forestRestore : SourceShallowDictionaryRestoreRun forest source bound restored)
    (linksRestore : SourceUfRestoreValuesRun list restored after) : after.owners = before.owners := by
  cases linksRestore with
  | restore iteration loop =>
    exact (sourceUfRestoreValuesLoop_owners loop).trans
      ((sourceUfShallowRestore_owners forestRestore).trans (ownedTreeAttributeAssign_owners lpWrite))

theorem sourceUfInsertionRestore_dfsPrivateFrame
    {before captured probe prefixState childState interState rowState after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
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
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after) :
    PrivateStorageFrame prefixState after ∧ after.owners = captured.owners := by
  have entry := sourceUfCapture_operations_prefix_entryMemory storage capture operations prefixRun
  have childMemory := sourceUfCapture_prefix_restoreChild_entryMemory storage reads capture operations prefixRun
    childSelection intervalSelection childRestore
  have history := sourceUfInsertionCapture_history storage capture
  have childOwnersCaptured := sourceUfCapture_childRowOwners storage reads capture childSelection
  have childOwnersPrefix : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) := by
    simpa only [entry.2.2] using childOwnersCaptured
  have childTargetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have childTargetPrefix : prefixState.owners targets.children = some .childDictionary := by
    simpa only [entry.2.2] using childTargetCaptured
  have childFrame := sourceUfOldRowsRestore_entryFrame entry.1 childOwnersPrefix (by intro key token; simp)
    childTargetPrefix (by intro token; simp) childRestore
  have interFrame := sourceUfInterleave_privateFrame childMemory.1 interleave
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    simpa only [interOwners,childMemory.2.2.1] using intervalOwnersCaptured
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have reverseOwnerBefore : before.owners targets.reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  have intervalOwnerCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have reverseOwnerCaptured := maintainedHistory_oldOwners storage history _ _ reverseOwnerBefore
  have intervalTarget : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners,childMemory.2.2.1] using intervalOwnerCaptured
  have intervalFrame := sourceUfOldRowsRestore_entryFrame interRegistry intervalOwners (by intro key token; simp)
    intervalTarget (by intro token; simp) intervalRestore
  have rowOwners : rowState.owners = captured.owners := intervalFrame.2.2.trans (interOwners.trans childMemory.2.2.1)
  have reverseTarget : rowState.owners targets.reverse = some .reverseDictionary := by
    simpa only [rowOwners] using reverseOwnerCaptured
  have reverseFrame := sourceShallowRestore_privateFrame reverseTarget (by intro token; simp) reverseRestore
  have frame := privateStorageFrame_trans childFrame.1
    (privateStorageFrame_trans interFrame (privateStorageFrame_trans intervalFrame.1 reverseFrame))
  exact ⟨frame,(sourceUfShallowRestore_owners reverseRestore).trans rowOwners⟩

theorem sourceUfInsertionRestore_forestOuterMemory
    {before captured probe prefixState childState interState rowState after forestAfter : OwnedHeap}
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
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter) :
    forestAfter.heap saved.parentValues = some (.dictionary data.parents data.parentOrder) ∧
    forestAfter.heap saved.typeValues = some (.dictionary data.types data.typeOrder) ∧
    forestAfter.heap saved.countValues = some (.array data.counts) ∧
    forestAfter.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    UfInsertionOuterSavedMemory forestAfter saved links := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have capturedMemory := sourceUfInsertionCapture_outerSavedMemory storage capture
  have entry := sourceUfCapture_operations_prefix_entryMemory storage capture operations prefixRun
  have tail := sourceUfInsertionRestore_dfsPrivateFrame storage reads capture operations prefixRun
    childSelection intervalSelection childRestore interleave intervalRestore reverseRestore
  have prefixParent : prefixState.owners saved.parentValues = some (.privateStorage 30) := by
    simpa only [entry.2.2] using capturedMemory.parents
  have prefixType : prefixState.owners saved.typeValues = some (.privateStorage 30) := by
    simpa only [entry.2.2] using capturedMemory.types
  have prefixCount : prefixState.owners saved.countValues = some (.privateStorage 31) := by
    simpa only [entry.2.2] using capturedMemory.counts
  have prefixTuple : prefixState.owners saved.tuple = some (.privateStorage 92) := by
    simpa only [entry.2.2] using capturedMemory.tuple
  have parentProbe := sourceUfOperations_dictionaryFrame contents.parents operations
  have parentPrefix := sourceUfRestorePrefix_dictionaryFrame (parentProbe.trans contents.parents) prefixRun
  have parentAtDfs := (tail.1 _ 30 prefixParent).1.trans (parentPrefix.trans (parentProbe.trans contents.parents))
  have typeProbe := sourceUfOperations_dictionaryFrame contents.types operations
  have typePrefix := sourceUfRestorePrefix_dictionaryFrame (typeProbe.trans contents.types) prefixRun
  have typeAtDfs := (tail.1 _ 30 prefixType).1.trans (typePrefix.trans (typeProbe.trans contents.types))
  have countProbe := sourceUfOperations_arrayFrame contents.counts operations
  have countPrefix := sourceUfRestorePrefix_arrayFrame (countProbe.trans contents.counts) prefixRun
  have countAtDfs := (tail.1 _ 31 prefixCount).1.trans (countPrefix.trans (countProbe.trans contents.counts))
  have tupleCaptured := sourceUfInsertionCapture_tuple capture
  have tupleProbe := sourceUfOperations_arrayFrame tupleCaptured operations
  have tuplePrefix := sourceUfRestorePrefix_arrayFrame (tupleProbe.trans tupleCaptured) prefixRun
  have tupleAtDfs := (tail.1 _ 92 prefixTuple).1.trans (tuplePrefix.trans (tupleProbe.trans tupleCaptured))
  have memory : UfInsertionOuterSavedMemory after saved links := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [tail.2] using capturedMemory.forest
    · simpa only [tail.2] using capturedMemory.linksOwned
    · intro link member; simpa only [tail.2] using capturedMemory.rows link member
    · simpa only [tail.2] using capturedMemory.parents
    · simpa only [tail.2] using capturedMemory.types
    · simpa only [tail.2] using capturedMemory.counts
    · simpa only [tail.2] using capturedMemory.tuple
  have history := sourceUfInsertionCapture_history storage capture
  have forestCaptured := maintainedHistory_oldOwners storage history _ _ forestOwnedBefore
  have forestOwned : after.owners targets.forest = some (.privateStorage 72) := by
    simpa only [tail.2] using forestCaptured
  have receiver := sourceUfInsertionRestore_forestReceiver lpTyped capture operations outerUnpack prefixRun
    childRestore interleave intervalRestore reverseRestore
  cases forestRun with
  | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestField forestRestore linksRestore =>
    have lpSame : lp = targets.lp := Value.reference.inj (Option.some.inj (lpLocal.symm.trans receiver.1))
    subst lp
    have fieldBound := (ufAttributeAssign_namedFieldFrame (address := targets.lp)
      (by decide : "djs_forest" ≠ "lp") lpWrite).trans receiver.2.2.2
    have forestSame : forest = targets.forest := Value.reference.inj
      (Option.some.inj ((sourceUfForest_readField forestField).symm.trans fieldBound))
    subst forest
    have finalOwners := sourceUfForestSuffix_owners lpWrite forestRestore linksRestore
    refine ⟨(sourceUfForestSuffix_dictionaryFrame parentAtDfs memory.parents forestOwned (by decide)
        lpWrite forestRestore linksRestore).trans parentAtDfs,
      (sourceUfForestSuffix_dictionaryFrame typeAtDfs memory.types forestOwned (by decide)
        lpWrite forestRestore linksRestore).trans typeAtDfs,
      (sourceUfForestSuffix_arrayFrame countAtDfs lpWrite forestRestore linksRestore).trans countAtDfs,
      (sourceUfForestSuffix_arrayFrame tupleAtDfs lpWrite forestRestore linksRestore).trans tupleAtDfs,?_⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [finalOwners] using memory.forest
    · simpa only [finalOwners] using memory.linksOwned
    · intro link member; simpa only [finalOwners] using memory.rows link member
    · simpa only [finalOwners] using memory.parents
    · simpa only [finalOwners] using memory.types
    · simpa only [finalOwners] using memory.counts
    · simpa only [finalOwners] using memory.tuple

end LNF.Reducible.DfsD3
