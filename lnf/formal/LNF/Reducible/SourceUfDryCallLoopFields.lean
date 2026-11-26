module

public import LNF.Reducible.SourceUfTreeReceiver
import LNF.Reducible.SourceUfLoopForestLinks
import LNF.Reducible.SourceUfLoopFrames
import LNF.Reducible.SourceUfLoopReferences

public section

/-! All restored DFS observations and original forest links survive the actual
final loop suffix, including aliases with loop targets. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDryCall_restoreLoop_treePointerFrame {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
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
    {forestAfter : OwnedHeap}
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    {final : OwnedHeap}
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final)
    {name : String} {target : Nat}
    (field : readAttribute before.heap (.reference targets.tree) name = some (.reference target))
    (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (nonTree : name ≠ "dfs_tree") (nonIntervals : name ≠ "dfs_int") (nonReverse : name ≠ "dfs_revint")
    (nonLp : name ≠ "lp") (nonLoopParent : name ≠ "loopParent") (nonType : name ≠ "looptype")
    (nonCount : name ≠ "loopcounts") (nonWork : name ≠ "work") (nonSize : name ≠ "last_size") : readAttribute final.heap (.reference targets.tree) name = some (.reference target) := by
  have caller := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have probedField : readAttribute probed.heap (.reference targets.tree) name = some (.reference target) := by
    simpa only [readAttribute,caller] using field
  have dryFrame := sourceUfDryCall_namedField nonParent probedField dry
  have prefixFrame := sourceUfPrefix_namedFieldFrame (address := targets.tree) nonTree nonIntervals nonReverse prefixRun
  have prefixField := prefixFrame.trans dryFrame
  obtain ⟨currentEntries,currentOrder,currentTyped⟩ := ufReadAttribute_beforeType prefixField
  have childFrame := sourceUfOldRowsRestore_attributeFrame currentTyped childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans currentTyped) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans currentTyped)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans currentTyped))) reverseRestore
  have atForest : readAttribute after.heap (.reference targets.tree) name = some (.reference target) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using prefixField
  have atLoop : readAttribute forestAfter.heap (.reference targets.tree) name = some (.reference target) := by
    cases forestRun with
    | restore lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
      exact sourceUfForestSuffix_pointerFrame atForest nonLp nonParent nonRank lpWrite forestRestore linksRestore
  exact sourceUfLoopRestore_pointerFrame atLoop nonLoopParent nonType nonCount nonWork nonSize loopRun
theorem sourceUfDryCall_restoreLoop_dfsFields {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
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
    {forestAfter : OwnedHeap}
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    {final : OwnedHeap}
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    UfDfsAuxiliaryRestored final.heap targets.tree data.dfs ∧
    final.heap targets.reverse = before.heap targets.reverse ∧
    final.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → final.heap address = before.heap address) ∧
    final.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → final.heap address = before.heap address) := by
  have dfsResult := sourceUfDryCall_restoreDfs_forestLinks_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun
  have state := sourceUfDryCall_restoreLoop_state storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have dictionaries := And.intro state.1 state.2.1
  have counts := And.intro state.2.2.1 (And.intro state.2.2.2.1 state.2.2.2.2.1)
  have savedInputs := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans savedInputs.2.2.2.2.1))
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
  have auxiliary : UfDfsAuxiliaryRestored final.heap targets.tree data.dfs := by
    have pointerFrame : ∀ name address,
        name ≠ "parent" → name ≠ "rank" → name ≠ "dfs_tree" → name ≠ "dfs_int" → name ≠ "dfs_revint" →
        name ≠ "lp" → name ≠ "loopParent" → name ≠ "looptype" → name ≠ "loopcounts" → name ≠ "work" → name ≠ "last_size" →
        readAttribute before.heap (.reference targets.tree) name = some (.reference address) →
        readAttribute final.heap (.reference targets.tree) name = some (.reference address) := by
      intro name address nonParent nonRank nonTree nonIntervals nonReverse nonLp nonLoopParent nonType nonCount nonWork nonSize field
      exact sourceUfDryCall_restoreLoop_treePointerFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun field nonParent nonRank nonTree nonIntervals nonReverse nonLp
        nonLoopParent nonType nonCount nonWork nonSize
  
    have bindReceiver : ∀ name old current,
        name ≠ "loopParent" → name ≠ "looptype" → name ≠ "loopcounts" → name ≠ "work" → name ≠ "last_size" →
        readAttribute final.heap (.reference targets.tree) name = some (.reference old) →
        readAttribute forestAfter.heap (.reference targets.tree) name = some (.reference current) → old = current := by
      intro name old current nonParent nonType nonCount nonWork nonSize finalField forestField
      have retained := sourceUfLoopRestore_pointerFrame forestField nonParent nonType nonCount nonWork nonSize loopRun
      exact Value.reference.inj (Option.some.inj (finalField.symm.trans retained))
    obtain ⟨parent,parentField,parentTyped⟩ := reads.dfs.parentsData
    obtain ⟨root,rootField,rootTyped⟩ := reads.dfs.rootsData
    obtain ⟨currentParent,currentParentField,currentParentTyped⟩ := dfsResult.1.parents
    obtain ⟨currentRoot,currentRootField,currentRootTyped⟩ := dfsResult.1.roots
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
    obtain ⟨currentLevel,currentLevelField,currentLevelTyped⟩ := dfsResult.1.level entries order present
    have finalLevel := pointerFrame "level" level (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) levelField
    have levelSame := bindReceiver "level" level currentLevel (by decide) (by decide) (by decide) (by decide) (by decide) finalLevel currentLevelField
    subst currentLevel
    exact ⟨level,finalLevel,dictionaryFrame _ _ _ levelTyped currentLevelTyped⟩
  refine ⟨auxiliary,
    (dictionaryFrame _ _ _ reads.dfs.reverseData (dfsResult.2.1.trans reads.dfs.reverseData)).trans reads.dfs.reverseData.symm,
    (dictionaryFrame _ _ _ reads.children (dfsResult.2.2.1.trans reads.children)).trans reads.children.symm,?_,
    (dictionaryFrame _ _ _ reads.intervals (dfsResult.2.2.2.2.1.trans reads.intervals)).trans reads.intervals.symm,?_⟩
  · intro key address ref
    have stored : snapshotStoredEntries before.heap targets.children key = some (.reference address) := by
      simpa only [snapshotStoredEntries,reads.children] using ref
    obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.childrenData.cells key _ stored
    have same : cell = address := (Value.reference.inj reference).symm
    subst cell
    exact (arrayFrame address values typed ((dfsResult.2.2.2.1 key address ref).trans typed)).trans typed.symm
  · intro key address ref
    have stored : snapshotStoredEntries before.heap targets.intervals key = some (.reference address) := by
      simpa only [snapshotStoredEntries,reads.intervals] using ref
    obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.intervalData.cells key _ stored
    have same : cell = address := (Value.reference.inj reference).symm
    subst cell
    exact (arrayFrame address values typed ((dfsResult.2.2.2.2.2 key address ref).trans typed)).trans typed.symm

theorem sourceUfDryCall_restoreLoop_dfsForestFields {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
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
    {forestAfter : OwnedHeap}
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    {final : OwnedHeap}
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final)
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder) :
    (UfDfsAuxiliaryRestored final.heap targets.tree data.dfs ∧
    final.heap targets.reverse = before.heap targets.reverse ∧
    final.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → final.heap address = before.heap address) ∧
    final.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → final.heap address = before.heap address)) ∧
    final.heap targets.forest = before.heap targets.forest ∧
    readAttribute final.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent final.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank before.heap item) := by
  have dfsResult := sourceUfDryCall_restoreLoop_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have forest := sourceUfDryCall_restoreDfs_forestLinks storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestComplete forestRun
  have state := sourceUfDryCall_restoreLoop_state storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have dictionaries := And.intro state.1 state.2.1
  have counts := And.intro state.2.2.1 (And.intro state.2.2.2.1 state.2.2.2.2.1)
  have savedInputs := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans savedInputs.2.2.2.2.1))
  have forestFinal : final.heap targets.forest = before.heap targets.forest := by
    by_cases parentAlias : targets.forest = targets.parents
    · simpa only [parentAlias] using dictionaries.1
    by_cases typeAlias : targets.forest = targets.types
    · simpa only [typeAlias] using dictionaries.2
    exact (sourceUfLoopRestore_dictionaryFrame outerValues (forest.1.trans reads.forest)
      parentAlias typeAlias loopRun).trans forest.1
  have lpFinal := sourceUfLoopRestore_pointerFrame forest.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide) loopRun
  refine ⟨dfsResult,forestFinal,lpFinal,?_⟩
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
