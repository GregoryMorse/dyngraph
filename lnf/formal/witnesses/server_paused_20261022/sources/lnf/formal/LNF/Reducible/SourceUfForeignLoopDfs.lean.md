import LNF.Reducible.SourceUfForeignLoopPointer
import LNF.Reducible.SourceUfLoopDfsFrames

/-! Preserve restored DFS observations through the actual fallback loop suffix.
The original native BEFORE domain and actual source transitions are explicit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfForeignFallbackReject_restoreLoop_dfsFields {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources allsources stack visited intervals reverse parents types lp forest : Nat}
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
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)
    {count cost : Int}
    (_fallbackRead : readAttribute dryAfter.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple cleaned outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {childRows intervalRows : List UfSavedRow} {childState interState restored : OwnedHeap}
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows after childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored)
    {afterReverse : OwnedHeap}
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse restored afterReverse)
    {forestAfter : OwnedHeap}
    (forestRun : SourceUfForestRestoreRun self outer afterReverse forestAfter)
    {final : OwnedHeap}
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    UfDfsAuxiliaryRestored final.heap targets.tree data.dfs ∧
    final.heap targets.reverse = before.heap targets.reverse ∧
    final.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → final.heap address = before.heap address) ∧
    final.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → final.heap address = before.heap address) := by
  have dfsResult := sourceUfForeignFallbackReject_restoreForest_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore forestRun
  have state := sourceUfForeignFallbackReject_restoreLoop_state storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have dictionaries := And.intro state.1 state.2.1
  have counts := And.intro state.2.2.1 (And.intro state.2.2.2.1 state.2.2.2.2.1)
  have savedInputs := sourceUfForeignFallbackReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup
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
      exact sourceUfForeignFallbackReject_restoreLoop_treePointerFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore forestRun loopRun field nonParent nonRank nonTree nonIntervals nonReverse nonLp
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

end LNF.Reducible.DfsD3
