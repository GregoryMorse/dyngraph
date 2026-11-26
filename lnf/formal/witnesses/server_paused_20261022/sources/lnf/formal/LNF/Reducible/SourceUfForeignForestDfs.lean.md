import LNF.Reducible.SourceUfForeignDfsFields
import LNF.Reducible.SourceUfForestDfsFrames

/-! Preserve all restored native DFS observations through the actual forest/link
    block after failed fallback. Receiver and live ownership follow from original
    history and actual restoration, without assumed AFTER certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfForeignFallbackReject_restoreForest_dfsFields {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    (forestRun : SourceUfForestRestoreRun self outer afterReverse forestAfter) :
    UfDfsAuxiliaryRestored forestAfter.heap targets.tree data.dfs ∧
    forestAfter.heap targets.reverse = before.heap targets.reverse ∧
    forestAfter.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → forestAfter.heap address = before.heap address) ∧
    forestAfter.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → forestAfter.heap address = before.heap address) := by
  have dfsResult := sourceUfForeignFallbackReject_restoreRows_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore
  have receiver := sourceUfForeignFallbackReject_restoreDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore
  have memory := sourceUfForeignFallbackReject_restoreRows_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore
  have registry := memory.1
  have history := sourceUfInsertionCapture_history storage capture
  have transport : ∀ address role, before.owners address = some role → afterReverse.owners address = some role :=
    fun address role owned => memory.2.2.1 address role (maintainedHistory_oldOwners storage history address role owned)
  obtain ⟨clock⟩ := storage.core.clock
  have intervalBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have forestAtEntry := transport _ _ forestOwned
  have childOwned := transport _ _ (childRegistry_dictionaryOwned storage.core.children)
  have intervalOwned := transport _ _ intervalBefore
  have reverseBefore : before.owners targets.reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  have reverseOwned := transport _ _ reverseBefore
  cases forestRun with
  | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestField forestRestore linksRestore =>
    have lpSame : lp = targets.lp := Value.reference.inj (Option.some.inj (lpLocal.symm.trans receiver.1))
    subst lp
    have fieldBound := (ufAttributeAssign_namedFieldFrame (address := targets.lp)
      (by decide : "djs_forest" ≠ "lp") lpWrite).trans receiver.2.2.2
    have forestSame : forest = targets.forest := Value.reference.inj
      (Option.some.inj ((sourceUfForest_readField forestField).symm.trans fieldBound))
    subst forest
    have arrayFrame : ∀ address values, afterReverse.heap address = some (.array values) →
        forestAfter.heap address = afterReverse.heap address := by
      intro address values typed
      exact sourceUfForestSuffix_arrayFrame typed lpWrite forestRestore linksRestore
    have dictFrame : ∀ address role entries order,
        afterReverse.heap address = some (.dictionary entries order) → afterReverse.owners address = some role →
        role ≠ .privateStorage 72 → forestAfter.heap address = afterReverse.heap address := by
      intro address role entries order typed owned different
      exact sourceUfForestSuffix_dictionaryFrame typed owned forestAtEntry different lpWrite forestRestore linksRestore
    have auxiliary : UfDfsAuxiliaryRestored forestAfter.heap targets.tree data.dfs := by
      obtain ⟨parent,parentField,parentTyped⟩ := dfsResult.1.parents
      obtain ⟨root,rootField,rootTyped⟩ := dfsResult.1.roots
      have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) registry (by decide) parentField
      refine ⟨⟨parent,sourceUfForestSuffix_pointerFrame parentField (by decide) (by decide) (by decide)
          lpWrite forestRestore linksRestore,
        (dictFrame parent .parentDictionary _ _ parentTyped parentOwner (by decide)).trans parentTyped⟩,
        ⟨root,sourceUfForestSuffix_pointerFrame rootField (by decide) (by decide) (by decide)
          lpWrite forestRestore linksRestore,
        (arrayFrame root _ rootTyped).trans rootTyped⟩,?_⟩
      intro values keys present
      obtain ⟨level,levelField,levelTyped⟩ := dfsResult.1.level values keys present
      have levelOwner := treeFieldRegistry_readOwner (role := .levelDictionary) registry (by decide) levelField
      exact ⟨level,sourceUfForestSuffix_pointerFrame levelField (by decide) (by decide) (by decide)
          lpWrite forestRestore linksRestore,
        (dictFrame level .levelDictionary _ _ levelTyped levelOwner (by decide)).trans levelTyped⟩
    refine ⟨auxiliary,
      (dictFrame targets.reverse .reverseDictionary _ _ (dfsResult.2.1.trans reads.dfs.reverseData) reverseOwned (by decide)).trans dfsResult.2.1,
      (dictFrame targets.children .childDictionary _ _ (dfsResult.2.2.1.trans reads.children) childOwned (by decide)).trans dfsResult.2.2.1,?_,
      (dictFrame targets.intervals .intervalDictionary _ _ (dfsResult.2.2.2.2.1.trans reads.intervals) intervalOwned (by decide)).trans dfsResult.2.2.2.2.1,?_⟩
    · intro key address ref
      have stored : snapshotStoredEntries before.heap targets.children key = some (.reference address) := by
        simpa only [snapshotStoredEntries,reads.children] using ref
      obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.childrenData.cells key _ stored
      have same : cell = address := (Value.reference.inj reference).symm
      subst cell
      have old := dfsResult.2.2.2.1 key address ref
      exact (arrayFrame address values (old.trans typed)).trans old
    · intro key address ref
      have stored : snapshotStoredEntries before.heap targets.intervals key = some (.reference address) := by
        simpa only [snapshotStoredEntries,reads.intervals] using ref
      obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.intervalData.cells key _ stored
      have same : cell = address := (Value.reference.inj reference).symm
      subst cell
      have old := dfsResult.2.2.2.2.2 key address ref
      exact (arrayFrame address values (old.trans typed)).trans old


end LNF.Reducible.DfsD3
