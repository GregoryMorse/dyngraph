import LNF.Reducible.SourceUfForeignHelperForestObservations
import LNF.Reducible.SourceUfForestOuterMemory

/-! Derive saved parent/type/count/tuple contents and outer saved ownership
    after actual failed-fallback forest/link restoration. These are native inputs
    to the remaining loop restore; no desired AFTER premise is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfForeignFallbackReject_restoreForest_loopInputs {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    forestAfter.heap saved.parentValues = some (.dictionary data.parents data.parentOrder) ∧
    forestAfter.heap saved.typeValues = some (.dictionary data.types data.typeOrder) ∧
    forestAfter.heap saved.countValues = some (.array data.counts) ∧
    forestAfter.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    UfInsertionOuterSavedMemory forestAfter saved links := by
  have inputs := sourceUfForeignFallbackReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  have endpoint := sourceUfForeignFallbackReject_restoreRows_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore
  have prefixMemory := inputs.2.1
  have parentAtDfs := (endpoint.2.2.2 _ 30 prefixMemory.parents).1.trans inputs.2.2.1.parents
  have typeAtDfs := (endpoint.2.2.2 _ 30 prefixMemory.types).1.trans inputs.2.2.1.types
  have countAtDfs := (endpoint.2.2.2 _ 31 prefixMemory.counts).1.trans inputs.2.2.1.counts
  have tupleAtDfs := (endpoint.2.2.2 _ 92 prefixMemory.tuple).1.trans inputs.2.2.2.2.1
  have memory := ufInsertionOuterSavedMemory_privateFrame prefixMemory endpoint.2.2.2
  have history := sourceUfInsertionCapture_history storage capture
  have forestCaptured := maintainedHistory_oldOwners storage history _ _ forestOwned
  have forestAtDfs := endpoint.2.2.1 _ _ forestCaptured
  have receiver := sourceUfForeignFallbackReject_restoreDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore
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
    refine ⟨(sourceUfForestSuffix_dictionaryFrame parentAtDfs memory.parents forestAtDfs (by decide)
        lpWrite forestRestore linksRestore).trans parentAtDfs,
      (sourceUfForestSuffix_dictionaryFrame typeAtDfs memory.types forestAtDfs (by decide)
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
