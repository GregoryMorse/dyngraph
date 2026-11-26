import LNF.Reducible.SourceUfForeignForestDfs

/-! Bind original DFS, forest and item parent/rank restoration to the actual full
    helper. The endpoint precedes loop restoration; final rollback remains open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem snapshotTupleValues_injective {left right : DfsRestoreInputs}
    (equal : snapshotTupleValues left = snapshotTupleValues right) : left = right := by
  cases left
  cases right
  simp_all [snapshotTupleValues]

theorem sourceUfForeignFallbackReject_restoreHelper_forestObservations {before captured registered inserted probed dryAfter entered failed cleaned : OwnedHeap} {layout : TreeConstructorLayout}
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
    {final : OwnedHeap} {childRows intervalRows : List UfSavedRow}
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    ∃ prefixState childState interState rowState reverseState forestAfter,
      SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState ∧
      SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState ∧
      SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState ∧
      SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState ∧
      SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState reverseState ∧
      SourceUfForestRestoreRun self (ufInsertionTupleValues targets saved) reverseState forestAfter ∧
      SourceUfLoopRestoreRun self (ufInsertionTupleValues targets saved) forestAfter final ∧
      (UfDfsAuxiliaryRestored forestAfter.heap targets.tree data.dfs ∧
       forestAfter.heap targets.reverse = before.heap targets.reverse ∧
       forestAfter.heap targets.children = before.heap targets.children ∧
       (∀ key address, data.childRefs key = some (.reference address) → forestAfter.heap address = before.heap address) ∧
       forestAfter.heap targets.intervals = before.heap targets.intervals ∧
       (∀ key address, data.intervalRefs key = some (.reference address) → forestAfter.heap address = before.heap address)) ∧
      (forestAfter.heap targets.forest = before.heap targets.forest ∧
      readAttribute forestAfter.heap (.reference self) "lp" = some (.reference targets.lp) ∧
      (∀ key item, data.forest key = some (.reference item) →
        sourceOfflineDsuParent forestAfter.heap item = sourceOfflineDsuParent before.heap item ∧
        sourceOfflineDsuRank forestAfter.heap item = sourceOfflineDsuRank before.heap item)) := by
  have inputs := sourceUfForeignFallbackReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup
  cases run with
  | @restore outer tree ints rev snap childOld intervalOld childTarget snapshot prefixState sliced childState interState rowState reverseState forestAfter final outerUnpack treeLocal intsLocal revLocal snapLocal childLocal intervalLocal innerUnpack prefixRun childSlices childField childDictionary interleave intervalRestore reverseRestore forestRun loopRun =>
    have outerValues : outer = ufInsertionTupleValues targets saved := by
      cases outerUnpack with
      | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.2.2.1))
    simp only [outerValues,ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq,Value.reference.injEq] at treeLocal intsLocal revLocal snapLocal childLocal intervalLocal
    subst_vars
    have snapshotEqual : snapshot = saved.dfs := by
      cases innerUnpack with
      | unpack read length =>
        exact snapshotTupleValues_injective (Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.1.dfsTuple)))
    subst_vars
    have childEqual := sourceUfForeignFallbackReject_restoreChild_receiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childSlices childField
    subst_vars
    have block := SourceUfOldRowsRestoreRun.restore childSlices childDictionary
    have restored := sourceUfForeignFallbackReject_restoreDfs_forestLinks storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun block interleave intervalRestore reverseRestore forestComplete forestRun
    have dfsRestored := sourceUfForeignFallbackReject_restoreForest_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun block interleave intervalRestore reverseRestore forestRun
    exact ⟨_,_,_,_,_,_,prefixRun,block,interleave,intervalRestore,reverseRestore,
      forestRun,
      loopRun,dfsRestored,restored⟩

end LNF.Reducible.DfsD3
