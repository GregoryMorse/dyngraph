import LNF.Reducible.SourceUfForeignRestoreEntry
import LNF.Reducible.SourceUfFallbackHelperReferences

/-! Full helper restores all three caller DFS references from an actual saved
outer tuple, regardless of intermediate replacement DFS. Derive that tuple
through original caller, FOREIGN dry call, failed fallback and cleanup. The
other snapshot contents and original child receiver remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem restoreSuffix_referenceFrame
    {prefixState sliced childState interState rowState after forestAfter final : OwnedHeap}
    {self address target childTarget childOld childSource tree intervalTarget intervalOld intervalSource reverseTarget reverseSource : Nat}
    {snapshot : DfsRestoreInputs}
    {childRows intervalRows : List UfSavedRow} {outer : List Value} {name : String}
    (prefixField : readAttribute prefixState.heap (.reference address) name = some (.reference target))
    (nonLp : name ≠ "lp") (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (nonLoopParent : name ≠ "loopParent") (nonType : name ≠ "looptype")
    (nonCount : name ≠ "loopcounts") (nonWork : name ≠ "work") (nonSize : name ≠ "last_size")
    (childSlices : SourceUfSavedRowsRestoreRun childOld childSource childRows prefixState sliced)
    (childDictionary : SourceShallowDictionaryRestoreRun childTarget childOld sliced childState)
    (interleave : SourceUfDfsInterleaveRun tree snapshot childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun intervalTarget intervalOld intervalSource intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun reverseTarget reverseSource rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    readAttribute final.heap (.reference address) name = some (.reference target) := by
  obtain ⟨currentEntries,currentOrder,currentTyped⟩ := ufReadAttribute_beforeType prefixField
  have sliceFrame : sliced.heap address = prefixState.heap address := by
    cases childSlices with
    | restore iteration keys loop => exact sourceUfSavedRowsRestoreLoop_attributeFrame currentTyped loop
  have childFrame := sourceShallowRestore_attributeFrame (sliceFrame.trans currentTyped) childDictionary
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans (sliceFrame.trans currentTyped)) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans (sliceFrame.trans currentTyped))) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans (sliceFrame.trans currentTyped)))) reverseRestore
  have atForest : readAttribute after.heap (.reference address) name = some (.reference target) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame,sliceFrame] using prefixField
  have atLoop : readAttribute forestAfter.heap (.reference address) name = some (.reference target) := by
    cases forestRun with
    | restore lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
      exact sourceUfForestSuffix_pointerFrame atForest nonLp nonParent nonRank lpWrite forestRestore linksRestore
  exact sourceUfLoopRestore_pointerFrame atLoop nonLoopParent nonType nonCount nonWork nonSize loopRun

theorem sourceUfInsertionRestore_dfsReferences {before after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {childRows intervalRows : List UfSavedRow}
    (tuple : before.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)))
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows before after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
  cases run with
  | restore outerUnpack treeLocal intsLocal revLocal snapLocal childLocal intervalLocal innerUnpack prefixRun childSlices childField childDictionary interleave intervalRestore reverseRestore forestRun loopRun =>
    have refs := sourceUfRestorePrefix_savedReferences tuple prefixRun
    refine ⟨?_,?_,?_⟩
    · exact restoreSuffix_referenceFrame refs.1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        childSlices childDictionary interleave intervalRestore reverseRestore forestRun loopRun
    · exact restoreSuffix_referenceFrame refs.2.1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        childSlices childDictionary interleave intervalRestore reverseRestore forestRun loopRun
    · exact restoreSuffix_referenceFrame refs.2.2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        childSlices childDictionary interleave intervalRestore reverseRestore forestRun loopRun

theorem sourceUfForeignFallbackReject_restoreHelper_dfsReferences {before captured registered inserted probed dryAfter entered failed cleaned : OwnedHeap} {layout : TreeConstructorLayout}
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
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
  have inputs := sourceUfForeignFallbackReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup
  exact sourceUfInsertionRestore_dfsReferences inputs.2.2.2.2.1 run

end LNF.Reducible.DfsD3
