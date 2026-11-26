module

public import LNF.Reducible.SourceUfDryRejectSequence

public section

/-! Bind literal helper tuple locals and the post-slice child receiver after
    actual rejection cleanup. Retain the actual forest/loop suffix runs and
    derive the complete DFS segment observations before those suffixes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem snapshotTupleValues_injective {left right : DfsRestoreInputs}
    (equal : snapshotTupleValues left = snapshotTupleValues right) : left = right := by
  cases left
  cases right
  simp_all [snapshotTupleValues]

private theorem capture_childReceiver {before captured : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured) :
    readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
  cases capture with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    cases dfs with
    | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField

theorem sourceUfDryReject_restoreHelper_dfsSegment {before captured registered inserted probed dryAfter cleaned : OwnedHeap}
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
    {childRows intervalRows : List UfSavedRow}
    {final : OwnedHeap}
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    ∃ prefixState childState interState rowState reverseState forestAfter,
      SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState ∧
      SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState ∧
      SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState ∧
      SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState ∧
      SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState reverseState ∧
      SourceUfForestRestoreRun self (ufInsertionTupleValues targets saved) reverseState forestAfter ∧
      SourceUfLoopRestoreRun self (ufInsertionTupleValues targets saved) forestAfter final ∧
      (UfDfsAuxiliaryRestored reverseState.heap targets.tree data.dfs ∧
        reverseState.heap targets.reverse = before.heap targets.reverse ∧
        reverseState.heap targets.children = before.heap targets.children ∧
        (∀ key address, data.childRefs key = some (.reference address) → reverseState.heap address = before.heap address) ∧
        reverseState.heap targets.intervals = before.heap targets.intervals ∧
        (∀ key address, data.intervalRefs key = some (.reference address) → reverseState.heap address = before.heap address)) := by
  have inputs := sourceUfCaller_dryRejectCleanup_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup
  have originalChild := capture_childReceiver capture
  have callerFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have probedChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,callerFrame] using originalChild
  have dryChild := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") probedChild dry
  obtain ⟨dryAttrs,dryOrder,dryTyped⟩ := ufReadAttribute_beforeType dryChild
  have cleanFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ dryTyped (by trivial)
  have cleanChild : readAttribute cleaned.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,cleanFrame] using dryChild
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
    have prefixChild := (sourceUfPrefix_namedFieldFrame (address := targets.tree)
      (by decide : "succ" ≠ "dfs_tree") (by decide : "succ" ≠ "dfs_int")
      (by decide : "succ" ≠ "dfs_revint") prefixRun).trans cleanChild
    obtain ⟨entries,fieldOrder,treeTyped⟩ := ufReadAttribute_beforeType prefixChild
    have slicedFrame : sliced.heap targets.tree = prefixState.heap targets.tree := by
      cases childSlices with
      | restore iteration keys loop => exact sourceUfSavedRowsRestoreLoop_attributeFrame treeTyped loop
    have slicedChild : readAttribute sliced.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
      simpa only [readAttribute,slicedFrame] using prefixChild
    have childEqual := Value.reference.inj (Option.some.inj (childField.symm.trans slicedChild))
    subst_vars
    have childRestore := SourceUfOldRowsRestoreRun.restore childSlices childDictionary
    refine ⟨prefixState,childState,interState,rowState,reverseState,forestAfter,
      prefixRun,childRestore,interleave,intervalRestore,reverseRestore,forestRun,loopRun,?_⟩
    exact sourceUfDryReject_restoreInterval_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childRestore interleave intervalRestore reverseRestore

end LNF.Reducible.DfsD3
