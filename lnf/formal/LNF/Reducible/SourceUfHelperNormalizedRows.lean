module

public import LNF.Reducible.SourceUfNormalizedRows

public section

/-! Complete actual helper restoration with native row selections and child/interval
coverage derived. Ghost values are normalized without changing native execution.
Saved dictionary protection through the child/interleave phases is derived from
original ownership; no desired AFTER or SourceOuterMemory premise is supplied. -/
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

theorem sourceUfDryCall_restoreHelper_normalizedRows {before captured registered inserted probed dryAfter : OwnedHeap}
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
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows dryAfter final) :
    (readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse)) ∧
    (final.heap targets.parents = before.heap targets.parents ∧
    final.heap targets.types = before.heap targets.types ∧
    final.heap targets.counts = before.heap targets.counts ∧
    readAttribute final.heap (.reference self) "work" = some (.integer targets.work) ∧
    readAttribute final.heap (.reference self) "last_size" = some (.integer targets.lastSize) ∧
    readAttribute final.heap (.reference self) "loopParent" = some (.reference targets.parents) ∧
    readAttribute final.heap (.reference self) "looptype" = some (.reference targets.types) ∧
    readAttribute final.heap (.reference self) "loopcounts" = some (.reference targets.counts)) ∧
    ((UfDfsAuxiliaryRestored final.heap targets.tree data.dfs ∧
    final.heap targets.reverse = before.heap targets.reverse ∧
    final.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → final.heap address = before.heap address) ∧
    final.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → final.heap address = before.heap address)) ∧
    final.heap targets.forest = before.heap targets.forest ∧
    readAttribute final.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent final.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank before.heap item)) := by
  have inputs := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry
  have originalChild := capture_childReceiver capture
  have callerFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have probedChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,callerFrame] using originalChild
  have dryChild := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") probedChild dry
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
      (by decide : "succ" ≠ "dfs_revint") prefixRun).trans dryChild
    obtain ⟨entries,fieldOrder,treeTyped⟩ := ufReadAttribute_beforeType prefixChild
    have slicedFrame : sliced.heap targets.tree = prefixState.heap targets.tree := by
      cases childSlices with
      | restore iteration keys loop => exact sourceUfSavedRowsRestoreLoop_attributeFrame treeTyped loop
    have slicedChild : readAttribute sliced.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
      simpa only [readAttribute,slicedFrame] using prefixChild
    have childEqual := Value.reference.inj (Option.some.inj (childField.symm.trans slicedChild))
    subst_vars
    have prefixFrames := sourceUfDryCall_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
    have capturedContents := sourceUfInsertionCapture_savedValues reads capture
    have childNormalized := sourceUfSavedRowsRestoreRun_normalized capturedContents.children
      capturedContents.dfs.children prefixFrames.1 prefixFrames.2.2.1 childSlices
    have childRestore := SourceUfOldRowsRestoreRun.restore childNormalized.1 childDictionary
    have current := sourceUfDryCall_restorePrefix_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
    have prefixInputs := sourceUfDryCall_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
    have oldOwners := sourceUfCapture_childRowOwners storage reads capture childNormalized.2
    have currentOwners : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.children childRows →
        prefixState.owners row.row = some (.childList row.key) :=
      fun row member => current.2.2 _ _ (oldOwners row member)
    have history := sourceUfInsertionCapture_history storage capture
    have targetOwner := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
    have childFrame := sourceUfOldRowsRestore_entryFrame current.2.1 currentOwners
      (by intro key token; simp) (current.2.2 _ _ targetOwner) (by intro token; simp) childRestore
    have interFrame := sourceUfInterleave_privateFrame childFrame.2.1 interleave
    have oldChild := childFrame.1 _ _ prefixInputs.1.intervalRowsOwned
    have savedChild := childFrame.1 _ _ prefixInputs.1.dfs.intervalsOwned
    have oldInter := interFrame _ _ (oldChild.2.trans prefixInputs.1.intervalRowsOwned)
    have savedInter := interFrame _ _ (savedChild.2.trans prefixInputs.1.dfs.intervalsOwned)
    have oldProtected := oldInter.1.trans (oldChild.1.trans prefixFrames.2.1)
    have savedProtected := savedInter.1.trans (savedChild.1.trans prefixFrames.2.2.2.1)
    have intervalNormalized := sourceUfOldRowsRestoreRun_normalized capturedContents.intervals
      capturedContents.dfs.intervals oldProtected savedProtected intervalRestore
    have childOrder : data.childOrder = data.dfs.childOrder :=
      (Object.dictionary.inj (Option.some.inj (reads.children.symm.trans reads.dfs.childrenData.typed))).2
    have intervalOrder : data.intervalOrder = data.dfs.intervalOrder :=
      (Object.dictionary.inj (Option.some.inj (reads.intervals.symm.trans reads.dfs.intervalData.typed))).2
    have childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder := by
      intro key nonempty
      rw [childOrder]
      apply reads.dfs.childKeysComplete key
      intro absent
      apply nonempty
      have empty := (reads.dfs.childrenData.absent key).mpr absent
      simpa only [snapshotStoredEntries,reads.children] using empty
    have intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder := by
      intro key nonempty
      rw [intervalOrder]
      apply reads.dfs.intervalKeysComplete key
      intro absent
      apply nonempty
      have empty := (reads.dfs.intervalData.absent key).mpr absent
      simpa only [snapshotStoredEntries,reads.intervals] using empty
    have normalizedRun : SourceUfInsertionRestoreRun self saved.tuple
        (ufNormalizeSavedRows data.dfs.children childRows)
        (ufNormalizeSavedRows data.dfs.intervals intervalRows) dryAfter final :=
      .restore outerUnpack
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        innerUnpack prefixRun childNormalized.1 childField childDictionary interleave intervalNormalized.1
        reverseRestore forestRun loopRun
    exact sourceUfDryCall_restoreHelper_observations storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry
      childNormalized.2 intervalNormalized.2 childComplete intervalComplete forestComplete normalizedRun

end LNF.Reducible.DfsD3
