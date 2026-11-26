module

public import LNF.Reducible.SourceUfDryCallRestoreReferences

public section

/-! Literal normal execution of the prepared complete restore helper. Both tuple
unpacks select the phase locals. The child receiver is read after the row slice
loop, at the source evaluation point. Actual caller/capture frames derive its
original identity; no desired restored state is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfInsertionRestoreRun (self tuple : Nat)
    (childRows intervalRows : List UfSavedRow) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {outer : List Value} {tree ints rev snap childOld intervalOld childTarget : Nat}
      {snapshot : DfsRestoreInputs}
      {prefixState sliced childState interState rowState reverseState forestAfter final : OwnedHeap}
      (outerUnpack : SourceUfTupleUnpackRun 17 tuple before outer)
      (treeLocal : outer[0]? = some (.reference tree))
      (intsLocal : outer[1]? = some (.reference ints))
      (revLocal : outer[2]? = some (.reference rev))
      (snapLocal : outer[3]? = some (.reference snap))
      (childLocal : outer[4]? = some (.reference childOld))
      (intervalLocal : outer[5]? = some (.reference intervalOld))
      (innerUnpack : SourceUfTupleUnpackRun 6 snap before (snapshotTupleValues snapshot))
      (prefixRun : SourceUfInsertionRestorePrefixRun self tuple before prefixState)
      (childSlices : SourceUfSavedRowsRestoreRun childOld snapshot.children childRows prefixState sliced)
      (childField : readAttribute sliced.heap (.reference tree) "succ" = some (.reference childTarget))
      (childDictionary : SourceShallowDictionaryRestoreRun childTarget childOld sliced childState)
      (interleave : SourceUfDfsInterleaveRun tree snapshot childState interState)
      (intervalRestore : SourceUfOldRowsRestoreRun ints intervalOld snapshot.intervals intervalRows interState rowState)
      (reverseRestore : SourceShallowDictionaryRestoreRun rev snapshot.reverse rowState reverseState)
      (forestRun : SourceUfForestRestoreRun self outer reverseState forestAfter)
      (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
      SourceUfInsertionRestoreRun self tuple childRows intervalRows before final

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

theorem sourceUfDryCall_restoreHelper_observations {before captured registered inserted probed dryAfter : OwnedHeap}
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
    have childRestore := SourceUfOldRowsRestoreRun.restore childSlices childDictionary
    exact ⟨sourceUfDryCall_restoreLoop_dfsReferences storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun,
      sourceUfDryCall_restoreLoop_state storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun,
      sourceUfDryCall_restoreLoop_dfsForestFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun forestComplete⟩

end LNF.Reducible.DfsD3
