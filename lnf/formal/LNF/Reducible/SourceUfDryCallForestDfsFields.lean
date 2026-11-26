module

public import LNF.Reducible.SourceUfDryCallForestInputs
import LNF.Reducible.SourceUfForestDfsFrames

public section

/-! Every restored DFS observation survives actual lp/forest/link restoration.
No equality of the probing or final state is a caller premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDryCall_restoreDfs_forestLinks_dfsFields {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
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
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter) :
    UfDfsAuxiliaryRestored forestAfter.heap targets.tree data.dfs ∧
    forestAfter.heap targets.reverse = before.heap targets.reverse ∧
    forestAfter.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → forestAfter.heap address = before.heap address) ∧
    forestAfter.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → forestAfter.heap address = before.heap address) := by
  have dfsResult := sourceUfDryCall_restoreRows_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have receiver := sourceUfDryCall_restoreDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore
  have childMemory := sourceUfDryCall_restoreChild_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun childSelection intervalSelection childRestore
  have history := sourceUfInsertionCapture_history storage capture
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have capturedRows := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalRowsOwned : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (capturedRows row member)
  obtain ⟨clock⟩ := storage.core.clock
  have intervalBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have intervalCaptured := maintainedHistory_oldOwners storage history _ _ intervalBefore
  have intervalCurrent : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners] using childMemory.2.2.1 _ _ intervalCaptured
  have intervalFrame := sourceUfOldRowsRestore_entryFrame interRegistry intervalRowsOwned
    (by intro key token; simp) intervalCurrent (by intro token; simp) intervalRestore
  obtain ⟨attrs,attrOrder,treeTyped⟩ := intervalFrame.2.1.attributes
  have treeFrame := sourceShallowRestore_attributeFrame treeTyped reverseRestore
  have registryHeap := treeFieldRegistry_heapFrame intervalFrame.2.1 treeFrame
  have reverseOwners := sourceUfShallowRestore_owners reverseRestore
  have registry : TreeFieldRegistry after targets.tree := by
    have same : (⟨after.heap,rowState.owners⟩ : OwnedHeap) = after := by
      cases after
      simp_all only [OwnedHeap.mk.injEq, true_and]
    exact same ▸ registryHeap
  have transport : ∀ address role, before.owners address = some role → after.owners address = some role := by
    intro address role owned
    simpa only [sourceUfShallowRestore_owners reverseRestore,intervalFrame.2.2,interOwners] using
      childMemory.2.2.1 address role (maintainedHistory_oldOwners storage history address role owned)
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
    have arrayFrame : ∀ address values, after.heap address = some (.array values) →
        forestAfter.heap address = after.heap address := by
      intro address values typed
      exact sourceUfForestSuffix_arrayFrame typed lpWrite forestRestore linksRestore
    have dictFrame : ∀ address role entries order,
        after.heap address = some (.dictionary entries order) → after.owners address = some role →
        role ≠ .privateStorage 72 → forestAfter.heap address = after.heap address := by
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
