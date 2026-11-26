module

public import LNF.Reducible.SourceUfForestLinks
import LNF.Reducible.SourceDfsRestoreTargetAliases
public import LNF.Reducible.SourceUfAuxiliaryRestore
import LNF.Reducible.SourceUfDfsFields

public section

/-! Retain the proved DFS outputs through literal lp/forest/link restoration.
    Separation comes from ordinary BEFORE forest and DFS owner roles. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRestoreValuesLoop_arrayFrame {before after : OwnedHeap} {values : List Value}
    {address : Nat} {contents : List Value}
    (typed : before.heap address = some (.array contents))
    (run : SourceUfRestoreValuesLoop values before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next reference head tail ih =>
    have first := sourceUfRestoreLink_arrayFrame typed head
    exact (ih (first.trans typed)).trans first

theorem sourceUfForestSuffix_arrayFrame {before bound restored after : OwnedHeap}
    {self lp forest source list address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values))
    (lpWrite : ownedTreeAttributeAssign before self "lp" (.reference lp) = some bound)
    (forestRestore : SourceShallowDictionaryRestoreRun forest source bound restored)
    (linksRestore : SourceUfRestoreValuesRun list restored after) :
    after.heap address = before.heap address := by
  have first := ufAttributeAssign_arrayFrame typed lpWrite
  have second := sourceShallowRestore_arrayFrame (first.trans typed) forestRestore
  cases linksRestore with
  | restore iteration loop =>
    exact (sourceUfRestoreValuesLoop_arrayFrame (second.trans (first.trans typed)) loop).trans (second.trans first)

theorem sourceUfForestSuffix_dictionaryFrame {before bound restored after : OwnedHeap}
    {self lp forest source list address : Nat} {role : StorageRole}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some role)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (different : role ≠ .privateStorage 72)
    (lpWrite : ownedTreeAttributeAssign before self "lp" (.reference lp) = some bound)
    (forestRestore : SourceShallowDictionaryRestoreRun forest source bound restored)
    (linksRestore : SourceUfRestoreValuesRun list restored after) :
    after.heap address = before.heap address := by
  have first := ufAttributeAssign_dictionaryFrame typed lpWrite
  have owners := ownedTreeAttributeAssign_owners lpWrite
  have currentOwned : bound.owners address = some role := by simpa only [owners] using owned
  have currentForest : bound.owners forest = some (.privateStorage 72) := by simpa only [owners] using forestOwned
  have second := sourceUfShallowRestore_roleFrame currentForest forestRestore address role currentOwned different
  cases linksRestore with
  | restore iteration loop =>
    exact (sourceUfRestoreValuesLoop_dictionaryFrame (second.trans (first.trans typed)) loop).trans (second.trans first)

theorem sourceUfForestSuffix_pointerFrame {before bound restored after : OwnedHeap}
    {self lp forest source list address target : Nat} {name : String}
    (field : readAttribute before.heap (.reference address) name = some (.reference target))
    (nonLp : name ≠ "lp") (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (lpWrite : ownedTreeAttributeAssign before self "lp" (.reference lp) = some bound)
    (forestRestore : SourceShallowDictionaryRestoreRun forest source bound restored)
    (linksRestore : SourceUfRestoreValuesRun list restored after) :
    readAttribute after.heap (.reference address) name = some (.reference target) := by
  have first := (ufAttributeAssign_namedFieldFrame nonLp lpWrite).trans field
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType first
  have second := sourceShallowRestore_attributeFrame typed forestRestore
  have atRestored : readAttribute restored.heap (.reference address) name = some (.reference target) := by
    simpa only [readAttribute,second] using first
  cases linksRestore with
  | restore iteration loop =>
    exact (sourceUfRestoreValuesLoop_namedFieldFrame nonParent nonRank loop).trans atRestored

theorem sourceUfInsertionRestore_forestLinks_dfsFrames
    {before captured probe prefixState childState interState rowState after forestAfter : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
    {outer : List Value} {lpAttrs : String → Option Value} {lpOrder : List String}
    (forestOwnedBefore : before.owners targets.forest = some (.privateStorage 72))
    (lpTyped : before.heap targets.lp = some (.attributes lpAttrs lpOrder))
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple probe outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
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
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter) :
    UfDfsAuxiliaryRestored forestAfter.heap targets.tree data.dfs ∧
    forestAfter.heap targets.reverse = before.heap targets.reverse ∧
    forestAfter.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → forestAfter.heap address = before.heap address) ∧
    forestAfter.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → forestAfter.heap address = before.heap address) := by
  have dfs := sourceUfInsertionRestore_dfsFields storage reads capture operations prefixRun
    childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have receiver := sourceUfInsertionRestore_forestReceiver lpTyped capture operations outerUnpack prefixRun
    childRestore interleave intervalRestore reverseRestore
  have childMemory := sourceUfCapture_prefix_restoreChild_entryMemory storage reads capture operations prefixRun
    childSelection intervalSelection childRestore
  have history := sourceUfInsertionCapture_history storage capture
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have capturedRows := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalRowsOwned : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    simpa only [interOwners,childMemory.2.2.1] using capturedRows
  obtain ⟨clock⟩ := storage.core.clock
  have intervalBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have intervalCaptured := maintainedHistory_oldOwners storage history _ _ intervalBefore
  have intervalCurrent : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners,childMemory.2.2.1] using intervalCaptured
  have intervalFrame := sourceUfOldRowsRestore_entryFrame interRegistry intervalRowsOwned
    (by intro key token; simp) intervalCurrent (by intro token; simp) intervalRestore
  have owners : after.owners = captured.owners := (sourceUfShallowRestore_owners reverseRestore).trans
    (intervalFrame.2.2.trans (interOwners.trans childMemory.2.2.1))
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
    simpa only [owners] using maintainedHistory_oldOwners storage history address role owned
  have forestOwned := transport _ _ forestOwnedBefore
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
      exact sourceUfForestSuffix_dictionaryFrame typed owned forestOwned different lpWrite forestRestore linksRestore
    have auxiliary : UfDfsAuxiliaryRestored forestAfter.heap targets.tree data.dfs := by
      obtain ⟨parent,parentField,parentTyped⟩ := dfs.1.parents
      obtain ⟨root,rootField,rootTyped⟩ := dfs.1.roots
      have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) registry (by decide) parentField
      refine ⟨⟨parent,sourceUfForestSuffix_pointerFrame parentField (by decide) (by decide) (by decide)
          lpWrite forestRestore linksRestore,
        (dictFrame parent .parentDictionary _ _ parentTyped parentOwner (by decide)).trans parentTyped⟩,
        ⟨root,sourceUfForestSuffix_pointerFrame rootField (by decide) (by decide) (by decide)
          lpWrite forestRestore linksRestore,
        (arrayFrame root _ rootTyped).trans rootTyped⟩,?_⟩
      intro values keys present
      obtain ⟨level,levelField,levelTyped⟩ := dfs.1.level values keys present
      have levelOwner := treeFieldRegistry_readOwner (role := .levelDictionary) registry (by decide) levelField
      exact ⟨level,sourceUfForestSuffix_pointerFrame levelField (by decide) (by decide) (by decide)
          lpWrite forestRestore linksRestore,
        (dictFrame level .levelDictionary _ _ levelTyped levelOwner (by decide)).trans levelTyped⟩
    refine ⟨auxiliary,
      (dictFrame targets.reverse .reverseDictionary _ _ (dfs.2.1.trans reads.dfs.reverseData) reverseOwned (by decide)).trans dfs.2.1,
      (dictFrame targets.children .childDictionary _ _ (dfs.2.2.1.trans reads.children) childOwned (by decide)).trans dfs.2.2.1,?_,
      (dictFrame targets.intervals .intervalDictionary _ _ (dfs.2.2.2.2.1.trans reads.intervals) intervalOwned (by decide)).trans dfs.2.2.2.2.1,?_⟩
    · intro key address ref
      have stored : snapshotStoredEntries before.heap targets.children key = some (.reference address) := by
        simpa only [snapshotStoredEntries,reads.children] using ref
      obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.childrenData.cells key _ stored
      have same : cell = address := (Value.reference.inj reference).symm
      subst cell
      have old := dfs.2.2.2.1 key address ref
      exact (arrayFrame address values (old.trans typed)).trans old
    · intro key address ref
      have stored : snapshotStoredEntries before.heap targets.intervals key = some (.reference address) := by
        simpa only [snapshotStoredEntries,reads.intervals] using ref
      obtain ⟨cell,values,reference,typed,payload⟩ := reads.dfs.intervalData.cells key _ stored
      have same : cell = address := (Value.reference.inj reference).symm
      subst cell
      have old := dfs.2.2.2.2.2 key address ref
      exact (arrayFrame address values (old.trans typed)).trans old

end LNF.Reducible.DfsD3
