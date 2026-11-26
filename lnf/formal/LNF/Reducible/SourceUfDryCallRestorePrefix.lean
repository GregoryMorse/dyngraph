module

public import LNF.Reducible.SourceUfDryCall
import LNF.Reducible.SourceUfRestoreEntryMemory

public section

/-! Original saved inputs and receiver bindings through the actual three-write
    restore prefix after source-selected dry-run, without AFTER certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem dictionaryLists_prefix {before after : OwnedHeap} {self tuple : Nat} {address : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap address data order)
    (run : SourceUfInsertionRestorePrefixRun self tuple before after) : SnapshotDictionaryLists after.heap address data order := by
  apply snapshotDictionaryLists_ofRaw
    ((sourceUfRestorePrefix_dictionaryFrame view.typed run).trans view.typed) view.absent
  intro key value read
  obtain ⟨cell,values,reference,typed,actual⟩ := view.cells key value read
  exact ⟨cell,values,reference,(sourceUfRestorePrefix_arrayFrame typed run).trans typed,actual⟩

private theorem prefix_payloadContents {before after : OwnedHeap} {self tuple : Nat} {saved : UfInsertionSaved} {data : UfInsertionPayload}
    (contents : UfInsertionPayloadContents before.heap saved data)
    (run : SourceUfInsertionRestorePrefixRun self tuple before after) : UfInsertionPayloadContents after.heap saved data := by
  have level : SnapshotLevelContents after.heap saved.dfs.level data.dfs.level := by
    cases typed : data.dfs.level with
    | none => simpa only [SnapshotLevelContents,typed] using contents.dfs.level
    | some value =>
      obtain ⟨address,reference,heap⟩ := (show ∃ address, saved.dfs.level = .reference address ∧
        before.heap address = some (.dictionary value.1 value.2) from by
          simpa only [SnapshotLevelContents,typed] using contents.dfs.level)
      exact ⟨address,reference,(sourceUfRestorePrefix_dictionaryFrame heap run).trans heap⟩
  exact ⟨⟨dictionaryLists_prefix contents.dfs.children run,
      (sourceUfRestorePrefix_dictionaryFrame contents.dfs.parents run).trans contents.dfs.parents,
      (sourceUfRestorePrefix_arrayFrame contents.dfs.roots run).trans contents.dfs.roots,
      level,dictionaryLists_prefix contents.dfs.intervals run,
      (sourceUfRestorePrefix_dictionaryFrame contents.dfs.reverse run).trans contents.dfs.reverse⟩,
    (sourceUfRestorePrefix_arrayFrame contents.dfsTuple run).trans contents.dfsTuple,
    (sourceUfRestorePrefix_dictionaryFrame contents.children run).trans contents.children,
    (sourceUfRestorePrefix_dictionaryFrame contents.intervals run).trans contents.intervals,
    (sourceUfRestorePrefix_dictionaryFrame contents.forest run).trans contents.forest,
    (sourceUfRestorePrefix_dictionaryFrame contents.parents run).trans contents.parents,
    (sourceUfRestorePrefix_dictionaryFrame contents.types run).trans contents.types,
    (sourceUfRestorePrefix_arrayFrame contents.counts run).trans contents.counts⟩

theorem sourceUfRestorePrefix_savedInputs {before after : OwnedHeap} {self : Nat}
    {saved : UfInsertionSaved} {data : UfInsertionPayload}
    {links : List UfSavedLink} {tupleValues : List Value}
    (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple before after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have owners := sourceUfScalarWrites_owners (sourceUfPrefix_scalarWrites prefixRun)
  have finalOuter : UfInsertionOuterSavedMemory after saved links := by
    exact ⟨by simpa only [owners] using outer.forest,
      by simpa only [owners] using outer.linksOwned,
      fun link member => by simpa only [owners] using outer.rows link member,
      by simpa only [owners] using outer.parents,
      by simpa only [owners] using outer.types,
      by simpa only [owners] using outer.counts,
      by simpa only [owners] using outer.tuple⟩
  exact ⟨sourceUfScalarWrites_savedMemory memory (sourceUfPrefix_scalarWrites prefixRun),
    finalOuter,prefix_payloadContents contents prefixRun,by simpa only [owners] using tupleOwner,
    (sourceUfRestorePrefix_arrayFrame tuple prefixRun).trans tuple,
    (sourceUfRestorePrefix_arrayFrame list prefixRun).trans list,
    fun link member => (sourceUfRestorePrefix_arrayFrame (rows link member) prefixRun).trans (rows link member)⟩

theorem sourceUfRestorePrefix_savedReferences {before after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    (current : before.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)))
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple before after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
  cases prefixRun with
  | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
    cases outerUnpack with
    | unpack read length =>
      have equal := Object.array.inj (Option.some.inj (read.symm.trans current))
      have treeEqual : _ := treeLocal
      have intervalEqual : _ := intervalLocal
      have reverseEqual : _ := reverseLocal
      simp only [equal,ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ] at treeEqual intervalEqual reverseEqual
      have treeResult := ufAttributeAssign_read treeWrite "dfs_tree"
      have treeSecond := ufAttributeAssign_read intervalWrite "dfs_tree"
      have treeFinal := ufAttributeAssign_read reverseWrite "dfs_tree"
      have intervalResult := ufAttributeAssign_read intervalWrite "dfs_int"
      have intervalFinal := ufAttributeAssign_read reverseWrite "dfs_int"
      have reverseResult := ufAttributeAssign_read reverseWrite "dfs_revint"
      simp at treeResult treeSecond treeFinal intervalResult intervalFinal reverseResult
      constructor
      · exact treeFinal.trans (treeSecond.trans (treeResult.trans treeEqual.symm))
      constructor
      · exact intervalFinal.trans (intervalResult.trans intervalEqual.symm)
      · exact reverseResult.trans reverseEqual.symm

theorem sourceUfDryCall_restorePrefix_savedInputs {before captured registered inserted probed dryAfter after : OwnedHeap}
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
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
  have initialData := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned
    selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped
    different forestOwned reads items capture registration edge dfs dry
  have preserved := sourceUfRestorePrefix_savedInputs initialData.1 initialData.2.1 initialData.2.2.1
    initialData.2.2.2.1 initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2 prefixRun
  exact ⟨preserved.1,preserved.2.1,preserved.2.2.1,preserved.2.2.2.1,preserved.2.2.2.2.1,
    preserved.2.2.2.2.2.1,preserved.2.2.2.2.2.2,
    sourceUfRestorePrefix_savedReferences initialData.2.2.2.2.1 prefixRun⟩

end LNF.Reducible.DfsD3
