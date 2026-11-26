module

public import LNF.Reducible.SourceUfRejectGraphCleanup

public section

/-! Transport through actual reject graph cleanup after the complete caller
    prefix/dry run. Native saved dict/array typing suffices; no AFTER graph
    registry, unchanged probe, desired read or outer-memory oracle is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem registry_nonSet {before after : OwnedHeap} {dictionary : Nat} {family : Int → StorageRole}
    (registry : ArrayCellRegistry before dictionary family)
    (frame : NonSetHeapFrame before.heap after.heap) (owners : after.owners = before.owners) :
    ArrayCellRegistry after dictionary family := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dictionaryFrame := frame _ _ typed trivial
  refine ⟨⟨entries,order,dictionaryFrame.trans typed⟩,?_⟩
  intro key value read
  have old : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨cell,values,reference,owned,array⟩ := registry.cells key value old
  exact ⟨cell,values,reference,(by rw [owners]; exact owned),(frame _ _ array trivial).trans array⟩

private theorem memory_nonSet {before after : OwnedHeap} {saved : UfInsertionSaved}
    (memory : UfInsertionSavedMemory before saved)
    (frame : NonSetHeapFrame before.heap after.heap) (owners : after.owners = before.owners) :
    UfInsertionSavedMemory after saved := by
  have own : ∀ address role, before.owners address = some role → after.owners address = some role := by
    intro address role owned; rw [owners]; exact owned
  have dfs := memory.dfs
  exact ⟨⟨own _ _ dfs.childrenOwned,registry_nonSet dfs.childCells frame owners,
      own _ _ dfs.parentsOwned,own _ _ dfs.rootsOwned,
      snapshotLevelOwned_ownerTransport dfs.levelOwned own,
      own _ _ dfs.intervalsOwned,registry_nonSet dfs.intervalCells frame owners,own _ _ dfs.reverseOwned⟩,
    own _ _ memory.childRowsOwned,own _ _ memory.intervalRowsOwned⟩

private theorem level_nonSet {before after : Heap} {value : Value} {level : Option ((Int → Option Value) × List Int)}
    (contents : SnapshotLevelContents before value level) (frame : NonSetHeapFrame before after) :
    SnapshotLevelContents after value level := by
  cases level with
  | none => exact contents
  | some payload =>
    obtain ⟨address,reference,typed⟩ := contents
    exact ⟨address,reference,(frame _ _ typed trivial).trans typed⟩

private theorem dfs_nonSet {before after : Heap} {saved : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (contents : DfsSnapshotContents before saved data) (frame : NonSetHeapFrame before after) :
    DfsSnapshotContents after saved data :=
  ⟨snapshotDictionaryLists_nonSetFrame contents.children frame,
    (frame _ _ contents.parents trivial).trans contents.parents,
    (frame _ _ contents.roots trivial).trans contents.roots,level_nonSet contents.level frame,
    snapshotDictionaryLists_nonSetFrame contents.intervals frame,
    (frame _ _ contents.reverse trivial).trans contents.reverse⟩

theorem sourceUfRejectGraphCleanup_nativeSavedInputs {before after : OwnedHeap}
    {succ pred : Nat} {x y : Int} {hadSucc hadPred : Bool}
    {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink} {tupleValues : List Value}
    (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  obtain ⟨ownerEq,frame⟩ := sourceUfRejectGraphCleanup_frames run
  have own : ∀ address role, before.owners address = some role → after.owners address = some role := by
    intro address role owned; rw [ownerEq]; exact owned
  have finalOuter : UfInsertionOuterSavedMemory after saved links :=
    ⟨own _ _ outer.forest,own _ _ outer.linksOwned,(fun link member => own _ _ (outer.rows link member)),
      own _ _ outer.parents,own _ _ outer.types,own _ _ outer.counts,own _ _ outer.tuple⟩
  have native : UfInsertionPayloadContents after.heap saved data :=
    ⟨dfs_nonSet contents.dfs frame,
      (frame _ _ contents.dfsTuple trivial).trans contents.dfsTuple,
      (frame _ _ contents.children trivial).trans contents.children,
      (frame _ _ contents.intervals trivial).trans contents.intervals,
      (frame _ _ contents.forest trivial).trans contents.forest,
      (frame _ _ contents.parents trivial).trans contents.parents,
      (frame _ _ contents.types trivial).trans contents.types,
      (frame _ _ contents.counts trivial).trans contents.counts⟩
  exact ⟨memory_nonSet memory frame ownerEq,finalOuter,native,own _ _ tupleOwner,
    (frame _ _ tuple trivial).trans tuple,(frame _ _ list trivial).trans list,
    fun link member => (frame _ _ (rows link member) trivial).trans (rows link member)⟩

theorem sourceUfCaller_dryRejectCleanup_savedInputs {before captured registered inserted probed dryAfter after : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have inputs := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs dry
  exact sourceUfRejectGraphCleanup_nativeSavedInputs inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1
    inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 inputs.2.2.2.2.2.2 cleanup

end LNF.Reducible.DfsD3
