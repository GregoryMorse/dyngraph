module

public import LNF.Reducible.SourceUfDryRunRestore
import LNF.Reducible.SourceDfsRestoreTargetAliases
import LNF.Reducible.SourceUfForestLinks

public section

/-! Exact read-only insert_edge dispatch that reaches _dry_run_extend, including
    native immediate-header get/default and short-circuit cross-edge helpers.
    The actual {x} argument allocates before the callee's body/work sets. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceUfSelfGet (heap : Heap) (self : Nat) (field : String) (key : Int) (fallback : Value) : Option Value := do
  let receiver ← readAttribute heap (.reference self) field
  match receiver with
  | .reference address =>
    match heap address with
    | some (.dictionary entries _) => return (entries key).getD fallback
    | _ => none
  | _ => none

def sourceUfCallerCrossEdge (heap : Heap) (intervals : Nat) (x y : Int) : Option Bool := do
  let back ← sourceCallerBackCross heap intervals x y
  if back then return true
  sourceCallerForwardCross heap intervals x y

inductive SourceUfDryDispatchRun (layout : UfDryRunLayout) (x y : Int) (heap : Heap) : Int → Prop where
  | back {parent : Value}
      (different : x ≠ y)
      (tree : readAttribute heap (.reference layout.self) "dfs_tree" = some (.reference layout.tree))
      (parentRead : sourceTreeParentRead heap (.reference layout.tree) (.integer y) = some parent)
      (nonTree : parent ≠ .integer x)
      (intervals : readAttribute heap (.reference layout.self) "dfs_int" = some (.reference layout.intervals))
      (back : sourceCallerBackEdge heap layout.tree layout.intervals x y = some true) :
      SourceUfDryDispatchRun layout x y heap y
  | cross {parent : Value} {hy : Int}
      (different : x ≠ y)
      (tree : readAttribute heap (.reference layout.self) "dfs_tree" = some (.reference layout.tree))
      (parentRead : sourceTreeParentRead heap (.reference layout.tree) (.integer y) = some parent)
      (nonTree : parent ≠ .integer x)
      (intervals : readAttribute heap (.reference layout.self) "dfs_int" = some (.reference layout.intervals))
      (back : sourceCallerBackEdge heap layout.tree layout.intervals x y = some false)
      (header : sourceUfSelfGet heap layout.self "loopParent" y (.integer 0) = some (.integer hy))
      (nonzero : hy ≠ 0)
      (established : sourceUfSelfGet heap layout.self "looptype" hy (.integer 0) = some (.integer 1))
      (ancestor : sourceCallerAncestor heap layout.intervals hy x = some true)
      (cross : sourceUfCallerCrossEdge heap layout.intervals x y = some true) :
      SourceUfDryDispatchRun layout x y heap hy

inductive SourceUfDryCallRun (layout : UfDryRunLayout) (x y : Int) (before : OwnedHeap) :
    OwnedHeap → UfDryRunOutcome → Nat → Prop where
  | call {head : Int} {seeds body : Nat} {seeded after : OwnedHeap} {result : UfDryRunOutcome}
      (dispatch : SourceUfDryDispatchRun layout x y before.heap head)
      (argument : allocateOwned before seeds (.privateStorage 57) (.set [.integer x]) = some seeded)
      (callee : SourceUfDryRunExtendRun layout head seeds seeded after result body) :
      SourceUfDryCallRun layout x y before after result body

private theorem seed_savedInputs {before after : OwnedHeap} {seeds : Nat} {x : Int}
    {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink} {tupleValues : List Value}
    (live : StorageLive before) (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (argument : allocateOwned before seeds (.privateStorage 57) (.set [.integer x]) = some after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have frame := allocateOwned_existingObjects argument
  have owners : ∀ address role, before.owners address = some role → after.owners address = some role := by
    intro address role owned
    exact (allocateOwned_old_frame live owned argument).2.trans owned
  have finalOuter : UfInsertionOuterSavedMemory after saved links :=
    ⟨owners _ _ outer.forest,owners _ _ outer.linksOwned,(fun link member => owners _ _ (outer.rows link member)),
      owners _ _ outer.parents,owners _ _ outer.types,owners _ _ outer.counts,owners _ _ outer.tuple⟩
  have finalContents : UfInsertionPayloadContents after.heap saved data :=
    ⟨ufDfsSnapshotContents_frame contents.dfs frame,(frame _ _ contents.dfsTuple).trans contents.dfsTuple,
      (frame _ _ contents.children).trans contents.children,(frame _ _ contents.intervals).trans contents.intervals,
      (frame _ _ contents.forest).trans contents.forest,(frame _ _ contents.parents).trans contents.parents,
      (frame _ _ contents.types).trans contents.types,(frame _ _ contents.counts).trans contents.counts⟩
  exact ⟨ufInsertionSavedMemory_payloadFrame memory (snapshotPayloadFrame_allocate live argument),
    finalOuter,finalContents,owners _ _ tupleOwner,(frame _ _ tuple).trans tuple,(frame _ _ list).trans list,
    fun link member => (frame _ _ (rows link member)).trans (rows link member)⟩

theorem sourceUfDryCall_savedInputs {before after : OwnedHeap} {layout : UfDryRunLayout} {x y : Int}
    {body : Nat} {result : UfDryRunOutcome} {saved : UfInsertionSaved} {data : UfInsertionPayload}
    {links : List UfSavedLink} {tupleValues : List Value}
    (live : StorageLive before) (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (call : SourceUfDryCallRun layout x y before after result body) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  cases call with
  | call dispatch argument callee =>
    have seeded := seed_savedInputs live memory outer contents tupleOwner tuple list rows argument
    have result := sourceUfDryRunExtend_savedInputs seeded.1 seeded.2.1 seeded.2.2.1 seeded.2.2.2.1
      seeded.2.2.2.2.1 seeded.2.2.2.2.2.1 seeded.2.2.2.2.2.2 callee
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2.1.trans seeded.2.2.2.2.1,result.2.2.2.2.2⟩

theorem sourceUfCaller_registrationDfsDryCall_savedInputs {before captured registered inserted probed after : OwnedHeap}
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
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed after result body) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have initialData := sourceUfCaller_registrationDfsProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  exact sourceUfDryCall_savedInputs initialData.2.2.2.2.2.2.2.core.live
    initialData.1 initialData.2.1 initialData.2.2.1 initialData.2.2.2.1
    initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2.1 dry

theorem sourceUfDryCall_restore_forest {before captured registered inserted probed changed : OwnedHeap}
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
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed changed result body)
    {restored after : OwnedHeap}
    (complete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRestore : SourceShallowDictionaryRestoreRun targets.forest saved.forestValues changed restored)
    (linksRestore : SourceUfRestoreValuesRun saved.linksList restored after) :
    after.heap targets.forest = before.heap targets.forest ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item) := by
  have savedData := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs dry
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have forest := sourceShallowRestore_data savedData.2.2.1.forest
    (sourceUfInsertionCapture_forestSeparate reads.forest capture) forestRestore
  have list := (sourceShallowRestore_arrayFrame savedData.2.2.2.2.2.1 forestRestore).trans savedData.2.2.2.2.2.1
  have contents : UfSavedLinksContents restored.heap links := by
    intro link member
    exact (sourceShallowRestore_arrayFrame (savedData.2.2.2.2.2.2 link member) forestRestore).trans
      (savedData.2.2.2.2.2.2 link member)
  have result := sourceUfRestoreValues_originalLinks linkData.1 list contents linksRestore
  have finalForest : after.heap targets.forest = restored.heap targets.forest := by
    cases linksRestore with
    | restore iteration loop => exact sourceUfRestoreValuesLoop_dictionaryFrame forest loop
  refine ⟨finalForest.trans (forest.trans reads.forest.symm),?_⟩
  intro key item entry
  have member : key ∈ data.forestOrder := complete key (by rw [entry]; intro h; cases h)
  rw [← linkData.2.2.2.2] at member
  obtain ⟨link,inList,equal⟩ := List.mem_map.mp member
  have lookup := linkData.2.2.2.1 link inList
  have same : link.item = item := by
    have equality : some (Value.reference link.item) = some (Value.reference item) :=
      lookup.symm.trans (by simp [readSubscript,reads.forest,equal,entry])
    exact Value.reference.inj (Option.some.inj equality)
  have old := linkData.1 link inList
  have restoredLink := result link inList
  exact ⟨by simpa only [same] using restoredLink.1.trans old.1.symm,
    by simpa only [same] using restoredLink.2.trans old.2.symm⟩


end LNF.Reducible.DfsD3
