module

public import LNF.Reducible.SourceUfRejectReturn

public section

/-! Complete dry ESCAPE rejection in fixed-vertex scope, through the prepared
    reject helper, native counter increment and logical return/raise. Normal
    execution is explicit; original counter conservation and totality are not
    assumed or claimed. Other rejection and fallback branches remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def UfRollbackSnapshotObservations (before after : Heap) (self successors predecessors : Nat)
    (targets : UfInsertionTargets) (data : UfInsertionPayload) : Prop :=
    (after successors = before successors ∧
    after predecessors = before predecessors ∧
    ∀ dictionary, (dictionary = successors ∨ dictionary = predecessors) → ∀ key cell,
      readSubscript before (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript after (.reference dictionary) (.integer key) = some (.reference cell) ∧
      nativeSetMembers after cell = nativeSetMembers before cell) ∧
    ((readAttribute after (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute after (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute after (.reference self) "dfs_revint" = some (.reference targets.reverse)) ∧
    (after targets.parents = before targets.parents ∧
    after targets.types = before targets.types ∧
    after targets.counts = before targets.counts ∧
    readAttribute after (.reference self) "work" = some (.integer targets.work) ∧
    readAttribute after (.reference self) "last_size" = some (.integer targets.lastSize) ∧
    readAttribute after (.reference self) "loopParent" = some (.reference targets.parents) ∧
    readAttribute after (.reference self) "looptype" = some (.reference targets.types) ∧
    readAttribute after (.reference self) "loopcounts" = some (.reference targets.counts)) ∧
    ((UfDfsAuxiliaryRestored after targets.tree data.dfs ∧
    after targets.reverse = before targets.reverse ∧
    after targets.children = before targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after address = before address) ∧
    after targets.intervals = before targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after address = before address)) ∧
    after targets.forest = before targets.forest ∧
    readAttribute after (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent after item = sourceOfflineDsuParent before item ∧
      sourceOfflineDsuRank after item = sourceOfflineDsuRank before item)))

private theorem originalRow_array {heap : Heap} {dictionary address : Nat} {key : Int}
    {entries : Int → Option Value} {order viewOrder : List Int} {data : Int → Option (List Value)}
    (typed : heap dictionary = some (.dictionary entries order))
    (view : SnapshotDictionaryLists heap dictionary data viewOrder)
    (read : entries key = some (.reference address)) : ∃ values, heap address = some (.array values) := by
  have actual : snapshotStoredEntries heap dictionary key = some (.reference address) := by
    simpa [snapshotStoredEntries,typed] using read
  obtain ⟨cell,values,same,cellTyped,dataRead⟩ := view.cells key _ actual
  cases Value.reference.inj same
  exact ⟨values,cellTyped⟩

theorem sourceUfRejectReturn_snapshotObservations {before restored after : OwnedHeap}
    {self successors predecessors : Nat} {targets : UfInsertionTargets} {data : UfInsertionPayload}
    {error : Bool} {completion : UfRejectCompletion}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (observations : UfRollbackSnapshotObservations before.heap restored.heap self successors predecessors targets data)
    (run : SourceUfRejectReturnRun self error restored after completion) :
    UfRollbackSnapshotObservations before.heap after.heap self successors predecessors targets data := by
  have frames := sourceUfRejectReturn_frames run
  have field := frames.2.2.1
  have original : ∀ address object, before.heap address = some object →
      (∀ attrs order, object ≠ .attributes attrs order) → restored.heap address = before.heap address →
      after.heap address = before.heap address := by
    intro address object typed nonAttribute same
    exact (sourceUfRejectReturn_nonAttributeObject (same.trans typed) nonAttribute run).trans same
  rcases observations with ⟨⟨succSame,predSame,rows⟩,⟨treeField,intField,revField⟩,
    ⟨parentSame,typeSame,countSame,work,size,parentField,typeField,countField⟩,
    ⟨⟨aux,reverseSame,childSame,childRows,intervalSame,intervalRows⟩,forestSame,lpField,links⟩⟩
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.graph.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := predRegistry.typed
  refine ⟨⟨original _ _ succTyped (by intros; intro h; cases h) succSame,
    original _ _ predTyped (by intros; intro h; cases h) predSame,?_⟩,
    ⟨(field self "dfs_tree" (by decide)).trans treeField,
      (field self "dfs_int" (by decide)).trans intField,
      (field self "dfs_revint" (by decide)).trans revField⟩,
    ⟨original _ _ reads.parents (by intros; intro h; cases h) parentSame,
      original _ _ reads.types (by intros; intro h; cases h) typeSame,
      original _ _ reads.counts (by intros; intro h; cases h) countSame,
      (field self "work" (by decide)).trans work,
      (field self "last_size" (by decide)).trans size,
      (field self "loopParent" (by decide)).trans parentField,
      (field self "looptype" (by decide)).trans typeField,
      (field self "loopcounts" (by decide)).trans countField⟩,
    ⟨⟨sourceUfRejectReturn_auxiliary aux run,
      original _ _ reads.dfs.reverseData (by intros; intro h; cases h) reverseSame,
      original _ _ reads.children (by intros; intro h; cases h) childSame,?_,
      original _ _ reads.intervals (by intros; intro h; cases h) intervalSame,?_⟩,
      original _ _ reads.forest (by intros; intro h; cases h) forestSame,
      (field self "lp" (by decide)).trans lpField,?_⟩⟩
  · intro dictionary selected key cell read
    have row := rows dictionary selected key cell read
    exact ⟨(frames.2.2.2.1 _ _).trans row.1,(frames.2.2.2.2 cell).trans row.2⟩
  · intro key address read
    obtain ⟨values,typed⟩ := originalRow_array reads.children reads.dfs.childrenData read
    exact original _ _ typed (by intros; intro h; cases h) (childRows key address read)
  · intro key address read
    obtain ⟨values,typed⟩ := originalRow_array reads.intervals reads.dfs.intervalData read
    exact original _ _ typed (by intros; intro h; cases h) (intervalRows key address read)
  · intro key item read
    have link := links key item read
    constructor
    · unfold sourceOfflineDsuParent
      rw [field item "parent" (by decide)]
      exact link.1
    · unfold sourceOfflineDsuRank
      rw [field item "rank" (by decide)]
      exact link.2

inductive SourceUfDryEscapeRejectRun (self successors predecessors : Nat)
    (targets : UfInsertionTargets) (saved : UfInsertionSaved) (x y : Int)
    (hadSucc hadPred error : Bool) (before : OwnedHeap) : OwnedHeap → UfRejectCompletion → Prop where
  | escape {dryAfter cleaned restored after : OwnedHeap} {body : Nat}
      {childRows intervalRows : List UfSavedRow} {completion : UfRejectCompletion}
      (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y before dryAfter .escape body)
      (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
      (restore : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored)
      (finish : SourceUfRejectReturnRun self error restored after completion) :
      SourceUfDryEscapeRejectRun self successors predecessors targets saved x y hadSucc hadPred error before after completion

theorem sourceUfReject_dryEscape_snapshotObservations {before captured registered inserted probed final : OwnedHeap}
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
    {succCell predCell : Nat} {succValues predValues : List Int} {yReceiver : Value}
    (xRead : readSubscript before.heap (.reference successors) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference successors) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference predecessors) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    {hadSucc hadPred : Bool}
    (preamble : SourceUfInsertionPreambleRun self successors predecessors targets saved links x y before
      captured registered hadSucc hadPred)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    {error : Bool} {completion : UfRejectCompletion}
    (rejection : SourceUfDryEscapeRejectRun self successors predecessors targets saved x y
      hadSucc hadPred error probed final completion) :
    UfRollbackSnapshotObservations before.heap final.heap self successors predecessors targets data ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) ∧
    ∃ restored : OwnedHeap, ∃ count : Int,
      readAttribute restored.heap (.reference self) "rejected_ops" = some (.integer count) ∧
      readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1)) := by
  cases rejection with
  | @escape dryAfter cleaned restored after body childRows intervalRows completion dry cleanup restore finish =>
    have observed := sourceUfReject_restoreHelper_snapshotObservations storage predRegistry parentOwned typeOwned
      selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
      forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs dry cleanup lpOwned forestComplete restore
    have returned := sourceUfRejectReturn_counterAndCompletion finish
    obtain ⟨count,countRead,countFinal⟩ := returned.2
    exact ⟨sourceUfRejectReturn_snapshotObservations storage predRegistry reads observed finish,
      returned.1,restored,count,countRead,countFinal⟩

end LNF.Reducible.DfsD3
