module

public import LNF.Reducible.SourceUfFallbackHelperObservations
import LNF.Reducible.SourceUfEscapeReject

public section

/-! Preserve actual fallback helper backend observations through the prepared
reject tail and derive its actual integer increment and logical completion.
Graph rollback and original pre-call counter conservation remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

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

theorem sourceUfFallbackReject_return_backendObservations {before captured registered inserted probed entered failed cleaned : OwnedHeap} {layout : TreeConstructorLayout}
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
    {count cost : Int}
    (_fallbackRead : readAttribute probed.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    {restored : OwnedHeap} {childRows intervalRows : List UfSavedRow}
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored)
    {final : OwnedHeap} {error : Bool} {completion : UfRejectCompletion}
    (finish : SourceUfRejectReturnRun self error restored final completion) :
    ((readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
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
      sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank before.heap item))) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) ∧
    ∃ count : Int, readAttribute restored.heap (.reference self) "rejected_ops" = some (.integer count) ∧
      readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1)) := by
  have observations := sourceUfFallbackReject_restoreHelper_observations storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup forestComplete run
  refine ⟨?_,sourceUfRejectReturn_counterAndCompletion finish⟩
  · have frames := sourceUfRejectReturn_frames finish
    have field := frames.2.2.1
    have original : ∀ address object, before.heap address = some object →
        (∀ attrs order, object ≠ .attributes attrs order) → restored.heap address = before.heap address →
        final.heap address = before.heap address := by
      intro address object typed nonAttribute same
      exact (sourceUfRejectReturn_nonAttributeObject (same.trans typed) nonAttribute finish).trans same
    rcases observations with ⟨⟨treeField,intField,revField⟩,
      ⟨parentSame,typeSame,countSame,work,size,parentField,typeField,countField⟩,
      ⟨⟨aux,reverseSame,childSame,childRows,intervalSame,intervalRows⟩,forestSame,lpField,links⟩⟩
    refine ⟨⟨(field self "dfs_tree" (by decide)).trans treeField,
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
      ⟨⟨sourceUfRejectReturn_auxiliary aux finish,
        original _ _ reads.dfs.reverseData (by intros; intro h; cases h) reverseSame,
        original _ _ reads.children (by intros; intro h; cases h) childSame,?_,
        original _ _ reads.intervals (by intros; intro h; cases h) intervalSame,?_⟩,
        original _ _ reads.forest (by intros; intro h; cases h) forestSame,
        (field self "lp" (by decide)).trans lpField,?_⟩⟩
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

end LNF.Reducible.DfsD3
