import LNF.Reducible.SourceUfForeignHelperReferences
import LNF.Reducible.SourceUfForeignHelperLoopObservations

/-! Compose all helper backend/snapshot observations at its actual FINAL state.
Original native BEFORE domains and forest completeness remain explicit;
paired graph rollback, reject tail and full caller/history binding are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfForeignFallbackReject_restoreHelper_observations {before captured registered inserted probed dryAfter entered failed cleaned : OwnedHeap} {layout : TreeConstructorLayout}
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
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)
    {count cost : Int}
    (_fallbackRead : readAttribute dryAfter.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    {final : OwnedHeap} {childRows intervalRows : List UfSavedRow}
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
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
  have refs := sourceUfForeignFallbackReject_restoreHelper_dfsReferences storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup run
  have observations := sourceUfForeignFallbackReject_restoreHelper_loopObservations storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup forestComplete run
  exact ⟨refs,observations.2,observations.1⟩

end LNF.Reducible.DfsD3
