module

public import LNF.Reducible.SourceUfRejectPreambleGraphFrame

public section

/-! Complete fixed-vertex UF reject() restoration versus the BEFORE state: the literal
preamble, trial add, incremental DFS, dry call, recorded-flag cleanup and the complete
restore helper return (i) both graph dictionaries and every referenced row's membership,
(ii) the DFS tree/interval/reverse containers and per-key rows, (iii) the loop parent/type/
count storages, work counters and receiver attributes, and (iv) the DSU forest dictionary
and the parent/rank of every stored item, all to their BEFORE values. Nothing from the
AFTER state is assumed; the only data premises are BEFORE reads/typing and the native
dictionary order-completeness of the DSU forest. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfReject_completeRestore {before captured registered inserted probed dryAfter cleaned final : OwnedHeap}
    {self successors predecessors token succCell predCell : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    {succValues predValues : List Int} {yReceiver : Value} {hadSucc hadPred : Bool}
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
    (targetRoles : ∀ target, target ∈ [targets.children, targets.intervals, targets.reverse,
        targets.parents, targets.types] → ∃ role, before.owners target = some role ∧ role ≠ .privateStorage 5)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (xRead : readSubscript before.heap (.reference successors) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference successors) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference predecessors) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    (preamble : SourceUfInsertionPreambleRun self successors predecessors targets saved links x y before
      captured registered hadSucc hadPred)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    {childRows intervalRows : List UfSavedRow}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    (final.heap successors = before.heap successors ∧ final.heap predecessors = before.heap predecessors ∧
    ∀ dictionary, (dictionary = successors ∨ dictionary = predecessors) → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript final.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      nativeSetMembers final.heap cell = nativeSetMembers before.heap cell) ∧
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
  refine ⟨sourceUfReject_preamble_graphFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed
    typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned
    targetRoles reads items xRead yRead predRead succRow predRow preamble edge dfs dry cleanup run, ?_⟩
  cases preamble with
  | preamble capture successorGuard predecessorGuard registration =>
    exact sourceUfDryReject_restoreHelper_observations storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned
      forestOwned reads items capture registration edge dfs dry cleanup forestComplete run

end LNF.Reducible.DfsD3
