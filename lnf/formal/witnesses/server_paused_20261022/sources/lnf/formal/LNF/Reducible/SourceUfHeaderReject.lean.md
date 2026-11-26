import LNF.Reducible.SourceUfHeaderHelperReferences
import LNF.Reducible.SourceUfHeaderRejectCounter

/-! Exact prepared established-immediate-header non-ancestor early reject.
Self/tree/back guards precede native get/default, established header and ancestor
reads. No dry call, cross test, fallback or success suffix executes here.
This finite result binds original DFS references/counter/completion only;
full backend and graph rollback remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfHeaderRejectRun (self successors predecessors : Nat) (targets : UfInsertionTargets) (saved : UfInsertionSaved)
    (x y : Int) (hadSucc hadPred error : Bool) (before : OwnedHeap) :
    OwnedHeap → UfRejectCompletion → Prop where
  | header {cleaned restored final : OwnedHeap}
      {parent : Value} {hy : Int} {childRows intervalRows : List UfSavedRow}
      {completion : UfRejectCompletion}
      (different : x ≠ y)
      (tree : readAttribute before.heap (.reference self) "dfs_tree" = some (.reference targets.tree))
      (parentRead : sourceTreeParentRead before.heap (.reference targets.tree) (.integer y) = some parent)
      (nonTree : parent ≠ .integer x)
      (intervalRead : readAttribute before.heap (.reference self) "dfs_int" = some (.reference targets.intervals))
      (back : sourceCallerBackEdge before.heap targets.tree targets.intervals x y = some false)
      (headerRead : sourceUfSelfGet before.heap self "loopParent" y (.integer 0) = some (.integer hy))
      (nonzero : hy ≠ 0)
      (established : sourceUfSelfGet before.heap self "looptype" hy (.integer 0) = some (.integer 1))
      (ancestor : sourceCallerAncestor before.heap targets.intervals hy x = some false)
      (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred before cleaned)
      (restore : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored)
      (finish : SourceUfRejectReturnRun self error restored final completion) :
      SourceUfHeaderRejectRun self successors predecessors targets saved
        x y hadSucc hadPred error before final completion

theorem sourceUfHeaderReject_dispatchReferences {before captured registered inserted probed final : OwnedHeap}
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
    (notGraph : token ≠ 5) (notSet : token ≠ 6) (notFrame : token ≠ 0)
    {rejected : Int}
    (original : readAttribute before.heap (.reference self) "rejected_ops" = some (.integer rejected))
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
    {error : Bool} {completion : UfRejectCompletion}
    (branch : SourceUfHeaderRejectRun self successors predecessors targets saved
      x y hadSucc hadPred error probed final completion) :
    (readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse)) ∧
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (rejected + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  cases branch with
  | @header cleaned restored _ parent hy childRows intervalRows _ nonSelf tree parentRead nonTree intervals back headerRead nonzero established ancestor cleanup restore finish =>
    have refs : readAttribute restored.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
        readAttribute restored.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
        readAttribute restored.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
      cases preamble with
      | preamble capture successor predecessor registration =>
        exact sourceUfHeaderReject_restoreHelper_dfsReferences storage predRegistry parentOwned typeOwned selfOwned
          parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
          forestOwned reads items capture registration edge dfs cleanup restore
    have field := (sourceUfRejectReturn_frames finish).2.2.1
    have finalRefs := And.intro
      ((field self "dfs_tree" (by decide)).trans refs.1)
      (And.intro ((field self "dfs_int" (by decide)).trans refs.2.1)
        ((field self "dfs_revint" (by decide)).trans refs.2.2))
    have counted := sourceUfHeaderReject_originalCounterAndCompletion storage predRegistry selfOwned notFrame original
      xRead yRead predRead succRow predRow preamble edge dfs cleanup restore finish
    exact ⟨finalRefs,counted⟩

end LNF.Reducible.DfsD3
