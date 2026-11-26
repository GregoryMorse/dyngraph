from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
src=(f/'SourceUfFallbackRestoreGraphRollback.lean').read_text();a=src.index('theorem sourceUfFallbackReject_restoreHelper_graphRollback');b=src.index('    final.heap successors',a);head=src[a:b]
head=head.replace('sourceUfFallbackReject_restoreHelper_graphRollback','sourceUfFallbackReject_restoreHelper_snapshotObservations')
head=head.replace('    (run : SourceUfInsertionRestoreRun','    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)\n    (run : SourceUfInsertionRestoreRun')
s='''import LNF.Reducible.SourceUfFallbackRestoreGraphRollback
import LNF.Reducible.SourceUfFallbackReturnObservations

/-! Complete original snapshot observations through actual fixed-vertex
preamble, failing fallback, conditional cleanup and restore helper/reject tail.
Native BEFORE domains and forest completeness remain explicit. Original
pre-call rejected_ops and outer dispatch/catch binding remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+head+'''    UfRollbackSnapshotObservations before.heap final.heap self successors predecessors targets data := by
  have graph := sourceUfFallbackReject_restoreHelper_graphRollback storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs fallbackRead fallbackWrite costRead fallback cleanup lpOwned run
  cases preamble with
  | preamble capture successor predecessor registration =>
    have backend := sourceUfFallbackReject_restoreHelper_observations storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs fallbackRead fallbackWrite costRead fallback cleanup forestComplete run
    exact ⟨graph,backend⟩

'''
head2=head.replace('sourceUfFallbackReject_restoreHelper_snapshotObservations','sourceUfFallbackReject_return_snapshotObservations').replace('cleaned final : OwnedHeap','cleaned restored : OwnedHeap').replace('intervalRows cleaned final) :','intervalRows cleaned restored)\n    {final : OwnedHeap} {error : Bool} {completion : UfRejectCompletion}\n    (finish : SourceUfRejectReturnRun self error restored final completion) :')
s+=head2+'''    UfRollbackSnapshotObservations before.heap final.heap self successors predecessors targets data ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) ∧
    ∃ actual : Int, readAttribute restored.heap (.reference self) "rejected_ops" = some (.integer actual) ∧
      readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (actual + 1)) := by
  have restoredSnapshot := sourceUfFallbackReject_restoreHelper_snapshotObservations storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs fallbackRead fallbackWrite costRead fallback cleanup lpOwned forestComplete run
  exact ⟨sourceUfRejectReturn_snapshotObservations storage predRegistry reads restoredSnapshot finish,
    sourceUfRejectReturn_counterAndCompletion finish⟩

end LNF.Reducible.DfsD3
'''
(f/'SourceUfFallbackSnapshotObservations.lean').write_text(s)
