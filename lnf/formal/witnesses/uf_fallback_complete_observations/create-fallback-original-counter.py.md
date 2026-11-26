from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');src=(f/'SourceUfRejectOriginalCounter.lean').read_text()
a=src.index('theorem sourceUfReject_dryEscape_originalCounter');b=src.index('    {error : Bool}',a)
head=src[a:b].replace('sourceUfReject_dryEscape_originalCounter','sourceUfInsertionPreamble_rejectedCounter').replace('probed final : OwnedHeap','probed : OwnedHeap')
s='''import LNF.Reducible.SourceUfFallbackRejectCounter

/-! Original rejected_ops through fixed-vertex preamble and actual failing
fallback/helper/tail. Actual counter reads follow native phase frames; the
original BEFORE caller role excludes DFS scratch frame. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+head+'''    : readAttribute probed.heap (.reference self) "rejected_ops" = some (.integer count) ∧
      CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
      probed.owners self = some (.privateStorage token) := by
'''
proof=src[src.index('  obtain ⟨succEntries',a):src.index('    cases rejection with',a)]
s+=proof+'''    exact ⟨probedField,(sourceCallerInsertionDfsRun_result (sourceCallerEdgeRun_storage capturedStorage edge) dfs).1,
      sourceCallerInsertionDfsRun_oldOwners (sourceCallerEdgeRun_storage capturedStorage edge) dfs _ _ insertedOwned⟩

'''
head2=head.replace('sourceUfInsertionPreamble_rejectedCounter','sourceUfFallbackReject_originalCounterAndCompletion').replace('{before captured registered inserted probed : OwnedHeap}','{before captured registered inserted probed entered failed cleaned restored final : OwnedHeap}\n    {layout : TreeConstructorLayout}\n    {sources allsources stack visited intervals reverse parents types lp forest tuple : Nat}\n    {mode : Option Nat} {fallbackCount : Int}')
s+=head2+'''    (increment : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (fallbackCount + 1)) = some entered)
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited intervals reverse parents types lp forest mode entered failed)
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    {childRows intervalRows : List UfSavedRow}
    (restore : SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored)
    {error : Bool} {completion : UfRejectCompletion}
    (finish : SourceUfRejectReturnRun self error restored final completion) :
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  have probedCounter := sourceUfInsertionPreamble_rejectedCounter storage predRegistry selfOwned notFrame original
    xRead yRead predRead succRow predRow preamble edge dfs
  exact sourceUfFallbackReject_counterAndCompletion probedCounter.2.1.core.live probedCounter.2.1.successors
    probedCounter.2.2 probedCounter.1 increment fallback cleanup restore finish

end LNF.Reducible.DfsD3
'''
(f/'SourceUfFallbackOriginalCounter.lean').write_text(s)
