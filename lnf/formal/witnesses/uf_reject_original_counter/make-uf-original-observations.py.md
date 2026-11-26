from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfEscapeReject.lean').read_text()
a=s.index('theorem sourceUfReject_dryEscape_snapshotObservations');b=s.index('    (rejection :',a)
sig=s[a:b].replace('sourceUfReject_dryEscape_snapshotObservations','sourceUfReject_dryEscape_completeObservations')
sig=sig.replace('    {error : Bool} {completion : UfRejectCompletion}', '''    (notFrame : token ≠ 0)
    {count : Int}
    (originalCounter : readAttribute before.heap (.reference self) "rejected_ops" = some (.integer count))
    {error : Bool} {completion : UfRejectCompletion}''')
body='''    (rejection : SourceUfDryEscapeRejectRun self successors predecessors targets saved x y
      hadSucc hadPred error probed final completion) :
    UfRollbackSnapshotObservations before.heap final.heap self successors predecessors targets data ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) ∧
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1)) := by
  have snapshot := sourceUfReject_dryEscape_snapshotObservations storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned
    reads items xRead yRead predRead succRow predRow preamble edge dfs lpOwned forestComplete rejection
  have counter := sourceUfReject_dryEscape_originalCounter storage predRegistry selfOwned notFrame originalCounter
    xRead yRead predRead succRow predRow preamble edge dfs rejection
  exact ⟨snapshot.1,snapshot.2.1,counter⟩

end LNF.Reducible.DfsD3
'''
(f/'SourceUfRejectOriginalObservations.lean').write_text('''import LNF.Reducible.SourceUfRejectOriginalCounter

/-! Complete logical snapshot and original counter observations for normal
    prepared dry-ESCAPE rejection, in the exact original storage domain. This
    does not assert totality, other reject paths or physical runtime rollback. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+sig+body)
