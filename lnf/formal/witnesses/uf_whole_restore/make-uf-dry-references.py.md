import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallLoopState.lean').read_text();b=old[old.index('theorem sourceUfDryCall_restoreLoop_state'):];sig=b[:b.index(' :\n    final.heap')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
base=args+' forestOwned reads items capture registration edge dfs dry'
p=(f/'SourceUfLoopDfsFrames.lean').read_text();p=p[p.index('  obtain ⟨currentEntries'):p.index('\ntheorem sourceUfInsertionRestore_loopDfsFrames')]
generic='''private theorem restoreSuffix_referenceFrame
    {prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self address target : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {childRows intervalRows : List UfSavedRow} {outer : List Value} {name : String}
    (prefixField : readAttribute prefixState.heap (.reference address) name = some (.reference target))
    (nonLp : name ≠ "lp") (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (nonLoopParent : name ≠ "loopParent") (nonType : name ≠ "looptype")
    (nonCount : name ≠ "loopcounts") (nonWork : name ≠ "work") (nonSize : name ≠ "last_size")
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    readAttribute final.heap (.reference address) name = some (.reference target) := by
'''+p
s='''import LNF.Reducible.SourceUfDryCallLoopFields

/-! The actual caller's captured self DFS references survive every source-ordered
restore phase. No unchanged dry-run state or desired AFTER premise is used. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+generic
s+=sig.replace('sourceUfDryCall_restoreLoop_state','sourceUfDryCall_restoreLoop_dfsReferences')+''' :
    readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
  have inputs := sourceUfCaller_registrationDfsDryCall_savedInputs '''+base+'''
  have prefixRefs := sourceUfRestorePrefix_savedReferences inputs.2.2.2.2.1 prefixRun
  refine ⟨?_,?_,?_⟩
  · exact restoreSuffix_referenceFrame prefixRefs.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      childRestore interleave intervalRestore reverseRestore forestRun loopRun
  · exact restoreSuffix_referenceFrame prefixRefs.2.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      childRestore interleave intervalRestore reverseRestore forestRun loopRun
  · exact restoreSuffix_referenceFrame prefixRefs.2.2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      childRestore interleave intervalRestore reverseRestore forestRun loopRun

end LNF.Reducible.DfsD3
'''
(f/'SourceUfDryCallRestoreReferences.lean').write_text(s)
