from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');d=(f/'SourceUfDryRejectWholeHelper.lean').read_text();s=(f/'SourceUfFallbackHelperLoopObservations.lean').read_text()
a=d.index('private theorem restoreSuffix_referenceFrame');b=d.index('private theorem sourceUfDryRejectWholeSelected_restoreLoop_dfsReferences',a);suffix=d[a:b]
s=s.replace('import LNF.Reducible.SourceUfFallbackLoopForest','import LNF.Reducible.SourceUfFallbackHelperLoopObservations')
s=s.replace('sourceUfFallbackReject_restoreHelper_loopObservations','sourceUfFallbackReject_restoreHelper_dfsReferences')
s=s.replace('    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)\n','')
a=s.index('    ((UfDfsAuxiliaryRestored');b=s.index(' := by',a)
refs='''    readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse)'''
s=s[:a]+refs+s[b:]
a=s.index('    have restored :=');s=s[:a]+'''    have prefixRefs := sourceUfRestorePrefix_savedReferences inputs.2.2.2.2.1 prefixRun
    refine ⟨?_,?_,?_⟩
    · exact restoreSuffix_referenceFrame prefixRefs.1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        block interleave intervalRestore reverseRestore forestRun loopRun
    · exact restoreSuffix_referenceFrame prefixRefs.2.1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        block interleave intervalRestore reverseRestore forestRun loopRun
    · exact restoreSuffix_referenceFrame prefixRefs.2.2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        block interleave intervalRestore reverseRestore forestRun loopRun

end LNF.Reducible.DfsD3
'''
s=s.replace('private theorem snapshotTupleValues_injective',suffix+'\nprivate theorem snapshotTupleValues_injective')
s=s.replace('Bind final DFS, forest, item parent/rank and loop state restoration to the actual full\n    helper FINAL state. Caller DFS references and reject counter/return remain open.','Bind all three caller DFS pointers to the actual helper FINAL state.\n    Native prefix assignments and suffix frames derive these references. No desired AFTER premise.')
(f/'SourceUfFallbackHelperReferences.lean').write_text(s)
# Compose the existing exact non-graph observations in the same order as dry rollback.
s=(f/'SourceUfFallbackHelperLoopObservations.lean').read_text();a=s.index('theorem sourceUfFallbackReject_restoreHelper_loopObservations');b=s.index('    ((UfDfsAuxiliaryRestored',a);header=s[a:b].replace('sourceUfFallbackReject_restoreHelper_loopObservations','sourceUfFallbackReject_restoreHelper_observations')
a=d.index('private theorem sourceUfDryRejectWholeSelected_restoreHelper_observations');b=d.index(' := by',a);part=d[a:b];conclusion=part[part.index(' :\n    (readAttribute')+3:]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup'
body='  have refs := sourceUfFallbackReject_restoreHelper_dfsReferences '+args+' run\n  have observations := sourceUfFallbackReject_restoreHelper_loopObservations '+args+' forestComplete run\n  exact ⟨refs,observations.2,observations.1⟩\n'
(f/'SourceUfFallbackHelperObservations.lean').write_text('''import LNF.Reducible.SourceUfFallbackHelperReferences

/-! Compose all helper backend/snapshot observations at its actual FINAL state.
Original native BEFORE domains and forest completeness remain explicit;
paired graph rollback, reject tail and full caller/history binding are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+conclusion+' := by\n'+body+'\nend LNF.Reducible.DfsD3\n')
