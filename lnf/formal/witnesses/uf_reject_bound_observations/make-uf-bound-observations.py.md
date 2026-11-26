from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceUfRejectOriginalObservations.lean').read_text();a=s.index('theorem sourceUfReject_dryEscape_completeObservations');b=s.index(' := by',a)
sig=s[a:s.index(' :\n    UfRollbackSnapshotObservations',a)].replace('sourceUfReject_dryEscape_completeObservations','sourceUfReject_dryEscape_boundObservations')
sig=sig.replace('    {error : Bool}', '''    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))
    {error : Bool}''')
obs=s[s.index(' :\n    UfRollbackSnapshotObservations',a)+3:b]
c=(p/'SourceUfRejectActualReceivers.lean').read_text();calls=c[c.index(' :\n    (∃')+3:c.index(' := by')]
d=(p/'SourceUfCandidateDfsArguments.lean').read_text();args=d[d.index(' :\n    readAttribute inserted.heap')+3:d.index(' := by')]
# Group every component, preserving all existing conjunction/existential scopes.
conclusion=' :\n    ('+obs.strip()+') ∧\n    ('+args.strip()+') ∧\n    ('+calls.strip()+') := by\n'
proof='''  have observations := sourceUfReject_dryEscape_completeObservations storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned
    reads items xRead yRead predRead succRow predRow preamble edge dfs lpOwned forestComplete notFrame originalCounter rejection
  have arguments := sourceUfInsertionPreamble_candidateDfsArguments storage predRegistry succField
    xRead yRead predRead succRow predRow preamble edge
  have receivers := sourceUfReject_dryEscape_actualReceiverCalls storage predRegistry selfOwned notFrame succField predField
    xRead yRead predRead succRow predRow preamble edge dfs rejection
  exact ⟨observations,arguments,receivers⟩
'''
(p/'SourceUfRejectBoundObservations.lean').write_text('import LNF.Reducible.SourceUfCandidateDfsArguments\n\n/-! Complete normal dry ESCAPE observations with actual source argument and receiver bindings.\n    Original constructor/history domains, other rejection paths and physical refinement remain explicit gaps. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+sig+conclusion+proof+'\nend LNF.Reducible.DfsD3\n')
