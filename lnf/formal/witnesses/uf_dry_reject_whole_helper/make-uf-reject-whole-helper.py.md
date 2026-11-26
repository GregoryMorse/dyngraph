import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
def body(name,start='theorem '):
 raw=(f/(name+'.lean')).read_text()
 return raw[raw.index(start):raw.index('\nend LNF.')]
seq=body('SourceUfDryRejectSequence','private theorem ')
seq=seq[:seq.index('theorem sourceUfDryReject_restoreInterval_dfsFields')]
parts=[body('SourceUfDryCallForestReceiver','theorem sourceUfDryCall_restoreDfs_forestReceiver')]
for name in ['SourceUfDryCallForestInputs','SourceUfDryCallForestDfsFields','SourceUfDryCallLoopInputs','SourceUfDryCallLoopState','SourceUfDryCallLoopFields']:
 parts.append(body(name))
parts.append(body('SourceUfDryCallRestoreReferences','private theorem '))
parts.append(body('SourceUfInsertionRestoreRun','private theorem '))
s='\n\n'.join(parts)
s=s.replace('sourceUfDryCall_restore','sourceUfDryRejectSelected_restore')
for name in ['storage','savedInputs','savedRowFrames']:
 s=s.replace('sourceUfDryRejectSelected_restorePrefix_'+name,'sourceUfDryReject_restorePrefix_'+name)
s=s.replace('sourceUfCaller_registrationDfsDryCall_savedInputs','sourceUfCaller_dryRejectCleanup_savedInputs')
s=s.replace('probed dryAfter prefixState : OwnedHeap','probed dryAfter cleaned prefixState : OwnedHeap')
s=s.replace('probed dryAfter : OwnedHeap','probed dryAfter cleaned : OwnedHeap')
# Put cleanup immediately after dry in each declaration, before all restore runs.
needle='    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)'
cleanup='''
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)'''
s=s.replace(needle,needle+cleanup)
s=s.replace('SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer','SourceUfTupleUnpackRun 17 saved.tuple cleaned outer')
s=s.replace('SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState','SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState')
s=s.replace('SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows dryAfter final','SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final')
# All composed source-specific roots now take the actual cleanup run after dry.
s=s.replace('capture registration edge dfs dry','capture registration edge dfs dry cleanup')
# These are native named-field facts ending before cleanup, so extend them by
# the actual non-set attribute frame, instead of assuming the state unchanged.
def clean_field(old,new,address,field):
 value={'"djs_forest"':'targets.forest','"succ"':'targets.children','name':'target'}[field]
 return f'''  obtain ⟨cleanAttrs,cleanOrder,cleanTyped⟩ := ufReadAttribute_beforeType {old}
  have cleanHeap := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ cleanTyped (by trivial)
  have {new} : readAttribute cleaned.heap (.reference {address}) {field} = some (.reference {value}) := by
    simpa only [readAttribute,cleanHeap] using {old}
'''
needle='  have dryField := sourceUfDryCall_namedField (by decide : "djs_forest" ≠ "parent") caller dry\n'
s=s.replace(needle,needle+clean_field('dryField','cleanField','targets.lp','"djs_forest"'))
s=s.replace('prefixRun).trans dryField','prefixRun).trans cleanField')
needle='  have dryFrame := sourceUfDryCall_namedField nonParent probedField dry\n'
s=s.replace(needle,needle+clean_field('dryFrame','cleanFrame','targets.tree','name'))
s=s.replace('have prefixField := prefixFrame.trans dryFrame','have prefixField := prefixFrame.trans cleanFrame')
needle='  have dryChild := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") probedChild dry\n'
s=s.replace(needle,needle+clean_field('dryChild','cleanChild','targets.tree','"succ"'))
s=s.replace('prefixRun).trans dryChild','prefixRun).trans cleanChild')
s=s.replace('theorem sourceUfDryRejectSelected_', 'private theorem sourceUfDryRejectSelected_')
# The normalized public wrapper is the passed full helper composition, with
# cleanup entry facts substituted; it derives selections and complete row keys.
w=body('SourceUfHelperNormalizedRows','theorem sourceUfDryCall_restoreHelper_normalizedRows')
w=w.replace('sourceUfDryCall_restoreHelper_normalizedRows','sourceUfDryReject_restoreHelper_observations')
w=w.replace('sourceUfDryCall_restoreHelper_observations','sourceUfDryRejectSelected_restoreHelper_observations')
w=w.replace('sourceUfCaller_registrationDfsDryCall_savedInputs','sourceUfCaller_dryRejectCleanup_savedInputs')
w=w.replace('probed dryAfter : OwnedHeap','probed dryAfter cleaned : OwnedHeap')
w=w.replace(needle,needle+clean_field('dryChild','cleanChild','targets.tree','"succ"'))
w=w.replace('prefixRun).trans dryChild','prefixRun).trans cleanChild')
w=w.replace('    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)', '    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)'+cleanup)
w=w.replace('SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows dryAfter final','SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final')
w=w.replace('(ufNormalizeSavedRows data.dfs.intervals intervalRows) dryAfter final','(ufNormalizeSavedRows data.dfs.intervals intervalRows) cleaned final')
w=w.replace('sourceUfDryCall_restorePrefix_','sourceUfDryReject_restorePrefix_')
w=w.replace('capture registration edge dfs dry','capture registration edge dfs dry cleanup')
# Distinct private namespace prefix avoids exporting implementation support roots.
allproofs=(seq+'\n'+s+'\n'+w).replace('sourceUfDryRejectSelected_','sourceUfDryRejectWholeSelected_')
header='''import LNF.Reducible.SourceUfDryRejectHelperSegment

/-! Complete prepared helper restoration after actual rejection graph cleanup.
    Compose native forest/link and loop suffixes; derive row selection, key
    coverage and literal helper receivers. Original forest key coverage remains
    an explicit BEFORE premise. No desired AFTER observation/storage premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
(f/'SourceUfDryRejectWholeHelper.lean').write_text(header+allproofs+'\nend LNF.Reducible.DfsD3\n')
