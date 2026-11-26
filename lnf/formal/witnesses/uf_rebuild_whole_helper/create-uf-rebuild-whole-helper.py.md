import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
base=(f/'SourceUfRebuildNormalizedRows.lean').read_text()
out=[]
for reject in [False,True]:
 old='sourceUfRebuild_'+('rejectCleanup' if reject else 'dry')+'RestorePrefix_childrenNormalized'
 start=base.index('theorem '+old);end=base.index(' := by',start)
 sig=base[start:end]
 sig=sig[:sig.index('    (prefixRun :')]
 sig=sig.replace(old,'sourceUfRebuild_'+('rejectCleanup' if reject else 'dry')+'RestoreHelper_observations')
 sig=sig.replace(' cleaned after : OwnedHeap',' cleaned : OwnedHeap').replace(' dryAfter after : OwnedHeap',' dryAfter : OwnedHeap')
 helperName='sourceUfDryReject_restoreHelper_observations' if reject else 'sourceUfDryCall_restoreHelper_normalizedRows'
 src=(f/('SourceUfDryRejectWholeHelper.lean' if reject else 'SourceUfHelperNormalizedRows.lean')).read_text()
 a=src.index('theorem '+helperName);a=src.index('    (run : SourceUfInsertionRestoreRun',a);b=src.index(' := by',a)
 conclusion=src[a:b]
 conclusion='    {childRows intervalRows : List UfSavedRow} {final : OwnedHeap}\n'+conclusion
 conclusion=conclusion.replace('before.heap','rebuilt.heap').replace('data.dfs','initialDfs')
 for field,target in [('childRefs','children'),('intervalRefs','intervals'),('forest','forest')]:
  conclusion=conclusion.replace('data.'+field+' key = some (.reference ', 'readSubscript rebuilt.heap (.reference targets.'+target+') (.integer key) = some (.reference ')
 a=base.index('  have caller :=',start);b=base.index('  have frames :=',a)
 derive=base[a:b]
 derive+='  have forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder := by\n    simpa only [equality.1,equality.2] using complete\n'
 proof='  have observed := '+helperName+' ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.1 owners.2.2.2.2 reads dataItems capture registration edge dfs dry '+('cleanup ' if reject else '')+'forestComplete run\n'
 proof+='  simpa only [readSubscript,reads.children,reads.intervals,reads.forest,same] using observed\n'
 out.append(sig+conclusion+' := by\n'+derive+proof)
(f/'SourceUfRebuildWholeHelper.lean').write_text('''import LNF.Reducible.SourceUfRebuildNormalizedRows
import LNF.Reducible.SourceUfHelperNormalizedRows
import LNF.Reducible.SourceUfDryRejectWholeHelper

/-! Actual normal rebuild derives the ordinary native premises of complete
    restore-helper observations. Both full helper chronologies are retained;
    rejection includes graph cleanup. Equality is to the rebuilt capture
    boundary. Whole caller binding and correction application remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+ '\n'.join(out)+'\nend LNF.Reducible.DfsD3\n')
