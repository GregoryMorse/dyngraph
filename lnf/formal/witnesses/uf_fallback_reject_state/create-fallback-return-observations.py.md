from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackHelperObservations.lean').read_text()
a=s.index('theorem ');b=s.index(' := by',a);whole=s[a:b];c=whole.index('    (readAttribute final.heap')
header=whole[:c].replace('sourceUfFallbackReject_restoreHelper_observations','sourceUfFallbackReject_return_backendObservations').replace('{final : OwnedHeap}','{restored : OwnedHeap}').replace('cleaned final)','cleaned restored)')
header+='    {final : OwnedHeap} {error : Bool} {completion : UfRejectCompletion}\n    (finish : SourceUfRejectReturnRun self error restored final completion) :\n'
# Previous header already includes the colon introducing its conclusion.
header=header.replace('cleaned restored) :\n','cleaned restored)\n')
conclusion='    ('+whole[c:].strip()+') ∧\n    completion = (if error then .raisedIrreducible else .returnedFalse) ∧\n    ∃ count : Int, readAttribute restored.heap (.reference self) "rejected_ops" = some (.integer count) ∧\n      readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1))'
e=(f/'SourceUfEscapeReject.lean').read_text();a=e.index('private theorem originalRow_array');b=e.index('theorem sourceUfRejectReturn_snapshotObservations',a);private=e[a:b]
a=e.index('  have frames :=',b);b=e.index('\ninductive SourceUfDryEscapeRejectRun',a);body=e[a:b]
# Drop graph conjunct from destructuring and output, and its goal branch.
a=body.index('  rcases observations with');b=body.index('  refine ',a)
body=body[:a]+'''  rcases observations with ⟨⟨treeField,intField,revField⟩,
    ⟨parentSame,typeSame,countSame,work,size,parentField,typeField,countField⟩,
    ⟨⟨aux,reverseSame,childSame,childRows,intervalSame,intervalRows⟩,forestSame,lpField,links⟩⟩
'''+body[b:]
a=body.index('  refine ');b=body.index('    ⟨(field self "dfs_tree"',a)
body=body[:a]+'  refine ⟨'+body[b:].lstrip()
a=body.index('  · intro dictionary selected');b=body.index('  · intro key address read',a);body=body[:a]+body[b:]
body=body.replace(' run',' finish').replace('after.heap','final.heap')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup forestComplete run'
# Scope native preservation proof in the first conjunct; obtain completion/counter directly from actual tail.
body='  have observations := sourceUfFallbackReject_restoreHelper_observations '+args+'\n  refine ⟨?_,sourceUfRejectReturn_counterAndCompletion finish⟩\n'+''.join('  '+line+'\n' if line else '\n' for line in body.splitlines())
body=body.replace('    have frames :=','  · have frames :=',1)
(f/'SourceUfFallbackReturnObservations.lean').write_text('''import LNF.Reducible.SourceUfFallbackHelperObservations
import LNF.Reducible.SourceUfEscapeReject

/-! Preserve actual fallback helper backend observations through the prepared
reject tail and derive its actual integer increment and logical completion.
Graph rollback and original pre-call counter conservation remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+private+header+conclusion+' := by\n'+body+'\nend LNF.Reducible.DfsD3\n')
