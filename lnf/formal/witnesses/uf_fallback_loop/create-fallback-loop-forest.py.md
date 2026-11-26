from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');d=(f/'SourceUfDryRejectWholeHelper.lean').read_text();s=(f/'SourceUfFallbackLoopState.lean').read_text()
header=s[s.index('theorem '):s.index(' :\n    final.heap')].replace('sourceUfFallbackReject_restoreLoop_state','sourceUfFallbackReject_restoreLoop_dfsForestFields')
a=d.index('private theorem sourceUfDryRejectWholeSelected_restoreLoop_dfsForestFields');b=d.index('\n\nprivate theorem restoreSuffix_referenceFrame',a);d=d[a:b]
c=d[d.index('\n    (forestComplete :'):d.index(' := by')];body=d[d.index('  have dfsResult :='):]
body=body.replace('sourceUfDryRejectWholeSelected_restoreLoop_dfsFields','sourceUfFallbackReject_restoreLoop_dfsFields').replace('sourceUfDryRejectWholeSelected_restoreDfs_forestLinks','sourceUfFallbackReject_restoreDfs_forestLinks').replace('sourceUfDryRejectWholeSelected_restoreLoop_state','sourceUfFallbackReject_restoreLoop_state').replace('sourceUfCaller_dryRejectCleanup_savedInputs','sourceUfCaller_registrationDfsFallbackReject_savedInputs').replace('capture registration edge dfs dry cleanup','capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback fallbackCleanup')
body=body.replace('fallbackCleanup','cleanup').replace('prefixRun childSelection intervalSelection childComplete intervalComplete childRestore','prefixRun childRestore')
(f/'SourceUfFallbackLoopForest.lean').write_text('''import LNF.Reducible.SourceUfFallbackLoopDfs
import LNF.Reducible.SourceUfLoopForestLinks

/-! All restored DFS and original forest/link observations survive the actual loop.
Original forest key-order completeness remains an explicit native BEFORE clause. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+c+' := by\n'+body+'\nend LNF.Reducible.DfsD3\n')
