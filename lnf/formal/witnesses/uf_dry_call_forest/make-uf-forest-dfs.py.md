import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallForestInputs.lean').read_text();b=old[old.index('theorem sourceUfDryCall_restoreDfs_forestLinks'):];sig=b[:b.index(' :\n    forestAfter.heap')]
sig=sig.replace('sourceUfDryCall_restoreDfs_forestLinks','sourceUfDryCall_restoreDfs_forestLinks_dfsFields')
# forestComplete concerns restoration of all original links, not preservation of DFS fields; remove here.
sig=sig.replace('    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)\n','')
old=(f/'SourceUfForestDfsFrames.lean').read_text();b=old[old.index('    UfDfsAuxiliaryRestored forestAfter.heap'):old.index('\nend LNF.Reducible.DfsD3')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun'
start=b.index('  have dfs :=');end=b.index('  have history :=')
b=b[:start]+'''  have dfsResult := sourceUfDryCall_restoreRows_dfsFields '''+args+''' childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have receiver := sourceUfDryCall_restoreDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore
  have childMemory := sourceUfDryCall_restoreChild_entryMemory '''+args+''' childSelection intervalSelection childRestore
'''+b[end:]
b=b.replace('simpa only [interOwners,childMemory.2.2.1] using capturedRows','exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (capturedRows row member)')
b=b.replace('simpa only [interOwners,childMemory.2.2.1] using intervalCaptured','simpa only [interOwners] using childMemory.2.2.1 _ _ intervalCaptured')
start=b.index('  have owners : after.owners = captured.owners :=');end=b.index('  obtain ⟨attrs,attrOrder,treeTyped⟩',start)
b=b[:start]+b[end:]
b=b.replace('    simpa only [owners] using maintainedHistory_oldOwners storage history address role owned','    simpa only [sourceUfShallowRestore_owners reverseRestore,intervalFrame.2.2,interOwners] using\n      childMemory.2.2.1 address role (maintainedHistory_oldOwners storage history address role owned)')
b=b.replace('have forestOwned := transport _ _ forestOwnedBefore','have forestAtEntry := transport _ _ forestOwned').replace('typed owned forestOwned different','typed owned forestAtEntry different')
b=b.replace('dfs.','dfsResult.').replace('reads.dfsResult.','reads.dfs.')
s='''import LNF.Reducible.SourceUfDryCallForestInputs

/-! Every restored DFS observation survives actual lp/forest/link restoration.
No equality of the probing or final state is a caller premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+sig+' :\n'+b+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfDryCallForestDfsFields.lean').write_text(s)
