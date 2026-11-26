import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallForestInputs.lean').read_text();start=old.index('theorem sourceUfDryCall_restoreDfs_forestInputs');end=old.index('\ntheorem sourceUfDryCall_restoreDfs_forestEntry');b=old[start:end]
sig=b[:b.index(' :\n    after.heap')];body=b[b.index('  have current :='):b.index('  refine ⟨(frame _ 30')]
sig=sig.replace('sourceUfDryCall_restoreDfs_forestInputs','sourceUfDryCall_restoreDfs_privateFrame')
body=body.replace('  have inputs := sourceUfDryCall_restorePrefix_savedInputs'+body.split('  have inputs := sourceUfDryCall_restorePrefix_savedInputs')[1].split('\n')[0]+'\n','').replace('  have prefixMemory := inputs.2.1\n','')
s='''import LNF.Reducible.SourceUfDryCallForestDfsFields
import LNF.Reducible.SourceUfLoopForestLinks

/-! Remaining saved helper inputs through actual caller DFS and forest/link
restoration. All receiver roles and saved contents follow source runs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+sig+''' :
    PrivateStorageFrame prefixState after ∧
    (∀ address role, captured.owners address = some role → after.owners address = some role) := by
'''+body+'''  refine ⟨frame,?_⟩
  intro address role owned
  simpa only [sourceUfShallowRestore_owners reverseRestore,intervalFrame.2.2,interOwners] using
    childMemory.2.2.1 address role owned

'''
# Actual full forest signature; key coverage not needed by input protection but reused for compatibility.
b=old[old.index('theorem sourceUfDryCall_restoreDfs_forestLinks'):];sig=b[:b.index(' :\n    forestAfter.heap')]
sig=sig.replace('sourceUfDryCall_restoreDfs_forestLinks','sourceUfDryCall_restoreForest_loopInputs').replace('    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)\n','')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun'
old=(f/'SourceUfForestOuterMemory.lean').read_text();b=old[old.index('    forestAfter.heap saved.parentValues'):old.index('\nend LNF.Reducible.DfsD3')]
start=b.index('  have contents :=');end=b.index('  cases forestRun with')
b=b[:start]+'''  have inputs := sourceUfDryCall_restorePrefix_savedInputs '''+args+'''
  have tail := sourceUfDryCall_restoreDfs_privateFrame '''+args+''' childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have prefixMemory := inputs.2.1
  have parentAtDfs := (tail.1 _ 30 prefixMemory.parents).1.trans inputs.2.2.1.parents
  have typeAtDfs := (tail.1 _ 30 prefixMemory.types).1.trans inputs.2.2.1.types
  have countAtDfs := (tail.1 _ 31 prefixMemory.counts).1.trans inputs.2.2.1.counts
  have tupleAtDfs := (tail.1 _ 92 prefixMemory.tuple).1.trans inputs.2.2.2.2.1
  have memory := ufInsertionOuterSavedMemory_privateFrame prefixMemory tail.1
  have history := sourceUfInsertionCapture_history storage capture
  have forestCaptured := maintainedHistory_oldOwners storage history _ _ forestOwned
  have forestAtDfs := tail.2 _ _ forestCaptured
  have receiver := sourceUfDryCall_restoreDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore
'''+b[end:]
b=b.replace('memory.parents forestOwned','memory.parents forestAtDfs').replace('memory.types forestOwned','memory.types forestAtDfs')
s+=sig+' :\n'+b+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfDryCallLoopInputs.lean').write_text(s)
