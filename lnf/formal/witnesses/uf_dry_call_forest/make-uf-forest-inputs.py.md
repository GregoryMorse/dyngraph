import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallDfsFields.lean').read_text();b=old[old.index('theorem sourceUfDryCall_restoreRows_dfsFields'):];sig=b[:b.index(' :\n    UfDfsAuxiliaryRestored')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun'
old=(f/'SourceUfForestInputs.lean').read_text();b=old[old.index('    after.heap saved.forestValues'):old.index('\nend LNF.Reducible.DfsD3')]
start=b.index('  have contents :=');end=b.index('  have history :=');b=b[:start]+'''  have current := sourceUfDryCall_restorePrefix_storage '''+args+'''
  have inputs := sourceUfDryCall_restorePrefix_savedInputs '''+args+'''
  have prefixMemory := inputs.2.1
  have childMemory := sourceUfDryCall_restoreChild_entryMemory '''+args+''' childSelection intervalSelection childRestore
'''+b[end:]
b=b.replace('simpa only [entry.2.2] using childOwnersCaptured','exact fun row member => current.2.2 _ _ (childOwnersCaptured row member)').replace('simpa only [entry.2.2] using childTargetCaptured','exact current.2.2 _ _ childTargetCaptured').replace('sourceUfOldRowsRestore_entryFrame entry.1','sourceUfOldRowsRestore_entryFrame current.2.1')
b=b.replace('simpa only [interOwners,childMemory.2.2.1] using intervalOwnersCaptured','exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (intervalOwnersCaptured row member)')
b=b.replace('simpa only [interOwners,childMemory.2.2.1] using intervalOwnerCaptured','simpa only [interOwners] using childMemory.2.2.1 _ _ intervalOwnerCaptured')
b=b.replace('  have rowOwners : rowState.owners = captured.owners := intervalFrame.2.2.trans (interOwners.trans childMemory.2.2.1)\n','')
b=b.replace('simpa only [rowOwners] using reverseOwnerCaptured','simpa only [intervalFrame.2.2,interOwners] using childMemory.2.2.1 _ _ reverseOwnerCaptured')
start=b.index('  have forestProbe :=')
b=b[:start]+'''  refine ⟨(frame _ 30 prefixMemory.forest).1.trans inputs.2.2.1.forest,
    (frame _ 90 prefixMemory.linksOwned).1.trans inputs.2.2.2.2.2.1,?_,
    (frame _ 92 prefixMemory.tuple).1.trans inputs.2.2.2.2.1,
    ufInsertionOuterSavedMemory_privateFrame prefixMemory frame⟩
  intro link member
  exact (frame _ 91 (prefixMemory.rows link member)).1.trans (inputs.2.2.2.2.2.2.1 link member)
'''
s='''import LNF.Reducible.SourceUfDryCallForestReceiver

/-! Actual caller forest/link inputs and source-selected restoration, after
all six DFS restore phases. Original contents are derived, not assumed AFTER. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+sig.replace('sourceUfDryCall_restoreRows_dfsFields','sourceUfDryCall_restoreDfs_forestInputs')+' :\n'+b+'\n'
# Joint entry result: exact same caller/row source premises, additional original role and actual unpack.
entrysig=sig.replace('sourceUfDryCall_restoreRows_dfsFields','sourceUfDryCall_restoreDfs_forestEntry')
entrysig=entrysig.replace('    (forestOwned :','    (lpOwned : before.owners targets.lp = some (.privateStorage 71))\n    (forestOwned :',1)
entrysig=entrysig.replace('    (prefixRun :','    {outer : List Value}\n    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)\n    (prefixRun :',1)
s+=entrysig+''' :
    (after.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    UfInsertionOuterSavedMemory after saved links) ∧
    outer[6]? = some (.reference targets.lp) ∧
    outer[7]? = some (.reference saved.forestValues) ∧
    outer[8]? = some (.reference saved.linksList) ∧
    readAttribute after.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  exact ⟨sourceUfDryCall_restoreDfs_forestInputs '''+args+''' childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore,
    sourceUfDryCall_restoreDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore⟩

'''
# Reuse universal forest/link restoration proof with actual entry theorem.
old=(f/'SourceUfForestLinks.lean').read_text();body=old[old.index('    forestAfter.heap targets.forest = before.heap targets.forest ∧'):old.index('\nend LNF.Reducible.DfsD3')]
start=body.index('  have inputs :=');end=body.index('  have linkData :=');body=body[:start]+'''  have entry := sourceUfDryCall_restoreDfs_forestEntry storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have inputs := entry.1
  have receiver := entry.2
'''+body[end:]
linksig=entrysig.replace('sourceUfDryCall_restoreDfs_forestEntry','sourceUfDryCall_restoreDfs_forestLinks')
linksig+='\n    {forestAfter : OwnedHeap}\n    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)\n    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)'
s+=linksig+' :\n'+body+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfDryCallForestInputs.lean').write_text(s)
