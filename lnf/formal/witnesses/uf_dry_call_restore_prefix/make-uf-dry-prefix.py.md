import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s='''import LNF.Reducible.SourceUfDryCall
import LNF.Reducible.SourceUfRestoreEntryMemory

/-! Original saved inputs and receiver bindings through the actual three-write
    restore prefix after source-selected dry-run, without AFTER certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
p=(f/'SourceUfCallerRegistrationRestore.lean').read_text();a=p.index('private theorem dictionaryLists_operations');b=p.index('theorem sourceUfCaller_registrationOperations_savedForest',a)
part=p[a:b].replace('dictionaryLists_operations','dictionaryLists_prefix').replace('sourceUfOperations_payloadContents','prefix_payloadContents').replace('sourceUfOperations_dictionaryFrame','sourceUfRestorePrefix_dictionaryFrame').replace('sourceUfOperations_arrayFrame','sourceUfRestorePrefix_arrayFrame').replace('SourceUfOperationsRun before after','SourceUfInsertionRestorePrefixRun self tuple before after').replace('{before after : OwnedHeap}', '{before after : OwnedHeap} {self tuple : Nat}')
part=part.replace('theorem prefix_payloadContents','private theorem prefix_payloadContents')
s+=part
p=(f/'SourceUfDryCall.lean').read_text();a=p.index('theorem sourceUfDryCall_savedInputs');b=p.index('theorem sourceUfCaller_registrationDfsDryCall_savedInputs',a)
part=p[a:b].replace('sourceUfDryCall_savedInputs','sourceUfRestorePrefix_savedInputs')
part=part.replace('{layout : UfDryRunLayout} {x y : Int}', '{self : Nat}')
part=part.replace('    {body : Nat} {result : UfDryRunOutcome}', '   ')
part=part.replace('    (live : StorageLive before) (memory', '    (memory')
part=part.replace('(call : SourceUfDryCallRun layout x y before after result body)', '(prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple before after)')
a=part.index(' := by');part=part[:a]+''' := by
  have owners := sourceUfScalarWrites_owners (sourceUfPrefix_scalarWrites prefixRun)
  have finalOuter : UfInsertionOuterSavedMemory after saved links := by
    simpa only [UfInsertionOuterSavedMemory, owners] using outer
  exact ⟨sourceUfScalarWrites_savedMemory memory (sourceUfPrefix_scalarWrites prefixRun),
    finalOuter,prefix_payloadContents contents prefixRun,by simpa only [owners] using tupleOwner,
    (sourceUfRestorePrefix_arrayFrame tuple prefixRun).trans tuple,
    (sourceUfRestorePrefix_arrayFrame list prefixRun).trans list,
    fun link member => (sourceUfRestorePrefix_arrayFrame (rows link member) prefixRun).trans (rows link member)⟩

'''
s+=part
p=(f/'SourceUfRestorePrefix.lean').read_text();a=p.index('theorem sourceUfInsertionRestore_prefixOldReferences');b=p.index('theorem sourceUfInsertionRestore_prefixRowsFrame',a)
part=p[a:b];a=part.index(' := by');body=part[a:];a=body.index('  cases prefixRun');body=' := by\n'+body[a:]
s+='''theorem sourceUfRestorePrefix_savedReferences {before after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    (current : before.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)))
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple before after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference targets.reverse)'''+body
p=(f/'SourceUfDryCall.lean').read_text();a=p.index('theorem sourceUfCaller_registrationDfsDryCall_savedInputs');b=p.index('theorem sourceUfDryCall_restore_forest',a)
part=p[a:b].replace('sourceUfCaller_registrationDfsDryCall_savedInputs','sourceUfDryCall_restorePrefix_savedInputs')
part=part.replace('{before captured registered inserted probed after : OwnedHeap}', '{before captured registered inserted probed dryAfter after : OwnedHeap}')
part=part.replace(' x y probed after result body) :', ' x y probed dryAfter result body)\n    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after) :')
part=part.replace('    UfSavedLinksContents after.heap links := by','''    UfSavedLinksContents after.heap links ∧
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by''')
a=part.index('  have initialData');part=part[:a]+'''  have initialData := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned
    selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped
    different forestOwned reads items capture registration edge dfs dry
  have protected := sourceUfRestorePrefix_savedInputs initialData.1 initialData.2.1 initialData.2.2.1
    initialData.2.2.2.1 initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2 prefixRun
  exact ⟨protected.1,protected.2.1,protected.2.2.1,protected.2.2.2.1,protected.2.2.2.2.1,
    protected.2.2.2.2.2.1,protected.2.2.2.2.2.2,
    sourceUfRestorePrefix_savedReferences initialData.2.2.2.2.1 prefixRun⟩

'''
s+=part+'end LNF.Reducible.DfsD3\n'
(f/'SourceUfDryCallRestorePrefix.lean').write_text(s)
