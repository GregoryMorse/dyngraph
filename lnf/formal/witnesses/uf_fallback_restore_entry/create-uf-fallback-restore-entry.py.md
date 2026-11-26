import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s='''import LNF.Reducible.SourceUfFallbackRejectInputs
import LNF.Reducible.SourceUfNormalizedRows

/-! Native restore entry after the failed-fallback cleanup. The first actual
three assignments recover the original DFS references. Native row reads, not
proof annotations on rows, determine normalized values and saved array contents.
Full receiver/old-row rollback, interval interleaving and suffix remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem selected_contents {heap : Heap} {address : Nat}
    {payload : Int → Option (List Value)} {order : List Int} {rows : List UfSavedRow}
    (copy : SnapshotDictionaryLists heap address payload order)
    (selection : ∀ row, row ∈ rows →
      readSubscript heap (.reference address) (.integer row.key) = some (.reference row.source) ∧
      payload row.key = some row.values) : UfSavedRowsContents heap rows := by
  intro row member
  have selected := selection row member
  have entry : snapshotStoredEntries heap address row.key = some (.reference row.source) := by
    simpa only [readSubscript,copy.typed] using selected.1
  obtain ⟨cell,values,reference,typed,actual⟩ := copy.cells _ _ entry
  have cellEqual := Value.reference.inj reference
  have valuesEqual := Option.some.inj (actual.symm.trans selected.2)
  simpa only [← cellEqual,valuesEqual] using typed

'''
for name,field,refs,rowsfield in [('Child','children','children','childRows'),('Interval','intervals','intervals','intervalRows')]:
 s+=f'''theorem sourceUfSaved{name}Rows_nativeDomain {{before after : OwnedHeap}}
    {{target : Nat}} {{saved : UfInsertionSaved}} {{data : UfInsertionPayload}} {{rows : List UfSavedRow}}
    (contents : UfInsertionPayloadContents before.heap saved data)
    (run : SourceUfOldRowsRestoreRun target saved.{rowsfield} saved.dfs.{field} rows before after) :
    SourceUfOldRowsRestoreRun target saved.{rowsfield} saved.dfs.{field}
      (ufNormalizeSavedRows data.dfs.{field} rows) before after ∧
    (∀ row, row ∈ ufNormalizeSavedRows data.dfs.{field} rows →
      readSubscript before.heap (.reference saved.{rowsfield}) (.integer row.key) = some (.reference row.row) ∧
      readSubscript before.heap (.reference saved.dfs.{field}) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.{field} row.key = some row.values) ∧
    UfSavedRowsContents before.heap (ufNormalizeSavedRows data.dfs.{field} rows) := by
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.{refs} contents.dfs.{field} rfl rfl run
  exact ⟨normalized.1,normalized.2,selected_contents contents.dfs.{field}
    (fun row member => (normalized.2 row member).2)⟩

'''
src=(f/'SourceUfFallbackRejectInputs.lean').read_text();a=src.index('theorem sourceUfCaller_registrationDfsFallbackReject_savedInputs');sig=src[a:src.index(' := by',a)]
sig=sig.replace('sourceUfCaller_registrationDfsFallbackReject_savedInputs','sourceUfFallbackReject_restorePrefix_savedInputs').replace('failed after : OwnedHeap','failed cleaned after : OwnedHeap').replace('failed after) :','failed cleaned)\n    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after) :')
sig=sig.replace('    UfSavedLinksContents after.heap links','    UfSavedLinksContents after.heap links ∧\n    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧\n    readAttribute after.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧\n    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference targets.reverse)')
args='''storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup'''
s+=sig+''' := by
  have initialData := sourceUfCaller_registrationDfsFallbackReject_savedInputs '''+args+'''
  have preserved := sourceUfRestorePrefix_savedInputs initialData.1 initialData.2.1 initialData.2.2.1
    initialData.2.2.2.1 initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2 prefixRun
  exact ⟨preserved.1,preserved.2.1,preserved.2.2.1,preserved.2.2.2.1,preserved.2.2.2.2.1,
    preserved.2.2.2.2.2.1,preserved.2.2.2.2.2.2,
    sourceUfRestorePrefix_savedReferences initialData.2.2.2.2.1 prefixRun⟩

'''
a=sig.index(' :\n    UfInsertionSavedMemory')
head=sig[:a].replace('sourceUfFallbackReject_restorePrefix_savedInputs','sourceUfFallbackReject_restoreChild_nativeDomain')
head+='''
    {target : Nat} {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun target saved.childRows saved.dfs.children rows after restored) :
    SourceUfOldRowsRestoreRun target saved.childRows saved.dfs.children
      (ufNormalizeSavedRows data.dfs.children rows) after restored ∧
    (∀ row, row ∈ ufNormalizeSavedRows data.dfs.children rows →
      readSubscript after.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript after.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values) ∧
    UfSavedRowsContents after.heap (ufNormalizeSavedRows data.dfs.children rows) := by
  have inputs := sourceUfFallbackReject_restorePrefix_savedInputs '''+args+''' prefixRun
  exact sourceUfSavedChildRows_nativeDomain inputs.2.2.1 restore
'''
s+=head+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfFallbackRestoreEntry.lean').write_text(s)
print('Created native row-domain and actual fallback restore-entry batch, four roots.')
