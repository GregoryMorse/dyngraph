import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfDryCallRestoreSequence.lean').read_text();a=s.index('theorem sourceUfDryCall_restoreRows_sequence');b=s.index('\n    {childRows intervalRows',a)
base=s[a:b]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun'
old=(f/'SourceUfAuxiliaryRestore.lean').read_text();a=old.index('    (selection :',old.index('theorem sourceUfInsertionRestore_childAuxiliaryInputs'));b=old.index(' := by',a)
tail=old[a:b]
aux=base.replace('sourceUfDryCall_restoreRows_sequence','sourceUfDryCall_restoreChild_auxiliaryInputs')+'\n    {childRows : List UfSavedRow} {childState : OwnedHeap}\n'+tail+''' := by
  have current := sourceUfDryCall_restorePrefix_storage '''+args+'''
  have inputs := sourceUfDryCall_restorePrefix_savedInputs '''+args+'''
  have history := sourceUfInsertionCapture_history storage capture
  have capturedRows := sourceUfCapture_childRowOwners storage reads capture selection
  have rowOwners : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) :=
    fun row member => current.2.2 _ _ (capturedRows row member)
  have targetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have frame := (sourceUfOldRowsRestore_entryFrame current.2.1 rowOwners (by intro key token; simp)
    (current.2.2 _ _ targetCaptured) (by intro token; simp) childRestore).1
  have saved := snapshotContents_privateFrame inputs.1.dfs inputs.2.2.1.dfs frame
  exact ⟨saved.parents,saved.roots,saved.level⟩

'''
a=s.index('theorem sourceUfDryCall_restoreRows_sequence');b=s.index(' := by',a)
sig=s[a:b].replace('sourceUfDryCall_restoreRows_sequence','sourceUfDryCall_restoreRows_dfsFields').replace('    after.heap targets.reverse = before.heap targets.reverse ∧','    UfDfsAuxiliaryRestored after.heap targets.tree data.dfs ∧\n    after.heap targets.reverse = before.heap targets.reverse ∧',1)
old=(f/'SourceUfDfsFields.lean').read_text();a=old.index(' := by',old.index('theorem sourceUfInsertionRestore_dfsFields'));body=old[a+len(' := by'):old.index('\nend LNF.Reducible.DfsD3',a)]
a=body.index('  have allRows');b=body.index('  have interRegistry',a)
body=body[:a]+'''  have allRows := sourceUfDryCall_restoreRows_sequence '''+args+''' childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have auxInputs := sourceUfDryCall_restoreChild_auxiliaryInputs '''+args+''' childSelection childRestore
  have childMemory := sourceUfDryCall_restoreChild_entryMemory '''+args+''' childSelection intervalSelection childRestore
  have auxiliary := sourceUfInterleave_contents childMemory.1 childMemory.2.1.dfs auxInputs interleave
'''+body[b:]
body=body.replace('simpa only [interOwners,childMemory.2.2.1] using capturedRowOwners','exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (capturedRowOwners row member)')
body=body.replace('simpa only [interOwners,childMemory.2.2.1] using intervalCaptured','simpa only [interOwners] using childMemory.2.2.1 _ _ intervalCaptured').replace('simpa only [interOwners,childMemory.2.2.1] using reverseCaptured','simpa only [interOwners] using childMemory.2.2.1 _ _ reverseCaptured')
(f/'SourceUfDryCallDfsFields.lean').write_text('''import LNF.Reducible.SourceUfDryCallRestoreSequence
import LNF.Reducible.SourceUfDfsFields

/-! All six DFS field observations through the actual UF caller probe and
    source-ordered restore segment, including enabled level dictionaries. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+aux+sig+' := by'+body+'\nend LNF.Reducible.DfsD3\n')
