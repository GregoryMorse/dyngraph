import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
old=Path('lnf/formal/LNF/Reducible/SourceUfCaptureAddNodeRestore.lean').read_text()
sig=old[old.index('theorem sourceUfCapture_addNode_restore_forest '):old.index(' := by\n  have savedData',old.index('theorem sourceUfCapture_addNode_restore_forest '))]
sig=sig.replace('sourceUfCapture_addNode_restore_forest','sourceUfCapture_addNode_operations_restore_forest').replace('{restored after : OwnedHeap}','{changed restored after : OwnedHeap}\n    (operations : SourceUfOperationsRun registered changed)').replace('saved.forestValues registered restored','saved.forestValues changed restored')
body=old[old.index('  have separate :=',old.index('theorem sourceUfCapture_addNode_restore_forest ')):old.index('\nend LNF.Reducible.DfsD3')]
body=body.replace('savedData.2.1 separate','currentForest separate').replace('savedData.2.2.1 forestRestore).trans savedData.2.2.1','currentList forestRestore).trans currentList').replace('(savedData.2.2.2.1 link member) forestRestore).trans (savedData.2.2.2.1 link member)','(currentRows link member) forestRestore).trans (currentRows link member)')
s='''import LNF.Reducible.SourceUfCaptureAddNodeRestore

/-! Non-readonly UF operations after complete registration preserve the captured
    restore inputs. Exact old forest/order and parent/rank follow from actual
    clear/update and saved-value loop; no AFTER snapshot certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+sig+''' := by
  have savedData := sourceUfCapture_addNode_savedForest storage predRegistry parentOwned typeOwned selfOwned
    parentExcluded typeExcluded selfExcluded lpTyped forestOwned reads items capture registration
  have currentForest := (sourceUfOperations_dictionaryFrame savedData.2.1 operations).trans savedData.2.1
  have currentList := (sourceUfOperations_arrayFrame savedData.2.2.1 operations).trans savedData.2.2.1
  have currentRows : UfSavedLinksContents changed.heap links := by
    intro link member
    exact (sourceUfOperations_arrayFrame (savedData.2.2.2.1 link member) operations).trans (savedData.2.2.2.1 link member)
'''+body+'\nend LNF.Reducible.DfsD3\n'
Path('lnf/formal/LNF/Reducible/SourceUfAddNodeOperationsRestore.lean').write_text(s)
