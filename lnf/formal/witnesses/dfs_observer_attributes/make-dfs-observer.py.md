import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
def block(file,start,end):
 s=(f/file).read_text();return s[s.index('theorem '+start):s.index('theorem '+end)]
s='''import LNF.Reducible.SourceUfDryCallDfsFields

/-! Existing non-private-frame attribute receivers survive actual DFS history.
The observer owner and separation are BEFORE domains; no AFTER frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''
b=block('SourceDfsMaintainedHistory.lean','maintainedHistory_attributeFrame','dictionaryType_setMutation')
b=b.replace('maintainedHistory_attributeFrame','maintainedHistory_observerAttributeFrame').replace('{tree children intervals reverse graph : Nat}','{tree children intervals reverse graph address : Nat}').replace('heap tree','heap address')
s+=b
b=block('SourceDfsRestoreRun.lean','sourceDfsRestore_attributeFrame','sourceDfsRestore_dictionaryType')
b=b.replace('sourceDfsRestore_attributeFrame','sourceDfsRestore_observerAttributeFrame').replace('childTemporary intervalTemporary : Nat','childTemporary intervalTemporary address : Nat').replace('heap tree','heap address')
s+=b.replace('sourceOptionalLevelRestore_attributeFrame','sourceUfOptionalLevel_attributeFrame')
s+='''theorem sourceMaintainedHistory_observerAttributeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph address : Nat} {role : StorageRole}
    {entries : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.attributes entries order))
    (owned : before.owners address = some role) (separate : role ≠ privateFrameRole)
    (run : SourceMaintainedHistory tree children intervals reverse graph before after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | primitives head tail ih =>
    have frame := maintainedHistory_observerAttributeFrame typed head
    exact (ih (maintainedHistory_projection storage head) (frame.trans typed)
      (maintainedHistory_oldOwners storage head address role owned)).trans frame
  | privateFrameWrite frameOwned head tail ih =>
    obtain ⟨attrs,keys,frameTyped⟩ := stringKeyWrite_beforeType head
    have frame := stringKeyWrite_roleFrame frameTyped frameOwned head address role owned separate
    exact (ih (maintainedStorage_privateFrameWrite storage frameOwned head) (frame.trans typed) owned).trans frame
  | restore head tail ih =>
    have frame := sourceDfsRestore_observerAttributeFrame typed head
    exact (ih (sourceDfsRestore_maintained storage head) (frame.trans typed)
      (sourceDfsRestore_oldOwners storage head address role owned)).trans frame

'''
b=(f/'SourceDfsRetainedOwners.lean').read_text();b=b[b.index('theorem sourceCallerInsertionDfsRun_oldOwners'):b.index('\nend LNF.Reducible.DfsD3')]
b=b.replace('sourceCallerInsertionDfsRun_oldOwners','sourceCallerInsertionDfsRun_observerAttributeFrame').replace('{tree children intervals reverse graph pred : Nat}', '{tree children intervals reverse graph pred address : Nat} {role : StorageRole}\n    {entries : String → Option Value} {order : List String}')
b=b.replace('    (run : SourceCallerInsertionDfsRun','    (typed : before.heap address = some (.attributes entries order))\n    (owned : before.owners address = some role) (separate : role ≠ privateFrameRole)\n    (run : SourceCallerInsertionDfsRun')
b=b.replace('∀ address role, before.owners address = some role → after.owners address = some role','after.heap address = before.heap address')
b=b.replace('exact sourceMaintainedHistory_oldOwners initial','exact sourceMaintainedHistory_observerAttributeFrame initial typed owned separate')
s+=b+'\n\nend LNF.Reducible.DfsD3\n'
(f/'SourceDfsObserverAttributes.lean').write_text(s)
