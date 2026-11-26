import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceTreeNodeAddData.lean').read_text().split('theorem sourceTreeAddNode_data',1)[1].split('\nend LNF.',1)[0]
s='theorem sourceCallerTreeAddNode_data'+s
s=s.replace('reverse graph cell parents','reverse cell parents').replace('MaintainedBackendStorage before tree children intervals reverse graph','BackendStorageCore before tree children intervals reverse').replace('storage.core','storage').replace('childStorage.core','childStorage').replace('parentStorage.core','parentStorage')
s=s.replace('  have treeFrame := maintainedHistory_attributeFrame typedTree (sourceTreeAddNode_history storage run)\n','')
s=s.replace('maintainedStorage_childStore storage childRun','backendCore_childStore storage childRun')
s=s.replace('maintainedStorage_otherWrite childStorage (parentCurrent.trans parentTyped) parentOwnerCurrent MaintainedAuxiliaryRole.parent parentAssign', '''backendCore_otherDictionary childStorage (parentCurrent.trans parentTyped) parentOwnerCurrent
      (by simp) (by intro key; simp) (by simp)
      (by simpa [dictionaryWrite,parentCurrent.trans parentTyped] using parentAssign.symm)''')
s=s.replace('    exact ⟨finalChild,', '''    have treeAtParent : parentHeap tree = before.heap tree :=
      (dictionaryWrite_attributes _ _ _ _ _ _ _ parentAssign).trans
        ((dictionaryWrite_attributes _ _ _ _ _ _ _ childAssign).trans (allocation _ _ typedTree))
    have treeFrame : afterHeap tree = before.heap tree :=
      (arrayMutation_attributes _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _
        (treeAtParent.trans typedTree)).trans treeAtParent
    exact ⟨finalChild,''')
# use known dictionaryWrite_attribute proof? check actual name below
header='''import LNF.Reducible.SourceDfsNodeTreeData
import LNF.Reducible.SourceCallerRootDfsCore

/-! Graph-independent payload prerequisites for actual init_dfs_with_root,
which executes before either caller graph dictionary exists. Ordinary core
ownership and BEFORE payloads suffice; no dummy graph or AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
helpers='''
theorem sourceCallerVirtualTreeAddEdge_core {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse : Nat} {root node : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) :
    BackendStorageCore ⟨after,before.owners⟩ tree children intervals reverse := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address,reference,owned⟩ := core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact backendCore_array core (arrayAppend_mutation _ _ _ _ append)
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)

'''
# core frame copies
for file,name,new in [('SourceNodeClockTreeFrames.lean','nodeClock_virtualAdd_nonrootFrame','sourceCallerVirtualTreeAddEdge_nonrootFrame'),('SourceNodeClockTreeFrames.lean','nodeClock_reverseWrite_treeFrame','sourceCallerReverseWrite_treeFrame')]:
 t=(p/file).read_text().split('theorem '+name,1)[1].split('\ntheorem ',1)[0]
 t=t.split('\nend LNF.',1)[0]
 t=('theorem '+new+t).replace('reverse graph : Nat','reverse : Nat').replace('MaintainedBackendStorage before tree children intervals reverse graph','BackendStorageCore before tree children intervals reverse').replace('storage.core','storage')
 helpers+=t+'\n'
# full DFS tree data copy
full=(p/'SourceDfsNodeTreeData.lean').read_text().split('theorem sourceAddNodeDfs_treeData',1)[1].split('\ntheorem sourceRemoveNodeDfs_treeData',1)[0]
full='theorem sourceCallerAddNodeDfs_treeData'+full
full=full.replace('reverse graph cell','reverse cell').replace('MaintainedBackendStorage before tree children intervals reverse graph','BackendStorageCore before tree children intervals reverse')
full=full.replace('sourceTreeAddNode_data','sourceCallerTreeAddNode_data').replace('sourceTreeAddNode_maintained storage treeNode','(sourceCallerTreeAddNode_coreFrame storage treeNode).1').replace('sourceTreeAddEdge_maintained nodeStorage edge','sourceCallerVirtualTreeAddEdge_core nodeStorage edge')
full=full.replace('nodeClock_virtualAdd_nonrootFrame','sourceCallerVirtualTreeAddEdge_nonrootFrame').replace('nodeClock_reverseWrite_treeFrame','sourceCallerReverseWrite_treeFrame').replace('maintainedStorage_intervalStore','backendCore_intervalStore').replace('maintainedStorage_array','backendCore_array')
full=full.replace('maintainedHistory_projection interStorage (sourceReverseWrite_history interStorage first)','(sourceCallerReverseWrite_coreFrame interStorage first).1').replace('maintainedHistory_projection firstStorage (sourceReverseWrite_history firstStorage second)','(sourceCallerReverseWrite_coreFrame firstStorage second).1')
full=full.replace('.core.', '.')
(p/'SourceCallerRootRegistrationData.lean').write_text(header+s+'\n'+helpers+'\n'+full+'\nend LNF.Reducible.DfsD3\n')
