import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
header='''import LNF.Reducible.SourceCallerRootRegistrationData
import LNF.Reducible.SourceNodeClockAddData

/-! Exact clock payloads during root registration before caller graph creation.
Only ordinary graph-independent core ownership and BEFORE contents are inputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
s=(p/'SourceTreeNodeClockPayloadFrames.lean').read_text().split('theorem sourceTreeAddNode_clockPayloadFrame',1)[1].split('theorem sourceTreeRemoveNode_clockPayloadFrame',1)[0]
s='theorem sourceTreeAddNode_clockPayloadFrame'+s
s=s.replace('sourceTreeAddNode_clockPayloadFrame','sourceCallerTreeAddNode_clockPayloadFrame').replace('sourceVirtualTreeAddEdge_clockPayloadFrame','sourceCallerVirtualTreeAddEdge_clockPayloadFrame')
s=s.replace('reverse graph cell','reverse cell').replace('reverse graph :','reverse :').replace('MaintainedBackendStorage before tree children intervals reverse graph','BackendStorageCore before tree children intervals reverse')
s=s.replace('.core.','.').replace('maintainedStorage_childStore','backendCore_childStore')
s=s.replace('maintainedStorage_otherWrite childStorage typed parentOwner MaintainedAuxiliaryRole.parent parentAssign','''backendCore_otherDictionary childStorage typed parentOwner
      (by simp) (by intro key; simp) (by simp)
      (by simpa [dictionaryWrite,typed] using parentAssign.symm)''')
full=(p/'SourceNodeClockAddData.lean').read_text().split('theorem sourceAddNodeDfs_clockData',1)[1].split('\nend LNF.',1)[0]
full='theorem sourceCallerAddNodeDfs_clockData'+full
full=full.replace('reverse graph childCell','reverse childCell').replace('MaintainedBackendStorage before tree children intervals reverse graph','BackendStorageCore before tree children intervals reverse')
full=full.replace('    have nodeHistory := sourceTreeAddNode_history storage treeNode\n','')
full=full.replace('sourceTreeAddNode_maintained storage treeNode','(sourceCallerTreeAddNode_coreFrame storage treeNode).1').replace('sourceTreeAddNode_clockPayloadFrame','sourceCallerTreeAddNode_clockPayloadFrame').replace('sourceVirtualTreeAddEdge_clockPayloadFrame','sourceCallerVirtualTreeAddEdge_clockPayloadFrame')
full=full.replace('    have treePrefix := maintainedBackendHistory_trans nodeHistory (sourceTreeAddEdge_history nodeStorage edge)\n    have edgeTree : edgeHeap tree = before.heap tree := maintainedHistory_attributeFrame treeTyped treePrefix', '''    have nodeData := sourceCallerAddNodeDfs_treeData
    have edgeTree : edgeHeap tree = before.heap tree := by
      have nodeFrame : nodeAdded.heap tree = before.heap tree := by
        obtain ⟨parents,parentRead,parentTyped⟩ := dictionaryRead_placeholder
        exact False.elim parentRead
      exact nodeFrame''')
# derive tree attr frame directly using source tree node run attribute (no graph needed)
start=full.index('    have nodeData :=')
end=full.index('    have prefixFrame :=',start)
full=full[:start]+'''    have nodeTree : nodeAdded.heap tree = before.heap tree := by
      cases treeNode with
      | add allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
        have allocatedTree := (allocateOwned_existingObjects allocate _ _ treeTyped).trans treeTyped
        have firstTree := sourceCallerDictionaryWrite_attributes allocatedTree childAssign
        have secondTree := sourceCallerDictionaryWrite_attributes (firstTree.trans allocatedTree) parentAssign
        exact (arrayMutation_attributes _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _
          (secondTree.trans (firstTree.trans allocatedTree))).trans
            (secondTree.trans (firstTree.trans (allocateOwned_existingObjects allocate _ _ treeTyped)))
    have edgeFrame := sourceCallerVirtualTreeAddEdge_nonrootFrame nodeStorage edge
    have edgeTree : edgeHeap tree = before.heap tree :=
      (edgeFrame tree .treeAttributes nodeStorage.fields.owned (by simp [StorageRole.isTree])).1.trans nodeTree
'''+full[end:]
full=full.replace('maintainedStorage_intervalStore (sourceTreeAddEdge_maintained nodeStorage edge) interval','backendCore_intervalStore (sourceCallerVirtualTreeAddEdge_core nodeStorage edge) interval')
start=full.index('    have secondStorage :=')
end=full.index('    have augmentedEqual :',start)
full=full[:start]+'''    have firstStorage := (sourceCallerReverseWrite_coreFrame intervalStorage first).1
    have secondStorage := (sourceCallerReverseWrite_coreFrame firstStorage second).1
    have intervalTree := nodeClock_intervalStore_treeFrame
      (sourceCallerVirtualTreeAddEdge_core nodeStorage edge).live
      (by exact intervalOwned) interval
    have firstTree := sourceCallerReverseWrite_treeFrame intervalStorage first
    have secondTree := sourceCallerReverseWrite_treeFrame firstStorage second
    have edgeCore := sourceCallerVirtualTreeAddEdge_core nodeStorage edge
    have augmentedTree : secondReverse tree = before.heap tree :=
      (secondTree tree .treeAttributes firstStorage.fields.owned rfl).1.trans
        ((firstTree tree .treeAttributes intervalStorage.fields.owned rfl).1.trans
          ((intervalTree tree .treeAttributes edgeCore.fields.owned rfl).1.trans edgeTree))
'''+full[end:]
# intervalOwned from BEFORE has old owners: node allocations may owner change; derive edgeowned instead
full=full.replace('''    have intervalTree := nodeClock_intervalStore_treeFrame
      (sourceCallerVirtualTreeAddEdge_core nodeStorage edge).live
      (by exact intervalOwned) interval''','''    have edgeCore := sourceCallerVirtualTreeAddEdge_core nodeStorage edge
    obtain ⟨edgeClock⟩ := edgeCore.clock
    have edgeIntervalOwned : nodeAdded.owners intervals = some .intervalDictionary := by
      have same : intervals = edgeClock.intervalAddress := Value.reference.inj edgeClock.intervalReference
      simpa [same] using edgeClock.intervalOwned
    have intervalTree := nodeClock_intervalStore_treeFrame edgeCore.live edgeIntervalOwned interval''')
full=full.replace('    have edgeCore := sourceCallerVirtualTreeAddEdge_core nodeStorage edge\n    have augmentedTree', '    have augmentedTree')
full=full.replace('.core.','.')
(p/'SourceCallerRootClockData.lean').write_text(header+s+'\n'+full+'\nend LNF.Reducible.DfsD3\n')
# export the actual generic native attributes helper for composition
q=p/'SourceCallerRootRegistrationData.lean'
t=q.read_text().replace('private theorem dictionaryWrite_attributes','theorem sourceCallerDictionaryWrite_attributes').replace('dictionaryWrite_attributes (','sourceCallerDictionaryWrite_attributes (')
q.write_text(t)
