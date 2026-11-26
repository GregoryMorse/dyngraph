import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
old=(p/'SourceRedSeqDeletionNonTreeFields.lean').read_text()
g=(p/'SourceDfsLoopTreeTransport.lean').read_text()
a=g.index('theorem graphHierarchy_afterOwnedTreeFrame');b=g.index('  obtain ⟨parents, parentOrder',a)
h=g[a:b]
h=h.replace('graphHierarchy_afterOwnedTreeFrame','hierarchyMemory_afterOwnedTreeFrame').replace('{parentAddress : Nat} {root : N}', '{parentAddress : Nat}').replace('GraphHierarchy before layout parentAddress root tree','HierarchyMemory before layout parentAddress tree').replace('GraphHierarchy after layout parentAddress root tree','HierarchyMemory after layout parentAddress tree').replace('memory.hierarchy.children','memory.children').replace('memory.hierarchy.parentOwner','memory.parentOwner')
h+='''  exact ⟨afterChildren,(ownedTreeFrame_attribute frame children.treeOwned "pred").trans memory.parentField,
    fun node => by simpa only [readSubscript,parentFrame.1] using memory.parentReads node,
    parentFrame.2.trans memory.parentOwner⟩

'''
a=old.index('private theorem edge_clockFrame');b=old.index('theorem sourceDeletionWhole_currentNonTree_fields')
edge=old[a:b]
a=old.index('private theorem graphFrame_retained');b=old.index('theorem sourceRedSeqDeletionRun_currentNonTree_fields',a)
retained=old[a:b]
existing=(p/'SourceRedSeqDeletionNonTreeCleanup.lean').read_text()
a=existing.index('theorem sourceRedSeqDeletionBinderRun_nonTree_graphFrame');b=existing.index('/-- Complete returned-true caller',a)
binder=existing[a:b]
binder=binder.replace('sourceRedSeqDeletionBinderRun_nonTree_graphFrame','sourceRedSeqDeletionBinderRun_hierarchyNonTree_result')
a=binder.index('    {root source target');b=binder.index('    (callerMemory',a)
binder=binder[:a]+'''    {source target : N} {before after : OwnedHeap} {parentAddress : Nat}
    {tree : HybridTree N} {outcome : SourceLnfDeletionOutcome}
'''+binder[b:]
a=binder.index('    (memory : SourceOuterMemory');b=binder.index('    (nonTree',a)
binder=binder[:a]+'''    (memory : HierarchyMemory before layout.children parentAddress tree)
'''+binder[b:]
binder=binder.replace(' : GraphPayloadFrame before after := by', ''' :
    SourceJointCallerMemory after caller ∧ GraphPayloadFrame before after ∧
      OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after := by
  have protected := sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields callerMemory
    treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory nonTree run''')
binder=binder.replace('memory.hierarchy.hierarchy.children.fieldRead','memory.children.fieldRead').replace('sourceCallerDeletionPrepareRun_currentNonTree','sourceCallerDeletionPrepareRun_hierarchyNonTree')
binder=binder.replace('    exact graphPayloadFrame_trans probed.2.2.1 (sourceLnfDeletionFrame_graph result.2.2)', '''    exact ⟨sourceJointCallerMemory_deletion probed.1 callback,
      graphPayloadFrame_trans probed.2.2.1 (sourceLnfDeletionFrame_graph result.2.2),protected⟩''')
a=old.index('theorem sourceRedSeqDeletionRun_currentNonTree_fields');b=old.index('\n\nend LNF',a)
main=old[a:b].replace('sourceRedSeqDeletionRun_currentNonTree_fields','sourceRedSeqDeletionRun_hierarchyNonTree_fields')
main=main.replace('    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}','    {tree : HybridTree (Option V)} {parentAddress : Nat}')
a=main.index('    (memory : SourceOuterMemory');b=main.index('    (parents',a)
main=main[:a]+'''    (memory : HierarchyMemory before layout.children parentAddress tree)
    (reads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
'''+main[b:]
main=main.replace('    OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after ∧','''    SourceJointCallerMemory after caller ∧
    HierarchyMemory after layout.children parentAddress tree ∧
    (∃ current : Option V → List (Option V),
      GraphInputReads after.heap (loopGraphLayout layout) none current ∧
      ∀ a b, some b ∈ current (some a) ↔
        (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)) ∧
    OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after ∧''')
a=main.index('  have reads :');b=main.index('  have retained :=',a)
main=main[:a]+main[b:]
a=main.index('    obtain ⟨current,deletedMemory');b=main.index('    have deletedRetained',a)
main=main[:a]+'''    have prefixTree := sourceCallerEdgeRun_ownedTreeFrame callerMemory.storage remove
    have deletedMemory := hierarchyMemory_afterOwnedTreeFrame memory prefixTree
    have deletedCaller := sourceJointCallerMemory_edge callerMemory remove
    have bound := sourceRedSeqDeletionBinderRun_hierarchyNonTree_result deletedCaller treeAddress
      childrenAddress intervalAddress reverseAddress graphAddress deletedMemory nonTree binder
'''+main[b:]
main=main.replace('deletedRetained frame','deletedRetained bound.2.1').replace('bound.2 boundRetained','bound.1 boundRetained')
main=main.replace('    have prefixTree := sourceCallerEdgeRun_ownedTreeFrame callerMemory.storage remove\n    have prefixClock', '    have prefixClock')
a=main.index('    have suffix :=');b=main.index('    refine ⟨trees,clocks',a)
main=main[:a]+'''    have trees := nodeClock_ownedTreeFrame_trans prefixTree bound.2.2.1
    have clocks := storedRegionFrame_trans prefixClock bound.2.2.2
    obtain ⟨current,currentReads,members⟩ := sourceCallerEdgeRun_semanticGraphInputReads
      callerMemory domain graphAddress reads remove
    have registry : GraphCellRegistry _ (loopGraphLayout layout).dictionary := by
      simpa only [loopGraphLayout,graphAddress] using deletedCaller.storage.successors
    have finalReads := graphInputReads_graphPayloadFrame registry currentReads bound.2.1
'''+main[b:]
main=main.replace('    refine ⟨trees,clocks,?_,?_⟩', '''    refine ⟨bound.1,hierarchyMemory_afterOwnedTreeFrame memory trees,
      ⟨current,finalReads,by simpa using members⟩,trees,clocks,?_,?_⟩''')
main=main.replace('memory.hierarchy.hierarchy.children.treeOwned','memory.children.treeOwned')
(p/'SourceCallerHierarchyDeletionCallerFields.lean').write_text('''import LNF.Reducible.SourceCallerHierarchyDeletionBinderFields

/-! Complete accepted non-tree caller deletion preserves represented tree/clock
fields, deriving skipped cleanup from surviving incidence. BEFORE hierarchy and
semantic rooted Configuration remain explicit; no SourceOuterMemory or AFTER oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

'''+h+edge+retained+binder+main+'\n\nend LNF.Reducible.DfsD3\n')
