import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceRedSeqDeletionNonTreeFields.lean').read_text()
a=s.index('private theorem deletionFrame_treeClock');b=s.index('private theorem edge_clockFrame')
helper=s[a:b]
a=s.index('theorem sourceRedSeqDeletionBinderRun_nonTree_fields');b=s.index('private theorem graphFrame_retained',a)
t=s[a:b]
a=t.index('    {root source target');b=t.index('    (callerMemory',a)
t=t[:a]+'''    {source target : N} {before after : OwnedHeap} {parentAddress : Nat}
    {tree : HybridTree N} {outcome : SourceLnfDeletionOutcome}
'''+t[b:]
a=t.index('    (memory : SourceOuterMemory');b=t.index('    (nonTree',a)
t=t[:a]+'''    (memory : HierarchyMemory before layout.children parentAddress tree)
'''+t[b:]
t=t.replace('sourceRedSeqDeletionBinderRun_nonTree_fields','sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields')
t=t.replace('memory.hierarchy.hierarchy.children.fieldRead','memory.children.fieldRead')
t=t.replace('sourceCallerDeletionPrepareRun_currentNonTree','sourceCallerDeletionPrepareRun_hierarchyNonTree')
t=t.replace('sourceDeletionWhole_currentNonTree_fields memory','sourceDeletionWhole_hierarchyNonTree_fields callerMemory.storage.core.live memory')
t=t.replace('first.1 second.1','first.2.1 second.1').replace('first.2 second.2','first.2.2 second.2')
(p/'SourceCallerHierarchyDeletionBinderFields.lean').write_text('''import LNF.Reducible.SourceCallerHierarchyNonTreeFields

/-! Actual binder outcomes preserve tree/clock payloads from ordinary BEFORE
hierarchy memory. Optional snapshot restore is derived skipped, not assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+helper+t+'\nend LNF.Reducible.DfsD3\n')
