import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceCallerRetainedMixedHistory.lean');s=p.read_text()
s=s.replace('List.mem_filter,bne_iff_ne,Prod.mk.injEq','List.mem_filter,bne_iff_ne')
s=s.replace('(fun h => h equal.1) (fun h => h equal.2)', '(fun h => h (congrArg Prod.fst equal)) (fun h => h (congrArg Prod.snd equal))')
s=s.replace('separate ⟨same,equal⟩','separate (Prod.ext same equal)')
start=s.index('inductive SourceRetainedMixedCalls');end=s.index('theorem sourceRedSeqDeletionRun_retainedNonTree_snapshotGraphReads',start)
a=s[start:end].replace('(tree : HybridTree (Option V))', '(parent : Option V → Option (Option V))').replace('caller root tree','caller root parent').replace('tree.parent (some target)','parent (some target)')
s=s[:start]+a+s[end:]
s=s.replace('SourceRetainedMixedCalls graph.label caller root tree edges','SourceRetainedMixedCalls graph.label caller root tree.parent edges').replace('SourceRetainedMixedCalls layout.children.label caller root tree edges','SourceRetainedMixedCalls layout.children.label caller root tree.parent edges')
p.write_text(s)
