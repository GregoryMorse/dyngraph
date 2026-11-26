import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-hierarchy-register.py');s=p.read_text()
s=s.replace("modules=['SourceCallerHierarchyParentEntry','SourceCallerHierarchyNonTreeFields']", "modules=['SourceCallerHierarchyParentEntry','SourceCallerHierarchyNonTreeFields','SourceCallerHierarchyDeletionBinderFields']")
s=s.replace('assert len(roots)==5','assert len(roots)==6')
s=s.replace('Five roots derive','Six roots derive').replace('Five roots/versioned','Six roots/versioned').replace('Registered five hierarchy-derived','Registered six hierarchy-derived')
s=s.replace("'lnf-hierarchy-fields-1.log']", "'lnf-hierarchy-fields-1.log','lnf-hierarchy-binder-1.log']")
s=s.replace("'attempts_per_target':[1,1]", "'attempts_per_target':[1,1,1]").replace("'compiled_per_pass':[1,1]", "'compiled_per_pass':[1,1,1]")
s=s.replace('two changed modules','three changed modules').replace('Two passing build logs/SHA','Three passing build logs/SHA').replace('both build logs/SHA','all three build logs/SHA')
s=s.replace('using only BEFORE hierarchy memory and liveness.', 'using only BEFORE hierarchy memory and liveness. Both actual binder outcomes also preserve all tree/clock payloads, deriving skipped snapshot restoration and composing the actual LNF callback region frame.')
old='Next sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields: use the new hierarchy-only preparation/DFS frames, joint caller memory, callback region frame and skipped optional restore to preserve all tree/clock fields through either actual binder outcome; then compose paired graph removal and derived skipped cleanup.'
new='Next sourceRedSeqDeletionRun_hierarchyNonTree_fields: transport ordinary hierarchy through actual paired graph removal using the non-set frame, compose the new actual binder field frame with semantic surviving incidence to derive skipped cleanup, and conclude all tree/interval/reverse fields unchanged for the complete accepted non-tree deletion. Do not require SourceOuterMemory or AFTER cleanup/read premises.'
s=s.replace(old,new).replace("'next_lemma':'sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields'", "'next_lemma':'sourceRedSeqDeletionRun_hierarchyNonTree_fields'")
p.write_text(s)
