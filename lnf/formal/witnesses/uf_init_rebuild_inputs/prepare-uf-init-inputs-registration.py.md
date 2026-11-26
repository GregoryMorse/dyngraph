import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-whole-rebuild-register.py').read_text().replace("modules=['SourceWholeRebuildObserver']","modules=['SourceUfInitRebuildInputs']").replace('len(roots)==1','len(roots)==2')
closed='sourceUfInitGraphPrefix_rebuildInputs derives the actual initializer root read, both exact graph memories/registries, liveness and graph/counter fields. sourceUfInitGraphPrefix_dfsObserver composes actual singleton root-list allocation and whole DFS rebuild, preserving the caller object/owner and root/succ/pred reads; ownership is derived through initializer actions from BEFORE ownership.'
domain='BEFORE StorageLive plus actual initializer prefix; second root additionally BEFORE self private ownership, actual singleton root-list allocation and actual SourceWholeRebuildRun. All private tokens allowed. No original root/graph read, initialized ownership, AFTER frame/read/storage, retagging or SourceOuterMemory premise. DFS result field assignment and UF sweep remain outside this endpoint.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_dfsResultFields: bind actual dfs.do_dfs tuple result unpack and three self attribute assignments using existing SourceUfInsertionRestorePrefixRun native unpack/write lemmas, preserving root/succ/pred inputs. Then bind actual _full_uf_sweep and rebuild counters, chronological fixed-vertex histories, scratch/forest/DSU layout and other rejection paths. Jungle/clock/current semantic-node correspondence remains open. Recursive source binding pending preserved 256MiB failure; unchanged finite initializer leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace('uf_init_graph_memory/CONTROLLER_AUDIT_BOUNDARY.json','whole_rebuild_observer/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/whole_rebuild_observer'","witnesses/uf_init_rebuild_inputs'")
s=s.replace('lnf-whole-rebuild-observer-1.log','lnf-uf-init-rebuild-inputs-2.log').replace('turn254','turn255').replace('whole rebuild observer frame','initializer rebuild inputs and DFS observer')
s=s.replace('one public root','two public roots').replace('One Lean root','Two Lean roots').replace('one focused-pass','two focused-pass').replace("'registered_new_roots':1","'registered_new_roots':2")
s=s.replace('First focused attempt passed. Existing native allocation and attribute frames reused.','First attempt failed on reserved binder prefix; second renamed it and additionally derives observer ownership from BEFORE through initializer actions. Failed source/log retained. Existing native frames reused.')
s=s.replace('Acceptance met for complete observer object and owner preservation through actual whole DFS rebuild.','Acceptance met for actual initializer root/graph inputs and their preservation through root-list allocation and whole DFS rebuild.')
s=s.replace("'sourceUfInitGraphPrefix_rebuildInputs'","'sourceUfRebuild_dfsResultFields'")
s=s.replace('Derive actual initializer root read and rebuild inputs, then compose whole DFS observer frame with UF rebuild/history','Bind actual DFS return tuple/unpack and caller DFS result field assignments, then UF sweep/history')
Path('/tmp/lnf-uf-init-inputs-register.py').write_text(s)
