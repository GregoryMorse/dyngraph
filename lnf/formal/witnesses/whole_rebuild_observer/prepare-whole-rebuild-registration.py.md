import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-init-memory-register.py').read_text()
s=s.replace("modules=['SourceUfInitGraphMemory']","modules=['SourceWholeRebuildObserver']")
closed='sourceWholeRebuild_observerAttributeFrame preserves the complete existing caller attribute object and its owner through actual whole DFS rebuild: setup allocations, fresh tree/clock seed, traversal history and return tuple allocation. Existing frame and maintained-history lemmas compose directly; no new runtime layer.'
domain='Ordinary BEFORE StorageLive, GraphCellRegistry, native attribute object typing and privateStorage token ownership, plus actual SourceWholeRebuildRun. All private tokens allowed, including zero. No AFTER frame/read/content/storage, unchanged after-state assumption, heap retagging or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfInitGraphPrefix_rebuildInputs: derive self.root read alongside graph memories/registries and liveness from actual initializer prefix; use literal root assignment and native attribute/allocation frames. Then bind actual root-list allocation, do_dfs observer frame and UF rebuild DFS result assignments, sweep, counters and chronological fixed-vertex history. Scratch/forest/DSU layout, other rejection paths and Jungle/clock/current node correspondence remain open. Recursive source binding pending preserved 256MiB failure; finite initializer leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace('uf_reject_bound_observations/CONTROLLER_AUDIT_BOUNDARY.json','uf_init_graph_memory/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/uf_init_graph_memory'","witnesses/whole_rebuild_observer'")
s=s.replace('lnf-uf-init-graph-memory-1.log','lnf-whole-rebuild-observer-1.log').replace('turn253','turn254').replace('exact initialized graph memories','whole rebuild observer frame')
s=s.replace('Acceptance met for complete whole rebuild observer frame.','Acceptance met for complete observer object and owner preservation through actual whole DFS rebuild.')
s=s.replace("'sourceWholeRebuild_observerAttributeFrame'","'sourceUfInitGraphPrefix_rebuildInputs'")
s=s.replace('Derive existing attribute observer frame through actual whole DFS rebuild using setup/seed/history; then compose UF rebuild/history','Derive actual initializer root read and rebuild inputs, then compose whole DFS observer frame with UF rebuild/history')
Path('/tmp/lnf-whole-rebuild-register.py').write_text(s)
