import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-rebuild-result-register.py').read_text().replace("modules=['SourceUfRebuildDfsResult']","modules=['SourceUfRebuildDfsStorage']").replace('len(roots)==2','len(roots)==1')
closed='sourceUfRebuild_dfsStorage derives maintained backend storage, including tree field registry, child-cell registry, timestamp storage, successor graph registry and liveness, through the actual first UF rebuild statement, plus retained self private ownership. Native private-role separation protects backend fields; dictionary/set type separation protects graph registry without token exclusions.'
domain='Only BEFORE StorageLive, GraphCellRegistry for the actual DFS successor graph, self private ownership (any token) and actual SourceUfRebuildDfsRun. Seed/traversal/return allocations derive backend storage; actual three result writes preserve it. No AFTER storage/frame/read/ownership premise, heap retagging or SourceOuterMemory input. Predecessor registry transport is still open.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_predecessorRegistry: transport an ordinary BEFORE predecessor GraphCellRegistry through actual root-list/setup/seed/DFS/return/result writes, using native dictionary/set and owned-role mutation lemmas; then bind all actual _full_uf_sweep inputs/results. Compose initializer ownership and chronological fixed-vertex history; rebuild counters, scratch/forest/DSU layout and other rejection paths remain. Jungle/clock/current semantic-node correspondence open. Recursive source binding pending preserved 256MiB failure; finite rebuild leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace('uf_init_rebuild_inputs/CONTROLLER_AUDIT_BOUNDARY.json','uf_rebuild_dfs_result/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/uf_rebuild_dfs_result'","witnesses/uf_rebuild_dfs_storage'")
s=s.replace('lnf-uf-rebuild-dfs-result-2.log','lnf-uf-rebuild-dfs-storage-2.log').replace('turn256','turn257').replace('actual DFS return and caller result fields','actual DFS result backend storage')
s=s.replace('two public roots','one public root').replace('Two Lean roots','One Lean root').replace('two focused-pass','one focused-pass').replace("'registered_new_roots':2","'registered_new_roots':1")
s=s.replace('First attempt exposed inaccessible constructor variables and untyped heap holes; second explicitly names actual constructor states/values. Failed source/log retained. Existing native frames reused.','First attempt required unfolding StorageLive to transport unchanged owner function across the native assignment; second adds that reduction. Failed source/log retained. Existing native frames reused.')
s=s.replace('Acceptance met for exact DFS result fields and preserved caller input reads through actual first rebuild statement.','Acceptance met for maintained backend/successor storage and caller ownership through actual first rebuild statement.')
s=s.replace("'sourceUfRebuild_dfsStorage'","'sourceUfRebuild_predecessorRegistry'")
s=s.replace('Derive native backend/graph storage through DFS result assignments, then bind UF sweep/history','Transport predecessor registry through actual DFS first statement, then bind UF sweep/history')
Path('/tmp/lnf-uf-rebuild-storage-register.py').write_text(s)
