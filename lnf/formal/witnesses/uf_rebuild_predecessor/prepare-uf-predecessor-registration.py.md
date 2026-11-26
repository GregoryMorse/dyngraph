import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-rebuild-storage-register.py').read_text()
closed='maintainedHistory_otherGraphRegistry transports an arbitrary graph registry through actual maintained backend history; sourceUfRebuild_predecessorRegistry transports the ordinary BEFORE predecessor registry through the actual first UF rebuild statement. Aliased graph dictionaries/shared set cells are allowed. Both roots use actual primitive/history induction, with no unchanged AFTER heap assumption.'
domain='Only BEFORE StorageLive, actual DFS successor GraphCellRegistry, predecessor GraphCellRegistry and actual SourceUfRebuildDfsRun. No self ownership, graph separation, AFTER storage/frame/read/ownership premise or SourceOuterMemory input. General history transport additionally takes its ordinary BEFORE maintained backend storage. Native allocation, role and type frames derive all intermediate registries.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_sweepInputs: compose passed DFS result/input field roots, backend storage and predecessor registry for the SAME run, then bind actual _full_uf_sweep argument reads and results. Compose initializer ownership and chronological fixed-vertex history; rebuild counters, scratch/forest/DSU layout and other rejection paths remain. Jungle/clock/current semantic-node correspondence open. Recursive source binding pending preserved 256MiB failure; finite rebuild leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace("modules=['SourceUfRebuildDfsStorage']","modules=['SourceUfRebuildPredecessor']").replace('len(roots)==1','len(roots)==2')
s=s.replace('uf_rebuild_dfs_result/CONTROLLER_AUDIT_BOUNDARY.json','uf_rebuild_dfs_storage/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/uf_rebuild_dfs_storage'","witnesses/uf_rebuild_predecessor'")
s=s.replace('lnf-uf-rebuild-dfs-storage-2.log','lnf-uf-rebuild-predecessor-1.log').replace('turn257','turn258').replace('actual DFS result backend storage','actual DFS predecessor registry transport')
s=s.replace('one public root. First attempt required unfolding StorageLive to transport unchanged owner function across the native assignment; second adds that reduction. Failed source/log retained. Existing native frames reused.','two public roots; first focused attempt passed. Existing native allocation, role, type and graph mutation frames reused.')
s=s.replace('Acceptance met for maintained backend/successor storage and caller ownership through actual first rebuild statement.','Acceptance met for arbitrary graph registry preservation through actual backend history and predecessor registry through actual first rebuild statement.')
s=s.replace('One Lean root registered','Two Lean roots registered').replace('one focused-pass','two focused-pass').replace('one focused-pass Lean roots','two focused-pass Lean roots').replace("'registered_new_roots':1","'registered_new_roots':2")
s=s.replace("'sourceUfRebuild_predecessorRegistry'","'sourceUfRebuild_sweepInputs'").replace('Transport predecessor registry through actual DFS first statement, then bind UF sweep/history','Compose derived first-statement fields and both graph registries, then bind actual UF sweep/history')
Path('/tmp/lnf-uf-predecessor-register.py').write_text(s)
