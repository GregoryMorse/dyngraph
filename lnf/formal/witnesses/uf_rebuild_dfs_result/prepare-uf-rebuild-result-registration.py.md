import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-init-inputs-register.py').read_text().replace("modules=['SourceUfInitRebuildInputs']","modules=['SourceUfRebuildDfsResult']")
closed='sourceUfRebuild_dfsResultFields derives the three exact caller DFS result fields from the actual DFS return allocation witness, native triple unpack and ordered assignments. sourceUfRebuild_dfsInputFields preserves root/succ/pred reads through the same actual root-list/DFS/assignment run, using BEFORE liveness, registry and private ownership. New finite binding checks the original/prepared first _rebuild statement and marks its sweep/counter suffix open.'
domain='Result fields require only actual SourceUfRebuildDfsRun, with root/list/graph argument evaluation, actual setup/seed/while/return allocation, native triple unpack and writes. Input preservation adds only BEFORE StorageLive, GraphCellRegistry and self private ownership (any token). No arbitrary AFTER tuple, desired read/frame/storage, heap retagging or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_dfsStorage: derive maintained backend storage and graph registries through the same result assignments from native ownership/type separation, then bind actual _full_uf_sweep inputs/results. Compose actual initializer ownership and legal fixed-vertex history; finish rebuild counters, scratch/forest/DSU layout and other rejection paths. Jungle/clock/current semantic-node correspondence remains open. Recursive source binding pending preserved 256MiB failure; finite rebuild leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace('whole_rebuild_observer/CONTROLLER_AUDIT_BOUNDARY.json','uf_init_rebuild_inputs/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/uf_init_rebuild_inputs'","witnesses/uf_rebuild_dfs_result'")
s=s.replace('lnf-uf-init-rebuild-inputs-2.log','lnf-uf-rebuild-dfs-result-2.log').replace('turn255','turn256').replace('initializer rebuild inputs and DFS observer','actual DFS return and caller result fields')
s=s.replace('First attempt failed on reserved binder prefix; second renamed it and additionally derives observer ownership from BEFORE through initializer actions. Failed source/log retained. Existing native frames reused.','First attempt exposed inaccessible constructor variables and untyped heap holes; second explicitly names actual constructor states/values. Failed source/log retained. Existing native frames reused.')
s=s.replace('Acceptance met for actual initializer root/graph inputs and their preservation through root-list allocation and whole DFS rebuild.','Acceptance met for exact DFS result fields and preserved caller input reads through actual first rebuild statement.')
s=s.replace("'sourceUfRebuild_dfsResultFields'","'sourceUfRebuild_dfsStorage'")
s=s.replace('Bind actual DFS return tuple/unpack and caller DFS result field assignments, then UF sweep/history','Derive native backend/graph storage through DFS result assignments, then bind UF sweep/history')
Path('/tmp/lnf-uf-rebuild-result-register.py').write_text(s)
