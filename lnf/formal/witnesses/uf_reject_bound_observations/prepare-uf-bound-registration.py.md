from pathlib import Path
s=Path('/tmp/lnf-uf-actual-register.py').read_text().replace("modules=['SourceUfRejectActualReceivers','SourceUfCandidateDfsArguments']","modules=['SourceUfRejectBoundObservations','SourceUfInitGraphPrefix']")
closed='sourceUfReject_dryEscape_boundObservations composes complete graph/DFS/loop/UF snapshot, original count+1 and configured completion with actual candidate DFS arguments and shared native receiver execution. sourceUfInitGraphPrefix_graphReceiverReads derives succ/pred pointer reads and rejected_ops=0 from literal UF __init__ prefix assignments and graph allocations, ending BEFORE _rebuild().'
domain='Bound observation root: prior whole original storage/payload/role/forest domain plus BEFORE self.succ/self.pred reads, integer counter, token != 0 and actual fixed-vertex normal ESCAPE phases. Initializer prefix root: actual root/factor writes, successor/predecessor literal allocations and pointer writes, chained zero counter writes; no original graph pointer or AFTER frame premise. No SourceOuterMemory.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_graphReceiverFrame: carry initialized succ/pred reads through actual _rebuild source steps, then legal fixed-vertex edge history; reuse initial prefix rather than assume constructor outputs. Full rebuild needs DFS/sweep/container and counter/size steps, without desired AFTER frames. Scratch/forest/DSU layout, other rejection paths and Jungle/clock/current node correspondence remain open. Recursive source binding pending preserved 256MiB failure; finite initializer leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace('uf_reject_graph_receivers/CONTROLLER_AUDIT_BOUNDARY.json','uf_reject_actual_receivers/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/uf_reject_actual_receivers'","witnesses/uf_reject_bound_observations'")
s=s.replace("['lnf-uf-actual-receivers-1.log','lnf-uf-dfs-arguments-1.log']","['lnf-uf-bound-observations-1.log','lnf-uf-init-graph-prefix-1.log']")
s=s.replace('turn251','turn252').replace('shared receiver execution and actual DFS arguments','bound observations and initial graph receiver origin').replace("'sourceUfReject_dryEscape_boundObservations'","'sourceUfRebuild_graphReceiverFrame'")
s=s.replace('shared actual receiver execution and capture-derived DFS arguments','complete bound observations and initial graph receiver origin').replace('Compose complete snapshot/count/completion observations with shared receiver execution and actual candidate DFS arguments','Carry initialized graph receivers through actual rebuild, then chronological legal edge history')
Path('/tmp/lnf-uf-bound-register.py').write_text(s)
