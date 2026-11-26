import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-sweep-inputs-register.py').read_text()
closed='sourceUfSweep_parentTypeSeed derives both actual initial loopParent/looptype dictionaries: exactly zero on the predecessor iteration keys plus vertex zero, absent elsewhere. It derives equality of both comprehension key domains through actual fresh allocation/native-write frames, handles zero already present and repeated iteration keys, and preserves maintained backend storage and predecessor registry.'
domain='Only BEFORE MaintainedBackendStorage, predecessor GraphCellRegistry and actual SourceUfSweepParentTypeSeedRun. Each comprehension reads its own actual current predecessor key order, allocates an empty dictionary and performs native ordered writes; then two actual zero overrides. No AFTER contents/frame/domain equality or SourceOuterMemory premise. NONHEADER=0 is source-bound. Order uniqueness/key completeness and physical iterator details are separate.'
residual='R01/D3/snapshot_binding partial. Next sourceUfSweep_disjointSetSeed: bind graph.DisjointSet(pred.keys()) and derive actual fresh lp/forest initialization from the SAME preserved predecessor key domain using existing makeSet/forest lemmas. Then bind sweep loop/results and rebuild counters. Compose initializer ownership and chronological fixed-vertex history, scratch/forest/DSU layout and other rejection paths. Jungle/clock/current semantic-node correspondence open. Recursive binding pending preserved 256MiB failure; finite seed leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace("modules=['SourceUfRebuildSweepInputs']","modules=['SourceUfSweepParentTypeSeed']").replace('len(roots)==2','len(roots)==1')
s=s.replace('uf_rebuild_predecessor/CONTROLLER_AUDIT_BOUNDARY.json','uf_rebuild_sweep_inputs/CONTROLLER_AUDIT_BOUNDARY.json').replace("witnesses/uf_rebuild_sweep_inputs'","witnesses/uf_sweep_parent_type_seed'")
s=s.replace('lnf-uf-rebuild-sweep-inputs-2.log','lnf-uf-sweep-parent-type-seed-2.log').replace('turn259','turn260').replace('actual UF sweep argument evaluation','actual UF sweep parent/type seed')
s=s.replace('two public roots. First attempt left native Option bind reductions; second finishes those definitional reductions with rfl. Failed source/log retained. Existing DFS field/storage/registry roots reused.','one public root. First attempt exposed an unused unconstrained declaration and unavailable convert tactic; second uses direct owner transport and explicit function equalities. Failed source/log retained. Existing actual native mutation/history frames reused.')
s=s.replace('Acceptance met for actual sweep argument readiness and exactness from SAME actual DFS run; sweep body remains open.','Acceptance met for actual parent/type seed contents, domain and retained storage/registry; DSU constructor and sweep loop remain open.')
s=s.replace('Two Lean roots registered','One Lean root registered').replace('two focused-pass','one focused-pass').replace("'registered_new_roots':2","'registered_new_roots':1")
s=s.replace("'sourceUfSweep_parentTypeSeed'","'sourceUfSweep_disjointSetSeed'").replace('Derive actual sweep loopParent/looptype seed dictionaries and zero overrides, then DSU/sweep history','Bind actual DisjointSet predecessor-key constructor, then sweep history/results')
Path('/tmp/lnf-uf-sweep-seed-register.py').write_text(s)
