import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-return-register.py').read_text()
s=s.replace('SourceUfSweepReturn','SourceUfRebuildSweepResult').replace('uf_sweep_return','uf_rebuild_sweep').replace('turn267','turn268').replace('lnf-uf-sweep-return-1.log','lnf-uf-rebuild-sweep-1.log')
closed='sourceUfRebuild_sweepResultFields derives exact lp/loopParent/looptype receiver refs from actual evaluated call, SAME normal sweep return, native tuple unpack and ordered assignments. sourceUfRebuild_sweepStorage proves caller storage/private receiver ownership preserved. sourceUfRebuild_dfsSweepStorage immediately composes actual DFS first statement and sweep second statement from ordinary BEFORE live graph registries/private caller ownership/pred field.'
domain='Actual current-heap argument evaluation and complete successful sweep supply return tuple, locals and native receiver writes; exact fields require actual run alone. Storage uses ordinary BEFORE CallerGraphStorage/private receiver ownership. Chronological DFS/sweep root derives that storage from BEFORE live succ/pred registries/private owner/pred read and SAME actual runs. No desired AFTER state/reads/frame/ownership/domain or SourceOuterMemory; no semantic LNF-correctness/totality conclusion.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_counterSuffixStorage: bind actual Counter(looptype.values()), loopcounts get/default/list allocation, work=0, last_size=max(1,len(succ)+sum(len(s) for s in succ.values())) and rebuilds+=1; preserve derived DFS/graph fields/storage through actual suffix, then compose initializer/rebuild caller. Chronological fixed-vertex histories, other rejection paths, current jungle/clock/semantic-node correspondence and semantic loop correctness remain. Recursive source gate pending preserved256MiB failure; finite leaf cannot discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace("f/'witnesses/uf_sweep_outer/CONTROLLER_AUDIT_BOUNDARY.json'","f/'witnesses/uf_sweep_return/CONTROLLER_AUDIT_BOUNDARY.json'")
a=s.index("'notes':");b=s.index(",'whole_scopes_closed'",a)
s=s[:a]+"'notes':"+repr('One focused changed target passed first attempt: 1 compiled/532 exact cache hits. Actual sweep return/unpack/receiver writes, exact field derivation and caller-storage preservation, immediately composed with actual DFS first statement. Prior native assignment role/type frame tactics reused. No source/checker/resource changes or whole row promotion; recursive gate pending preserved256MiB failure.')+s[b:]
s=s.replace('actual UF normal return tuple/caller storage','actual UF rebuild sweep result assignments/storage')
s=s.replace('Acceptance met for actual normal return tuple/private closure/caller storage; rebuild receiver assignments remain open.','Acceptance met for actual sweep result assignments/storage and chronological DFS/sweep composition; counter suffix remains open.')
s=s.replace("'next_lemma':'sourceUfRebuild_sweepResultFields'","'next_lemma':'sourceUfRebuild_counterSuffixStorage'")
s=s.replace("'acceptance':'Bind actual UF rebuild sweep-result assignments, then counters'","'acceptance':'Bind actual rebuild counter suffix and compose complete normal rebuild'")
Path('/tmp/lnf-uf-rebuild-sweep-register.py').write_text(s)
