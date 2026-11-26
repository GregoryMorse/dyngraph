import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-outer-register.py').read_text()
s=s.replace('SourceUfSweepOuter','SourceUfSweepReturn').replace('uf_sweep_outer','uf_sweep_return').replace('turn266','turn267').replace('lnf-uf-sweep-outer-1.log','lnf-uf-sweep-return-1.log')
s=s.replace('assert len(roots)==2','assert len(roots)==3')
closed='sourceUfSweep_returnMemory composes actual successful traversal and actual lp/loopParent/looptype tuple allocation, deriving private memory and original parents/types/lp/forest/tuple freshness. sourceUfSweep_returnTuple derives exact tuple contents and native private role. sourceUfSweep_returnCallerStorage transports all ordinary BEFORE caller DFS/graph storage through SAME complete normal sweep.'
domain='Ordinary BEFORE StorageLive for return memory; actual normal traversal then native tuple allocation. Caller corollary uses BEFORE CallerGraphStorage and SAME run. Exact tuple follows allocation alone. No desired AFTER storage, contents, frame, ownership, domain or SourceOuterMemory. Only normal path returns; ValueError paths remain modeled by prior traversal roots. Semantic LNF correctness and totality are not conclusions.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_sweepResultFields: bind actual evaluated sweep arguments, SAME normal return, exact tuple unpack and three lp/loopParent/looptype receiver assignments, derive result fields and storage frames. Then actual Counter/loopcounts/work/last_size/rebuilds suffix. Chronological fixed-vertex caller histories, other rejection paths, jungle/clock/semantic-node correspondence and semantic loop correctness remain. Recursive gate pending preserved256MiB failure; finite leaf cannot discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace("f/'witnesses/uf_sweep_header/CONTROLLER_AUDIT_BOUNDARY.json'","f/'witnesses/uf_sweep_outer/CONTROLLER_AUDIT_BOUNDARY.json'")
a=s.index("'notes':");b=s.index(",'whole_scopes_closed'",a)
s=s[:a]+"'notes':"+repr('One focused changed target passed first attempt. Actual normal traversal/return tuple, general private memory and caller storage composition; exact tuple contents/native role derived. No source/checker/resource changes or whole row promotion. Recursive source gate pending preserved256MiB failure.')+s[b:]
s=s.replace('actual UF outer traversal/parent writes/ordered union','actual UF normal return tuple/caller storage')
s=s.replace('Acceptance met for actual UF outer traversal private closure and chronological prefix composition; return/results remain open.','Acceptance met for actual normal return tuple/private closure/caller storage; rebuild receiver assignments remain open.')
s=s.replace('Two Lean roots','Three Lean roots').replace('two public roots','three public roots').replace('two focused-pass','three focused-pass').replace("'registered_new_roots':2","'registered_new_roots':3")
s=s.replace("'next_lemma':'sourceUfSweep_returnMemory'","'next_lemma':'sourceUfRebuild_sweepResultFields'")
s=s.replace("'acceptance':'Bind actual UF return tuple then rebuild receiver assignments/counters'","'acceptance':'Bind actual UF rebuild sweep-result assignments, then counters'")
Path('/tmp/lnf-uf-return-register.py').write_text(s)
