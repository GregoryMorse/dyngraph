import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-header-register.py').read_text()
s=s.replace('SourceUfSweepHeader','SourceUfSweepOuter').replace('uf_sweep_header','uf_sweep_outer').replace('turn265','turn266').replace('lnf-uf-sweep-header-3.log','lnf-uf-sweep-outer-1.log')
closed='sourceUfSweep_outerRunMemory proves private closure through actual reverse-index head/skip traversal, UF headers and loopParent writes followed by ordered unions over actual loopBody enumeration, including ValueError escape. sourceUfSweep_traversalMemory immediately composes SAME actual seed/DSU prefix and derives original parent/types/lp/forest freshness.'
domain='General outer theorem uses BEFORE private memory and original parent/types/lp freshness; chronological traversal root derives all from ordinary BEFORE StorageLive and actual prefix. Current-heap head/skip/header/body enumeration and native writes/ordered union, with reverse dictionary-key order. No desired AFTER contents, frame, ownership, domain, SourceOuterMemory or oracle. False denotes ValueError escape; no semantic correctness or termination conclusion.'
residual='R01/D3/snapshot_binding partial. Next sourceUfSweep_returnMemory: allocate actual lp/loopParent/looptype return tuple on normal traversal and derive caller storage preservation using traversalMemory; then bind actual rebuild receiver result assignments and counters. Chronological fixed-vertex caller/initializer histories, other rejection paths, current jungle/clock/semantic-node correspondence and semantic loop correctness remain. Recursive source gate pending preserved256MiB failure; finite leaf cannot discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace("f/'witnesses/uf_sweep_prefix_private_memory/CONTROLLER_AUDIT_BOUNDARY.json'","f/'witnesses/uf_sweep_header/CONTROLLER_AUDIT_BOUNDARY.json'")
a=s.index("'notes':")
b=s.index(",'whole_scopes_closed'",a)
s=s[:a]+"'notes':"+repr('One focused target passed first attempt, 1 compiled/530 exact cache hits. Exact outer reverse-index/head/skip and body parent-write-then-ordered-union source binding; general induction and immediate actual-prefix composition. No source/checker/resource changes or whole row promotion; recursive source gate pending preserved256MiB failure.')+s[b:]
s=s.replace('actual UF sweep header/type writes','actual UF outer traversal/parent writes/ordered union')
s=s.replace('Acceptance met for actual UF header/work-loop private closure and prefix composition; outer writes/traversal and results remain open.','Acceptance met for actual UF outer traversal private closure and chronological prefix composition; return/results remain open.')
s=s.replace("'acceptance':'Bind actual UF outer parent writes/ordered union and traversal, then results'","'acceptance':'Bind actual UF return tuple then rebuild receiver assignments/counters'")
s=s.replace("'next_lemma':'sourceUfSweep_outerRunMemory'","'next_lemma':'sourceUfSweep_returnMemory'")
Path('/tmp/lnf-uf-outer-register.py').write_text(s)
