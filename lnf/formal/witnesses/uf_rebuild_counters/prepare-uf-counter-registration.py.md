import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-rebuild-sweep-register.py').read_text().replace('SourceUfRebuildSweepResult','SourceUfRebuildCounters').replace('uf_rebuild_sweep','uf_rebuild_counters').replace('turn268','turn269').replace('lnf-uf-rebuild-sweep-1.log','lnf-uf-rebuild-counters-1.log').replace('assert len(roots)==3','assert len(roots)==2')
closed='sourceUfRebuild_counterSuffixStorage preserves caller DFS/graph storage and private receiver ownership through actual native Counter/get/list allocations and loopcounts/work/last_size/rebuilds writes. sourceUfRebuild_counterSuffixFieldFrame derives preservation of every receiver field outside those four written names, from ordinary BEFORE live storage and actual suffix.'
domain='Ordinary BEFORE CallerGraphStorage/private owner for storage; BEFORE StorageLive for field frame. Actual looptype values read, native integer-frequency Counter allocation, get/default/list, succ key/set-length sum/max, rebuild counter read/increment/write. No desired AFTER state/storage/reads/frame/ownership/domain or SourceOuterMemory. Counter/library import realization and native history key-order invariants remain explicit gaps; this proves native logical semantics, not physical library implementation.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_normalStorage: compose SAME chronological DFS, sweep/unpack/assignments and counter suffix; use field frames to retain six DFS/loop result refs, then bind actual initializer/rebuild callers. Other rejection paths, chronological fixed-vertex histories, current jungle/clock/semantic-node correspondence and semantic loop correctness remain. Native Counter/library realization and valid dictionary histories explicit. Recursive gate pending preserved256MiB failure; finite leaf cannot discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace("f/'witnesses/uf_sweep_return/CONTROLLER_AUDIT_BOUNDARY.json'","f/'witnesses/uf_rebuild_sweep/CONTROLLER_AUDIT_BOUNDARY.json'")
a=s.index("'notes':");b=s.index(",'whole_scopes_closed'",a)
s=s[:a]+"'notes':"+repr('One focused changed target passed first attempt: 1 compiled/533 exact cache hits. Native logical integer Counter/get/list and size/schedule write semantics, caller storage and nonwritten receiver fields. Library implementation/import realization, native dictionary invariants and physical layers remain explicit; no extra runtime layer or source/checker/resource changes, no whole row promotion; recursive gate pending preserved256MiB failure. Harmless existing Lean if_pos deprecation warning retained in log; no unchanged rebuild.')+s[b:]
s=s.replace('actual UF rebuild sweep result assignments/storage','actual UF rebuild native counter suffix/storage')
s=s.replace('Acceptance met for actual sweep result assignments/storage and chronological DFS/sweep composition; counter suffix remains open.','Acceptance met for native counter suffix storage/field frames; full chronological composition and library realization remain open.')
s=s.replace('Three Lean roots','Two Lean roots').replace('three focused-pass','two focused-pass').replace("'registered_new_roots':3","'registered_new_roots':2")
s=s.replace("'next_lemma':'sourceUfRebuild_counterSuffixStorage'","'next_lemma':'sourceUfRebuild_normalStorage'")
s=s.replace("'acceptance':'Bind actual rebuild counter suffix and compose complete normal rebuild'","'acceptance':'Compose actual normal rebuild and retain six result refs, then callers'")
Path('/tmp/lnf-uf-counter-register.py').write_text(s)
