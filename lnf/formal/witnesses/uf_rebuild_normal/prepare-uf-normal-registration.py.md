import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-counter-register.py').read_text().replace('SourceUfRebuildCounters','SourceUfRebuildNormal').replace('uf_rebuild_counters','uf_rebuild_normal').replace('turn269','turn270').replace('lnf-uf-rebuild-counters-1.log','lnf-uf-rebuild-normal-1.log')
closed='sourceUfRebuild_normalStorage composes SAME actual DFS first statement, complete normal UF sweep/unpack/assignments and counter suffix, deriving caller DFS/graph storage/private receiver ownership. sourceUfRebuild_normalResultFields derives all six dfs_tree/dfs_int/dfs_revint/lp/loopParent/looptype receiver refs at the final endpoint, using native private closure and nonwritten-field frames.'
domain='Ordinary BEFORE StorageLive, succ/pred graph registries, private receiver owner and pred field, plus SAME chronological actual normal rebuild run. Six refs follow actual DFS and sweep returns and native field frames, not desired AFTER reads. No SourceOuterMemory or AFTER storage/contents/frame/domain/ownership premises. Normal execution only; native Counter/library realization, valid dictionary histories and semantic DFS/LNF correctness remain separate gaps.'
residual='R01/D3/snapshot_binding partial. Next sourceUfInit_normalStorage: compose actual initializer graph prefix and normal rebuild from original BEFORE live/private receiver ownership; derive graph registries/pred read at real call boundary, preserve six result refs. Then review exact whole-D3/current caller domain and bind fixed-vertex legal-history/current semantic-node layout, not more runtime layers. Other rejection paths and semantic correctness open. Native Counter/library realization and valid dictionary histories explicit; recursive gate pending preserved256MiB failure. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
lines=s.splitlines()
for i,line in enumerate(lines):
 if line.startswith('closed='):lines[i]='closed='+repr(closed)
 if line.startswith('domain='):lines[i]='domain='+repr(domain)
 if line.startswith('residual='):lines[i]='residual='+repr(residual)
s='\n'.join(lines)+'\n'
s=s.replace("f/'witnesses/uf_rebuild_sweep/CONTROLLER_AUDIT_BOUNDARY.json'","f/'witnesses/uf_rebuild_counters/CONTROLLER_AUDIT_BOUNDARY.json'")
a=s.index("'notes':");b=s.index(",'whole_scopes_closed'",a)
s=s[:a]+"'notes':"+repr('Focused changed target passed first attempt: 1 compiled/534 exact cache hits. SAME normal chronological DFS/sweep/suffix derives storage/private owner and all six final receiver refs; no AFTER oracle. Whole original/prepared normal-method AST checked at existing native semantics. Library/physical and legal-history realization remain explicit. No source/checker/resource changes or whole row promotion; recursive gate pending preserved256MiB failure.')+s[b:]
s=s.replace('actual UF rebuild native counter suffix/storage','actual complete normal UF rebuild composition')
s=s.replace('Acceptance met for native counter suffix storage/field frames; full chronological composition and library realization remain open.','Acceptance met for complete native normal rebuild composition/storage/six refs; initializer/history/domain and library realization remain open.')
s=s.replace("'next_lemma':'sourceUfRebuild_normalStorage'","'next_lemma':'sourceUfInit_normalStorage'")
s=s.replace("'acceptance':'Compose actual normal rebuild and retain six result refs, then callers'","'acceptance':'Compose actual initializer and normal rebuild, then whole-D3/domain review'")
Path('/tmp/lnf-uf-normal-register.py').write_text(s)
