import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-dry-storage-register.py').read_text()
s=s.replace("modules=['SourceUfDryCallStorage']","modules=['SourceDfsRetainedOwners']").replace('assert len(roots)==3','assert len(roots)==5')
a=s.index('closed=');b=s.index('reader=',a)
s=s[:a]+'''closed='Five roots derive exact owner-map equality for shallow/optional-level restores and retention of every original owner role through full six-field DFS restore, actual maintained history and actual incremental insertion DFS. Copied child/interval comprehensions may allocate fresh rows; old roles survive every source-ordered subphase.'
domain='Finite normal logical native runs, fixed-vertex edge-update paper scope. BEFORE MaintainedBackendStorage or CallerGraphStorage plus actual source restore/history/insertion run; actual insertion carries existing BEFORE Jungle/graph/read domain. No desired AFTER, whole-map equality for allocating histories, protected-content oracle or SourceOuterMemory premise. Existing source-derived maintained histories are reused.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryCall_restoreRows_sequence: compose retained old row roles and current tree registry through actual registration/add/DFS/dry call/prefix, then child restore, parent/root/optional-level interleave, interval restore and reverse restore, using existing SourceUfTwoRows/RestoreInterleave lemmas. Separate child and interval subphase roots remain insufficient for that sequence. Full lp receiver/helper, fallback/rebuild, candidate-edge/fresh-key cleanup and all rejection branches remain. UF-specific DFS entry/read/self/operand/semantic-node layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Original witness retained, correction prepared/unapplied.'
''' +s[b:]
a=s.index('reader=');b=s.index('reader=re.sub',a)
s=s[:a]+'''reader=(f/'source_uf_dry_call_storage_binding.py').read_text()
reader=reader.replace('import source_uf_dry_call_restore_rows_binding as preceding','import source_uf_dry_call_storage_binding as preceding')
reader=reader.replace("name = 'UF_DRY_CALL_RESTORE_ROWS_SOURCE_BINDING.json'","name = 'UF_DRY_CALL_STORAGE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_CALL_STORAGE_SOURCE_BINDING.json'","path=FORMAL/'DFS_RETAINED_OWNERS_SOURCE_BINDING.json'")
''' +s[b:]
s=s.replace("(f/'source_uf_dry_call_storage_binding.py').write_text(reader)","(f/'source_dfs_retained_owners_binding.py').write_text(reader)").replace("str(f/'source_uf_dry_call_storage_binding.py')","str(f/'source_dfs_retained_owners_binding.py')")
s=s.replace('witnesses/uf_dry_call_restore_rows/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_dry_call_storage/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_dry_call_storage'","a=f/'witnesses/dfs_retained_owners'")
s=s.replace('lnf-uf-dry-storage-2.log','lnf-dfs-old-owners-1.log').replace('turn228','turn229').replace('Three theorem roots.','Five theorem roots.').replace('Three roots','Five roots').replace("'registered_new_roots':3","'registered_new_roots':5")
s=s.replace('actual UF dry-call owner and registry preservation','actual DFS retained ownership').replace('UF dry-call owner and registry preservation','DFS retained ownership')
s=s.replace('Acceptance met for actual dry-call retained owner roles and current tree registry, without whole-owner-map equality; source-ordered restoration remains open.','Acceptance met for retained roles through actual DFS restore/history/insertion; complete UF source-ordered restoration remains open.')
s=s.replace("'next_lemma':'sourceCallerInsertionDfsRun_oldOwners'","'next_lemma':'sourceUfDryCall_restoreRows_sequence'")
s=s.replace('Registered actual UF dry-call live ownership, retained roles and tree registry; Goal active.','Registered actual DFS restore/history/insertion owner retention; Goal active.')
s=s.replace('Actual dry-call dispatch and all finite dry-run effects composed; no complete caller or Configuration correctness asserted.','Actual six-field DFS restore and insertion maintained history composed; no complete UF caller or Configuration correctness asserted.')
Path('/tmp/lnf-dfs-old-owners-register.py').write_text(s)
