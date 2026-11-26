import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-dry-rows-register.py').read_text()
s=s.replace("modules=['SourceUfDryCallRestoreRows']","modules=['SourceUfDryCallStorage']").replace('assert len(roots)==4','assert len(roots)==3')
a=s.index('closed=');b=s.index('reader=',a)
s=s[:a]+'''closed='Three roots prove scalar-write liveness and actual finite dry-run/dry-call storage preservation: live ownership, current DFS tree-field registry and every previously owned address retaining its role. Actual dispatch, singleton argument allocation, body/work set allocations, arbitrary native set mutations and path-compressing find are included; all OK/FOREIGN/ESCAPE outcomes are covered.'
domain='Prepared unapplied UF correction; original source and earlier bindings preserved. Finite normal logical native runs; fixed-vertex paper scope. Ordinary BEFORE StorageLive and TreeFieldRegistry, actual SourceUfDryRunExtendRun or SourceUfDryCallRun. No whole owner-map equality, desired AFTER, saved-content oracle or SourceOuterMemory premise. Fresh ownership additions and changed parent links are allowed.'
residual='R01/D3/snapshot_binding partial. Next sourceCallerInsertionDfsRun_oldOwners: derive old-owner retention through actual incremental DFS using SourceMaintainedHistory, including its restore constructor; reuse maintained primitive owner transport. Then sourceUfDryCall_restoreRows_sequence: compose current registry and row owners through registration/add/DFS/dry call/prefix, child restore, parent/root/optional-level interleave, interval restore and reverse restore. Existing separate subphase roots are not the sequential helper. Full lp receiver/helper, fallback/rebuild, candidate-edge/fresh-key cleanup and all rejection branches remain. UF-specific DFS entry/read/self/operand/semantic-node layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open.'
''' +s[b:]
a=s.index('reader=');b=s.index('reader=re.sub',a)
s=s[:a]+'''reader=(f/'source_uf_dry_call_restore_rows_binding.py').read_text()
reader=reader.replace('import source_uf_dry_call_restore_prefix_binding as preceding','import source_uf_dry_call_restore_rows_binding as preceding')
reader=reader.replace("name = 'UF_DRY_CALL_RESTORE_PREFIX_SOURCE_BINDING.json'","name = 'UF_DRY_CALL_RESTORE_ROWS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_CALL_RESTORE_ROWS_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_CALL_STORAGE_SOURCE_BINDING.json'")
''' +s[b:]
s=s.replace("(f/'source_uf_dry_call_restore_rows_binding.py').write_text(reader)","(f/'source_uf_dry_call_storage_binding.py').write_text(reader)").replace("str(f/'source_uf_dry_call_restore_rows_binding.py')","str(f/'source_uf_dry_call_storage_binding.py')")
s=s.replace('witnesses/uf_dry_call_restore_prefix/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_dry_call_restore_rows/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_dry_call_restore_rows'","a=f/'witnesses/uf_dry_call_storage'")
s=s.replace('lnf-uf-dry-rows-3.log','lnf-uf-dry-storage-2.log').replace('turn227','turn228')
s=s.replace('Four theorem roots.', 'Three theorem roots.').replace('Four roots','Three roots').replace("'registered_new_roots':4","'registered_new_roots':3")
s=s.replace('actual UF dry-call saved-row domains and restore','actual UF dry-call owner and registry preservation').replace('UF dry-call saved-row domains and restore','UF dry-call owner and registry preservation')
s=s.replace('Acceptance met for exact raw saved row identities, live target typing and complete child/interval restore subphase results; source-ordered sequence remains open.', 'Acceptance met for actual dry-call retained owner roles and current tree registry, without whole-owner-map equality; source-ordered restoration remains open.')
s=s.replace("'next_lemma':'sourceUfDryCall_restoreRows_sequence'","'next_lemma':'sourceCallerInsertionDfsRun_oldOwners'")
s=s.replace('Registered actual UF saved-row domains and complete child/interval restore subphases; Goal active.','Registered actual UF dry-call live ownership, retained roles and tree registry; Goal active.')
s=s.replace('Actual selected registration, paired edge insertion and complete incremental DFS composed; no whole Configuration correctness asserted.','Actual dry-call dispatch and all finite dry-run effects composed; no complete caller or Configuration correctness asserted.')
s=s.replace("'acceptance':'Derive every saved native/outer content and ownership through finite actual dry-run outcomes and actual prefix; explicit adapter domain retained'", "'acceptance':'Derive retained old row roles and current tree registry through actual caller phases, then compose complete source-ordered restore subphases'")
Path('/tmp/lnf-uf-dry-storage-register.py').write_text(s)
