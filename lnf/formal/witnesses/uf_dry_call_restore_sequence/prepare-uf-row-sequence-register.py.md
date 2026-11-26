import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-dfs-old-owners-register.py').read_text()
s=s.replace("modules=['SourceDfsRetainedOwners','SourceUfDryCallRestoreStorage']","modules=['SourceUfDryCallRestoreSequence']").replace('assert len(roots)==6','assert len(roots)==3')
a=s.index('closed=');b=s.index('reader=',a)
s=s[:a]+'''closed='Three roots derive saved interval entry memory after actual child restore, compose child/interleaved/interval restoration, then reverse clear/update after the actual UF caller probe/prefix. The final source-ordered result restores both original row dictionaries with native order, every original referenced child/interval array, and the original reverse dictionary. Fresh registration/probe values and owners are allowed.'
domain='Prepared unapplied correction; fixed-vertex paper scope, finite normal logical native runs. Original BEFORE maintained/successor/predecessor storage, admissible loop/self roles, lp/forest and payload/item typing; actual capture/selected registration/paired-add/DFS/source-selected dry call/prefix and literal restore subphases. Actual capture selections and original key-order coverage. UF-specific DFS BEFORE Jungle/graph/read/self/operand address domain remains explicit. No desired AFTER or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryCall_restoreRows_dfsFields: derive observed parent/root/optional-level outputs of the executed interleave and preserve them through interval/reverse restoration, completing six-field DFS observations. Current sequence executes that interleave but only proves its row protection. Then actual lp receiver, forest/link and loop-parent/type/count/work/last-size helper order, fallback/rebuild, candidate-edge/fresh-key cleanup and all rejection branches. UF entry/read/self/operand/semantic-node layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Original witness and prior proofs retained; correction prepared/unapplied.'
''' +s[b:]
a=s.index('reader=');b=s.index('reader=re.sub',a)
s=s[:a]+'''reader=(f/'source_dfs_retained_owners_binding.py').read_text()
reader=reader.replace('import source_uf_dry_call_storage_binding as preceding','import source_dfs_retained_owners_binding as preceding')
reader=reader.replace("name = 'UF_DRY_CALL_STORAGE_SOURCE_BINDING.json'","name = 'DFS_RETAINED_OWNERS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'DFS_RETAINED_OWNERS_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_CALL_RESTORE_SEQUENCE_SOURCE_BINDING.json'")
''' +s[b:]
s=s.replace("(f/'source_dfs_retained_owners_binding.py').write_text(reader)","(f/'source_uf_dry_call_restore_sequence_binding.py').write_text(reader)").replace("str(f/'source_dfs_retained_owners_binding.py')","str(f/'source_uf_dry_call_restore_sequence_binding.py')")
s=s.replace('witnesses/uf_dry_call_storage/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/dfs_retained_owners/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/dfs_retained_owners'","a=f/'witnesses/uf_dry_call_restore_sequence'")
s=s.replace("['lnf-dfs-old-owners-2.log','lnf-uf-restore-storage-1.log']","['lnf-uf-row-sequence-1.log']").replace('turn229','turn230')
s=s.replace('Six roots','Three roots').replace('Six theorem roots.','Three theorem roots.').replace("'registered_new_roots':6","'registered_new_roots':3")
s=s.replace('Two changed modules passed','One changed module passed').replace('Two changed targets passed','One changed target passed').replace('two changed modules, all logs','one changed module, all logs')
s=s.replace('actual DFS retained ownership','actual UF source-ordered row/reverse restore').replace('DFS retained ownership','UF source-ordered row/reverse restore')
s=s.replace('Acceptance met for retained roles through actual DFS restore/history/insertion and full actual UF caller prefix; complete source-ordered restoration remains open.','Acceptance met for original child/interval/reverse contents through actual source order; parent/root/optional-level output observations remain open.')
s=s.replace("'next_lemma':'sourceUfDryCall_restoreRows_sequence'","'next_lemma':'sourceUfDryCall_restoreRows_dfsFields'")
s=s.replace('Registered actual DFS restore/history/insertion owner retention; Goal active.','Registered actual source-ordered UF child/interval/reverse restoration; Goal active.')
s=s.replace('Actual six-field DFS restore and insertion maintained history composed; no complete UF caller or Configuration correctness asserted.','Actual caller probe/prefix and child/interleaved/interval/reverse restore composed; no whole helper or caller correctness asserted.')
s=s.replace("'acceptance':'Derive retained old row roles and current tree registry through actual caller phases, then compose complete source-ordered restore subphases'","'acceptance':'Derive all original six-field DFS observations through complete source-ordered UF restore, without AFTER certificates'")
Path('/tmp/lnf-uf-row-sequence-register.py').write_text(s)
