import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-dry-call-register.py').read_text()
s=s.replace("modules=['SourceUfDryRunRestore','SourceUfDryCall']","modules=['SourceUfDryCallRestorePrefix']").replace('assert len(roots)==4','assert len(roots)==3')
a=s.index('closed=');b=s.index('reader=',a)
s=s[:a]+'''closed='Three roots derive native/outer saved contents and ownership through actual restore-prefix tuple unpacks and three original DFS-reference writes after source-selected dry call. The composed original capture/selected-registration/paired-add/DFS/dry-call theorem also derives exact restored dfs_tree, dfs_int and dfs_revint receiver bindings from the saved tuple, without assuming their AFTER values.'
domain='Prepared unapplied UF correction; unchanged original, plain-integer native containers, finite normal runs, fixed-vertex paper scope. Original BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and payload/item typing. Actual capture/registration/add/DFS/source-selected dry call/restore prefix. UF-specific DFS entry Jungle/graph/all17-read and complete self/operand/semantic-address domains remain explicit gaps. No desired AFTER, protection oracle or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryCall_restorePrefix_rowsDomain: derive old-row source references/content and native target typing after actual prefix using capture-derived row selection, payload copies and actual DFS frames; compose existing complete old-row restore results. Then compose interleaves and whole helper order including lp receiver, fallback/full-sweep/rebuild, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection. UF-specific DFS entry/read/self/operand layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Original kernel witness retained.'
''' +s[b:]
a=s.index('reader=');b=s.index('observed=json.loads',a)
s=s[:a]+'''reader=(f/'source_uf_dry_call_restore_binding.py').read_text()
reader=reader.replace('import source_uf_dry_run_extend_binding as preceding','import source_uf_dry_call_restore_binding as preceding')
reader=reader.replace("name = 'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'","name = 'UF_DRY_CALL_RESTORE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_CALL_RESTORE_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_CALL_RESTORE_PREFIX_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_uf_dry_call_restore_prefix_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_call_restore_prefix_binding.py'),'--write'],check=True)
''' +s[b:]
s=s.replace('witnesses/uf_dry_run_extend/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_dry_call_restore/CONTROLLER_AUDIT_BOUNDARY.json')
s=s.replace("a=f/'witnesses/uf_dry_call_restore'","a=f/'witnesses/uf_dry_call_restore_prefix'")
s=s.replace("['lnf-uf-dry-restore-1.log','lnf-uf-dry-call-1.log']","['lnf-uf-dry-prefix-2.log']")
s=s.replace('Two changed modules passed first checks with exact cache reuse. Four theorem roots.', 'One changed module passed with exact cache reuse. Three theorem roots.')
s=s.replace('turn225','turn226').replace('Four roots','Three roots').replace('four roots','three roots').replace("'registered_new_roots':4","'registered_new_roots':3")
s=s.replace('actual UF dry-call and forest/link restore','actual UF dry-call restore prefix').replace('UF dry-call and forest/link restore','UF dry-call restore prefix')
s=s.replace('Acceptance met for source-selected dry-call saved inputs and forest/link restore subphase after the actual prefix; whole helper ordering remains open.', 'Acceptance met for derived saved inputs and original DFS receiver bindings after actual restore prefix; whole helper ordering remains open.')
s=s.replace('Two changed targets passed','One changed target passed').replace('two changed modules, all logs/SHA','one changed module, all logs/SHA')
s=s.replace("'next_lemma':'sourceUfDryCall_restorePrefix_savedInputs'","'next_lemma':'sourceUfDryCall_restorePrefix_rowsDomain'")
s=s.replace('Registered actual UF dry dispatch, singleton argument, saved inputs and forest/link restore; Goal active.', 'Registered actual UF restore-prefix saved inputs and original receiver bindings; Goal active.')
Path('/tmp/lnf-uf-dry-prefix-register.py').write_text(s)
