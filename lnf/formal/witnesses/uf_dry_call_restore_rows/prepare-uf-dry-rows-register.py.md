import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-dry-prefix-register.py').read_text()
s=s.replace("modules=['SourceUfDryCallRestorePrefix']","modules=['SourceUfDryCallRestoreRows']").replace('assert len(roots)==3','assert len(roots)==4')
a=s.index('closed=');b=s.index('reader=',a)
s=s[:a]+'''closed='Four roots derive exact raw saved child/interval dictionary identities, nested source-array identities and native live target dictionary typing through actual capture/registration/paired-add/DFS/source-selected dry call/restore prefix. Capture-derived row original reads, current saved contents and row separation discharge complete old-child and old-interval restore subphase proofs, including every original referenced row and native dictionary order; changed probe values are allowed.'
domain='Prepared unapplied UF correction; unchanged original, plain-integer native containers, finite normal runs, fixed-vertex paper scope. Original BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and payload/item typing. Actual capture/registration/add/DFS/source-selected dry call/prefix; row records selected by actual capture reads, original payload and original key-order coverage. UF-specific DFS entry Jungle/graph/all17-read and full self/operand/semantic-address domain remain open. No desired AFTER, protection oracle or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryCall_restoreRows_sequence: compose child restore, actual parent/root/optional-level interleave, interval restore and reverse restore in source order using current backend registry, saved row owners and existing SourceUfTwoRows/RestoreInterleave lemmas. Current child and interval roots are separate subphase entry results, not the sequential helper. Then lp receiver/whole helper, fallback/full-sweep/rebuild, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection. UF-specific DFS entry/read/self/operand layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Original kernel witness retained.'
''' +s[b:]
a=s.index('reader=');b=s.index('observed=json.loads',a)
s=s[:a]+'''reader=(f/'source_uf_dry_call_restore_prefix_binding.py').read_text()
reader=reader.replace('import source_uf_dry_call_restore_binding as preceding','import source_uf_dry_call_restore_prefix_binding as preceding')
reader=reader.replace("name = 'UF_DRY_CALL_RESTORE_SOURCE_BINDING.json'","name = 'UF_DRY_CALL_RESTORE_PREFIX_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_CALL_RESTORE_PREFIX_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_CALL_RESTORE_ROWS_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_uf_dry_call_restore_rows_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_call_restore_rows_binding.py'),'--write'],check=True)
''' +s[b:]
s=s.replace('witnesses/uf_dry_call_restore/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_dry_call_restore_prefix/CONTROLLER_AUDIT_BOUNDARY.json')
s=s.replace("a=f/'witnesses/uf_dry_call_restore_prefix'","a=f/'witnesses/uf_dry_call_restore_rows'")
s=s.replace("['lnf-uf-dry-prefix-2.log']","['lnf-uf-dry-rows-2.log']")
s=s.replace('Three theorem roots.', 'Four theorem roots.').replace('turn226','turn227').replace('Three roots','Four roots').replace('three roots','four roots').replace("'registered_new_roots':3","'registered_new_roots':4")
s=s.replace('actual UF dry-call restore prefix','actual UF dry-call saved-row domains and restore').replace('UF dry-call restore prefix','UF dry-call saved-row domains and restore')
s=s.replace('Acceptance met for derived saved inputs and original DFS receiver bindings after actual restore prefix; whole helper ordering remains open.', 'Acceptance met for exact raw saved row identities, live target typing and complete child/interval restore subphase results; source-ordered sequence remains open.')
s=s.replace("'next_lemma':'sourceUfDryCall_restorePrefix_rowsDomain'","'next_lemma':'sourceUfDryCall_restoreRows_sequence'")
s=s.replace('Registered actual UF restore-prefix saved inputs and original receiver bindings; Goal active.', 'Registered actual UF saved-row domains and complete child/interval restore subphases; Goal active.')
Path('/tmp/lnf-uf-dry-rows-register.py').write_text(s)
