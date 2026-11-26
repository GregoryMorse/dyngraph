import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-clock-register.py').read_text()
s=s.replace("modules=['SourceCallerRegistrationClockShape','SourceCallerSeedClockReads','SourceCallerSeedOuterReads']","modules=['SourceCallerSeedNonTreeFields']").replace('assert len(roots)==12','assert len(roots)==1')
closed='sourceRedSeqStateRegistration_seedNonTree_allFields derives actual seed outer memory, transports it through the paired graph removal, proves exact remaining semantic edges, then uses the native non-tree guard to derive unchanged tree, all tree attributes and every subscript of every existing object during the literal deletion. No AFTER reads, unchanged-state premise or SourceOuterMemory input.'
domain='Live original storage; actual root1 constructor and guarded registration including repeats; injective Option-V labels virtual0/root1 and exact registered real-vertex scope/coverage; actual paired seed graph adds and paired source-target removal; both endpoints real. Decoded registration parent is virtual0, hence real-source deletion is non-tree. Literal deletion suffix arbitrary, excluded by native guard. Startup controls and future addresses remain parameters.'
residual='Whole D3 review: deletion now has constructor/registration/paired-seed/removal/native-guard binding, but full returned-true caller LNF callback and cleanup plus accepted mixed histories remain. Insertion non-adoption requires BEFORE Jungle parent/pre/post correspondence; decoded registration rows alone do not prove a DFS Jungle for arbitrary seed graph. Next sourceRedSeqStateRegistration_seedRemoval_deletionEnvironment should bind the reevaluated caller tuple and pred environment at the graph-removed heap, then compose actual deletion prepare/whole/binder results. Keep snapshot_binding next; D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=s.splitlines()
for i,line in enumerate(lines):
    for k,v in [('closed',closed),('domain',domain),('residual',residual)]:
        if line.startswith(k+'='):lines[i]=k+'='+repr(v)
s='\n'.join(lines)+'\n'
a=s.index("reader=(f/"); b=s.index("observed=json.loads",a)
s=s[:a]+'''reader=(f/'source_caller_seed_outer_reads_binding.py').read_text()
reader=reader.replace('import source_caller_registration_child_values_binding as preceding','import source_caller_seed_outer_reads_binding as preceding')
reader=reader.replace("name = 'CALLER_REGISTRATION_CHILD_VALUES_SOURCE_BINDING.json'","name = 'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json'","path=FORMAL/'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_caller_seed_non_tree_fields_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_seed_non_tree_fields_binding.py'),'--write'],check=True)
'''+s[b:]
s=s.replace('caller_registration_child_values/CONTROLLER_AUDIT_BOUNDARY','caller_seed_outer_reads/CONTROLLER_AUDIT_BOUNDARY')
s=s.replace("a=f/'witnesses/caller_seed_outer_reads'","a=f/'witnesses/caller_seed_non_tree_fields'")
a=s.index('logs=[');b=s.index('\nfor name,compiled,hits',a)
s=s[:a]+"logs=[('lnf-seed-nontree-2.log',1,451)]"+s[b:]
s=s.replace("'registered_new_roots':12","'registered_new_roots':1").replace('turn202','turn204')
s=s.replace('actual clock shape and constructed seed all17 reads/memory','constructed seed graph removal and literal non-tree deletion fields')
s=s.replace('native/semantic clocks, all17 current reads and outer memory on the same actual seeded layout','actual graph removal and native non-tree literal deletion field preservation')
s=s.replace('Three changed targets passed','One changed target passed').replace('three changed targets','one changed target').replace('Twelve roots','One root').replace('Registered twelve clock and constructed seed all17/outer-memory roots','Registered actual seed graph removal and non-tree deletion root')
s=s.replace("'next_lemma':'sourceRedSeqStateRegistration_seedNonTree_allFields'","'next_lemma':'sourceRedSeqStateRegistration_seedRemoval_deletionEnvironment'")
s=s.replace('Derive native/semantic clocks, all17 current reads and outer memory on the same actual seeded caller layout','Derive actual graph removal and native literal deletion field preservation')
s=s.replace('Three changed targets passed; native/semantic clock tactic fixes and initial failure logs retained. All17 and actual outer-memory bridge passed; existing storage and source semantics reused, no guard/limit changes.','Actual graph removal and non-tree literal deletion fields passed; one simp fix, no guard/limit changes.')
Path('/tmp/lnf-nontree-register.py').write_text(s)
