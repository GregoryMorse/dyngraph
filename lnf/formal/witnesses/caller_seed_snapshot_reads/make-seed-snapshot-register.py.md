import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-root-snapshot-register.py');s=p.read_text()
s=s.replace("modules=['SourceCallerRootRegistrationData','SourceCallerRootClockData','SourceCallerRootSnapshotReads']","modules=['SourceCallerConstructorSnapshot','SourceCallerSeedSnapshotReads']").replace('len(roots)==14','len(roots)==5')
closed='Actual _red_seq_state and guarded registrations derive native six-field reads, row/frontier invariant, current joint memory, graph/key coverage and virtual-root zero without initial snapshot premises. Chronological paired seed edge stages preserve those fields. One same-state graph/DFS result derives exact semantic label scope and child/interval address functions with actual arrays and contents.'
domain='Constructor branch: live BEFORE storage, nonzero root, actual construction and nonzero guarded registration labels, including repeats. Semantic seed branch: root1 construction, injective Option-V labels, virtual label0/root label1, every semantic vertex covered and every registered key a semantic vertex, actual registration and paired seed graph stages. No initial reads/invariant, AFTER certificate or SourceOuterMemory. Seed stages are graph-add stages, not complete DFS/LNF updates or a seed Jungle-validity claim.'
residual='Next sourceRedSeqStateRegistration_snapshotConsistency: strengthen the derived native snapshot state with child/parent consistency and duplicate-free child rows, using snapshotChildParentConsistency_freshNode and snapshotUniqueChildLists_freshNode on actual guarded registration; transport through graph/LNF frames and derive semantic hierarchy on the same live caller layout. Whole-R01/D3 review still needs child/parent semantic values, consistency/uniqueness/root/depth and clock/reverse semantic correspondence through actual mixed legal histories. Existing first-five history reads and literal all17 results remain reusable. D1/D2, accepted repair/caller/totality/physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
for key,value in [('closed',closed),('domain',domain),('residual',residual)]:
 start=s.index(key+'=');end=s.index('\n',start);s=s[:start]+key+'='+repr(value)+s[end:]
start=s.index('reader=(f/');end=s.index("observed=json.loads",start)
s=s[:start]+'''reader=(f/'source_caller_root_snapshot_reads_binding.py').read_text()
reader=reader.replace('import source_caller_registration_snapshot_binding as preceding','import source_caller_root_snapshot_reads_binding as preceding').replace("name = 'CALLER_REGISTRATION_SNAPSHOT_SOURCE_BINDING.json'","name = 'CALLER_ROOT_SNAPSHOT_READS_SOURCE_BINDING.json'").replace("path=FORMAL/'CALLER_ROOT_SNAPSHOT_READS_SOURCE_BINDING.json'","path=FORMAL/'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for graph-independent actual root constructor snapshot reads.','Versioned binding for actual caller construction and semantic seed snapshot rows.')
reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
paired='succ[a].add(b); pred[b].add(a)'
reader=reader.replace('    removes = ast.parse',"    seedTemplate = ast.parse("+repr(paired)+").body\\n    require([digest(n) for n in callerFunctions['_red_seq_add'].body[1:3]] == [digest(n) for n in seedTemplate], 'Literal paired graph-add order differs')\\n    removes = ast.parse",1)
reader=reader.replace("        'domain':", "        'literal_paired_seed_add_ast_sha256': [digest(n) for n in seedTemplate],\\n        'domain':",1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_caller_seed_snapshot_reads_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_seed_snapshot_reads_binding.py'),'--write'],check=True)
'''+s[end:]
s=s.replace('witnesses/caller_registration_snapshot/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/caller_root_snapshot_reads/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/caller_root_snapshot_reads'","a=f/'witnesses/caller_seed_snapshot_reads'")
a=s.index('logs=[');b=s.index('for name,compiled,hits in logs:',a)
s=s[:a]+"logs=[('lnf-constructor-snapshot-1.log',1,440),('lnf-seed-snapshot-reads-2.log',1,441)]\nfailed='lnf-seed-snapshot-reads-1.log'\nraw=(Path('/tmp')/failed).read_bytes();assert b'Application type mismatch' in raw\n(a/(failed+'.md')).write_bytes(raw);(a/(failed+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+failed+'.md\\n')\n"+s[b:]
s=s.replace('All checks passed. The second check also recompiled the first module after exporting the native dictionary attributes helper needed by clock composition. The third check composed both into the actual root constructor. Two inherited unused-simp warnings are retained; no proof errors.','Constructor first pass; semantic seed second pass after replacing the two equality witnesses by reflexivity in case-reduced goals. Initial diagnostic retained. No guard or limit changes.')
s=s.replace('turn197','turn198').replace('R01 actual root/caller constructor snapshot state','R01 actual caller constructor and semantic seed snapshot state')
s=s.replace('actual graph-independent root constructor snapshot reads','actual caller constructor and semantic seed snapshot reads').replace('actual root constructor native snapshot reads','actual caller constructor and semantic seed snapshot reads')
s=s.replace('Acceptance met for six-field reads and legal row/frontier state through actual init_dfs_with_root before graph allocation. Three focused builds passed','Acceptance met for derived caller constructor/registration reads and same-state graph/semantic snapshot row addresses. Two changed targets passed')
s=s.replace('Fourteen roots/versioned','Five roots/versioned').replace("'registered_new_roots':14","'registered_new_roots':5").replace("'next_lemma':'sourceRedSeqStateRun_registrationSnapshotState'","'next_lemma':'sourceRedSeqStateRegistration_snapshotConsistency'")
s=s.replace('Derive initial six-field data and row/frontier invariant from actual caller construction before guarded endpoint registration','Derive actual caller constructor/registration data and bind same-state seed graph, semantic key scope and native row addresses')
s=s.replace('Acceptance met for six-field native reads and legal row/frontier invariant through actual root constructor before graph allocation. Lean4.35.0-rc3 passed: three focused builds','Acceptance met for actual caller constructor/registration six-field state and same-state seed graph/semantic row addresses. Lean4.35.0-rc3 passed: two changed targets')
s=s.replace('Registered fourteen actual root constructor snapshot roots','Registered five caller constructor and semantic seed snapshot roots')
Path('/tmp/lnf-seed-snapshot-register.py').write_text(s)
