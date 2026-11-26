import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import re
s=Path('/tmp/lnf-seed-snapshot-register.py').read_text()
s=s.replace("modules=['SourceCallerConstructorSnapshot','SourceCallerSeedSnapshotReads']","modules=['SourceCallerRegistrationConsistency','SourceCallerSeedSnapshotConsistency']").replace('assert len(roots)==5','assert len(roots)==8')
closed='Actual caller construction and guarded registration, including repeated keys, derive native child/parent consistency and duplicate-free child rows together with six-field reads and row/frontier invariants. The same final seed graph, exact semantic label scope and actual row addresses now carry both consistency properties; no initial consistency certificate is assumed.'
domain='Live BEFORE storage, nonzero constructor root, actual caller constructor and nonzero guarded registrations; semantic seed composition uses root1, injective Option-V labels, virtual label0/root label1, exact real-vertex coverage/scope and actual paired graph-add stages. No desired AFTER reads, consistency, owners or SourceOuterMemory. Seed stages are not complete DFS/LNF updates or a graph DFS-Jungle validity claim.'
residual='Next sourceRedSeqStateRegistration_parentRootReads: derive parent zero = native None and every registered nonzero parent = integer zero from the actual constructor/fresh registration payload, preserve through present branches and graph/LNF frames, then combine the disabled-depth invariant with native parent typing/root-nil/only-root obligations. Semantic child/parent value and clock/reverse correspondence through actual accepted mixed legal histories remain for whole R01/D3 review. Existing first-five history reads and literal all17 results remain reusable. D1/D2, accepted repair/caller/totality/physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
for key,value in [('closed',closed),('domain',domain),('residual',residual)]:s=re.sub(r'^'+key+r'=.*$',key+'='+repr(value),s,count=1,flags=re.M)
a=s.index('reader=');b=s.index('observed=json.loads',a)
s=s[:a]+'''reader=(f/'source_caller_seed_snapshot_reads_binding.py').read_text()
reader=reader.replace('import source_caller_root_snapshot_reads_binding as preceding','import source_caller_seed_snapshot_reads_binding as preceding')
reader=reader.replace("name = 'CALLER_ROOT_SNAPSHOT_READS_SOURCE_BINDING.json'","name = 'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for actual caller construction and semantic seed snapshot rows.','Versioned binding for actual guarded caller registration consistency and seed rows.')
reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_caller_registration_consistency_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_registration_consistency_binding.py'),'--write'],check=True)
'''+s[b:]
s=s.replace('witnesses/caller_root_snapshot_reads/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/caller_seed_snapshot_reads/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/caller_seed_snapshot_reads'","a=f/'witnesses/caller_registration_consistency'")
s=s.replace("logs=[('lnf-constructor-snapshot-1.log',1,440),('lnf-seed-snapshot-reads-2.log',1,441)]","logs=[('lnf-registration-consistency-1.log',1,441),('lnf-seed-consistency-2.log',1,443)]")
s=s.replace("failed='lnf-seed-snapshot-reads-1.log'","failed='lnf-seed-consistency-1.log'").replace("assert b'Application type mismatch' in raw","assert b'unknown universe level' in raw")
s=s.replace('Constructor first pass; semantic seed second pass after replacing the two equality witnesses by reflexivity in case-reduced goals. Initial diagnostic retained. No guard or limit changes.','Registration consistency passed first attempt; seed composition passed after declaring its universe explicitly. The initial diagnostic and inherited unused-simp warnings are retained. No guard or limit changes.')
s=s.replace('turn198','turn199').replace('actual caller constructor and semantic seed snapshot reads','actual guarded registration and seed snapshot consistency').replace('actual caller constructor and semantic seed snapshot state','actual guarded registration and seed snapshot consistency')
s=s.replace('Acceptance met for derived caller constructor/registration reads and same-state graph/semantic snapshot row addresses.','Acceptance met for derived native row consistency/uniqueness through actual caller construction/guarded registration and same-state seed graph/addresses.')
s=s.replace('Five roots/versioned','Eight roots/versioned').replace("'registered_new_roots':5","'registered_new_roots':8").replace("'next_lemma':'sourceRedSeqStateRegistration_snapshotConsistency'","'next_lemma':'sourceRedSeqStateRegistration_parentRootReads'")
s=s.replace('Derive actual caller constructor/registration data and bind same-state seed graph, semantic key scope and native row addresses','Derive native consistency and unique child lists from actual constructor/guarded history on the same seed graph and row addresses')
s=s.replace('Acceptance met for actual caller constructor/registration six-field state and same-state seed graph/semantic row addresses.','Acceptance met for native consistency/uniqueness through actual guarded history and same-state seed graph/semantic row addresses.')
s=s.replace('Registered five caller constructor and semantic seed snapshot roots','Registered eight guarded registration and seed consistency roots')
Path('/tmp/lnf-consistency-register.py').write_text(s)
