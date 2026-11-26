import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import re
s=Path('/tmp/lnf-consistency-register.py').read_text()
s=s.replace("modules=['SourceCallerRegistrationConsistency','SourceCallerSeedSnapshotConsistency']","modules=['SourceCallerRegistrationParentRoot','SourceCallerSeedParentRootReads']").replace('assert len(roots)==8','assert len(roots)==12')
closed='Actual constructor and guarded registration derive native parent zero = None and every present nonzero parent = integer zero, preserving six-field reads, consistency, uniqueness and exact key scope. Same-state seed composition now derives semantic virtual-root-star parent reads, parent dictionary typing, root-nil/only-root and disabled-depth field typing without initial or AFTER correctness certificates.'
domain='Live BEFORE storage, nonzero constructor root, actual caller constructor and nonzero guarded registrations including repeats. Semantic seed branch: root1, injective Option-V labels with virtual0/root1, exact real-vertex coverage/scope and actual chronological paired graph-add stages. No desired AFTER reads/owners or SourceOuterMemory; registered star parent semantics do not assert DFS-Jungle validity for arbitrary seed edges.'
residual='Next sourceRedSeqStateRegistration_childValues: derive that every actual child-row value is an integer label of a registered real vertex from initial empty rows and exact fresh registration root appends, then decode ordered child rows on the same injective semantic labels and bind encoded consistency/uniqueness with the proved parent reads. Interval/reverse semantic clock correspondence and actual accepted mixed legal histories remain for whole R01/D3/snapshot review. Existing first-five history reads and literal all17 roots remain reusable. D1/D2, accepted repair/caller/totality/physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
for key,value in [('closed',closed),('domain',domain),('residual',residual)]:s=re.sub(r'^'+key+r'=.*$',key+'='+repr(value),s,count=1,flags=re.M)
a=s.index('reader=');b=s.index('observed=json.loads',a)
s=s[:a]+'''reader=(f/'source_caller_registration_consistency_binding.py').read_text()
reader=reader.replace('import source_caller_seed_snapshot_reads_binding as preceding','import source_caller_registration_consistency_binding as preceding')
reader=reader.replace("name = 'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json'","name = 'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for actual guarded caller registration consistency and seed rows.','Versioned binding for actual registration parent/root reads and semantic seed parent values.')
reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_caller_registration_parent_root_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_registration_parent_root_binding.py'),'--write'],check=True)
'''+s[b:]
s=s.replace('witnesses/caller_seed_snapshot_reads/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/caller_registration_consistency/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/caller_registration_consistency'","a=f/'witnesses/caller_registration_parent_root'")
s=s.replace("logs=[('lnf-registration-consistency-1.log',1,441),('lnf-seed-consistency-2.log',1,443)]","logs=[('lnf-registration-parent-root-1.log',1,444),('lnf-seed-parent-root-1.log',1,445)]")
a=s.index("failed='lnf-seed-consistency-1.log'");b=s.index('for name,compiled,hits in logs:',a);s=s[:a]+s[b:]
s=s.replace('Registration consistency passed first attempt; seed composition passed after declaring its universe explicitly. The initial diagnostic and inherited unused-simp warnings are retained. No guard or limit changes.','Both changed targets passed their first focused check. Native parent update and existing snapshot/frame lemmas reused; no guard or limit changes.')
s=s.replace('turn199','turn200').replace('actual guarded registration and seed snapshot consistency','actual registration parent/root reads and semantic seed parents')
s=s.replace('Acceptance met for derived native row consistency/uniqueness through actual caller construction/guarded registration and same-state seed graph/addresses.','Acceptance met for derived exact native/semantic parent reads, root clauses and disabled-depth typing through actual constructor/guarded registration and seed stages.')
s=s.replace('Eight roots/versioned','Twelve roots/versioned').replace("'registered_new_roots':8","'registered_new_roots':12").replace("'next_lemma':'sourceRedSeqStateRegistration_parentRootReads'","'next_lemma':'sourceRedSeqStateRegistration_childValues'")
s=s.replace('Derive native consistency and unique child lists from actual constructor/guarded history on the same seed graph and row addresses','Derive native parent values, semantic parent reads, root-nil/only-root and depth typing on the same actual seeded caller layout')
s=s.replace('Acceptance met for native consistency/uniqueness through actual guarded history and same-state seed graph/semantic row addresses.','Acceptance met for exact native/semantic parent reads, root-nil/only-root and depth typing on the same actual seeded layout.')
s=s.replace('Registered eight guarded registration and seed consistency roots','Registered twelve actual registration parent/root and semantic seed parent roots')
Path('/tmp/lnf-parent-root-register.py').write_text(s)
