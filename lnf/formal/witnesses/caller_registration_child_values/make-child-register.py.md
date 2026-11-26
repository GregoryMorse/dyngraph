import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-parent-root-register.py').read_text()
p=p.replace("modules=['SourceCallerRegistrationParentRoot','SourceCallerSeedParentRootReads']","modules=['SourceCallerRegistrationChildValues','SourceCallerSeedChildReads']")
closed='Actual constructor and guarded registration derive that every native child-row value is an integer label of a registered real vertex. Exact semantic scope then decodes ordered rows on the same seeded heap and proves their uniqueness and consistency with the derived virtual-root-star parents, retaining native six-field reads, parent/root clauses, graph bindings and actual row addresses.'
domain='Live BEFORE storage, nonzero constructor root, actual constructor and nonzero guarded registrations including repeats. Semantic seed branch: root1, injective Option-V labels with virtual0/root1, exact real-vertex coverage/scope and actual chronological paired graph-add stages. No desired AFTER reads, child encoding or SourceOuterMemory; registration-star semantics do not assert DFS-Jungle validity for arbitrary seed edges.'
residual='Next sourceRedSeqStateRegistration_clockShape: derive exact native registration interval/reverse values from initial frontier and actual fresh-node updates, then compose same-state semantic interval/reverse reads. Review all17 constructor/legal-history clauses before any further layer. Actual accepted mixed legal histories and semantic clock correspondence remain for whole R01/D3/snapshot. D1/D2, accepted repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=p.splitlines()
for i,line in enumerate(lines):
    if line.startswith('closed='):lines[i]='closed='+repr(closed)
    if line.startswith('domain='):lines[i]='domain='+repr(domain)
    if line.startswith('residual='):lines[i]='residual='+repr(residual)
p='\n'.join(lines)+'\n'
# Shift version chain one link; preserve ancestor AST/hash guards.
p=p.replace("reader=(f/'source_caller_registration_consistency_binding.py').read_text()","reader=(f/'source_caller_registration_parent_root_binding.py').read_text()")
p=p.replace("reader=reader.replace('import source_caller_seed_snapshot_reads_binding as preceding','import source_caller_registration_consistency_binding as preceding')","reader=reader.replace('import source_caller_registration_consistency_binding as preceding','import source_caller_registration_parent_root_binding as preceding')")
p=p.replace("reader=reader.replace(\"name = 'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json'\",\"name = 'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'\")","reader=reader.replace(\"name = 'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'\",\"name = 'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json'\")")
p=p.replace("reader=reader.replace(\"path=FORMAL/'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json'\")","reader=reader.replace(\"path=FORMAL/'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_REGISTRATION_CHILD_VALUES_SOURCE_BINDING.json'\")")
p=p.replace("reader=reader.replace('Versioned binding for actual guarded caller registration consistency and seed rows.','Versioned binding for actual registration parent/root reads and semantic seed parent values.')","reader=reader.replace('Versioned binding for actual registration parent/root reads and semantic seed parent values.','Versioned binding for actual child-value range and ordered semantic seed child rows.')")
p=p.replace("(f/'source_caller_registration_parent_root_binding.py').write_text(reader)","(f/'source_caller_registration_child_values_binding.py').write_text(reader)")
p=p.replace("str(f/'source_caller_registration_parent_root_binding.py')","str(f/'source_caller_registration_child_values_binding.py')")
p=p.replace("a=f/'witnesses/caller_registration_parent_root'","a=f/'witnesses/caller_registration_child_values'")
p=p.replace("witnesses/caller_registration_consistency/CONTROLLER_AUDIT_BOUNDARY.json","witnesses/caller_registration_parent_root/CONTROLLER_AUDIT_BOUNDARY.json")
p=p.replace("logs=[('lnf-registration-parent-root-1.log',1,444),('lnf-seed-parent-root-1.log',1,445)]","logs=[('lnf-registration-child-values-2.log',1,446),('lnf-seed-child-reads-2.log',1,447)]")
p=p.replace("'Both changed targets passed their first focused check. Native parent update and existing snapshot/frame lemmas reused; no guard or limit changes.'","'Both changed targets passed after concrete tactic fixes. Initial failures retained; exact registration data and snapshot/frame lemmas reused; no guard or limit changes.'")
p=p.replace('turn200','turn201').replace('actual registration parent/root reads and semantic seed parents','actual child-value range and ordered semantic seed rows')
p=p.replace('Acceptance met for derived exact native/semantic parent reads, root clauses and disabled-depth typing through actual constructor/guarded registration and seed stages.','Acceptance met for derived native child-value range, ordered semantic rows and parent consistency/uniqueness on the same actual seeded heap.')
p=p.replace('Acceptance met for exact native/semantic parent reads, root-nil/only-root and depth typing on the same actual seeded layout.','Acceptance met for native child-value range, ordered semantic rows and parent consistency/uniqueness on the same actual seeded layout.')
p=p.replace('Derive native parent values, semantic parent reads, root-nil/only-root and depth typing on the same actual seeded caller layout','Derive native child-value range, ordered semantic rows and parent consistency/uniqueness on the same actual seeded caller layout')
p=p.replace("'sourceRedSeqStateRegistration_childValues'","'sourceRedSeqStateRegistration_clockShape'")
p=p.replace('Registered twelve actual registration parent/root and semantic seed parent roots; Goal active.','Registered twelve native child-value and ordered semantic seed row roots; Goal active.')
Path('/tmp/lnf-child-register.py').write_text(p)
