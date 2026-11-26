import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-retained-rejection-register.py').read_text()
p=p.replace("modules=['SourceCallerRetainedRejection','SourceCallerSeedRetainedRejection']", "modules=['SourceCallerRejectedGraphInput','SourceCallerRejectedGraphHistory']")
p=p.replace('assert len(roots)==3','assert len(roots)==4')
closed='sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads derives current native semantic graph reads from the complete returned-false caller, reusing restored memberships and the actual integer graph domain without assuming set order unchanged. sourceCallerGraphInputReads_retainedRejected derives its native presence, absence and retained-incidence premises from BEFORE semantic graph reads. sourceRetainedRejectedCalls_semanticGraphInputReads inducts over actual chronological rejected calls. sourceRedSeqStateRegistration_rejectedCalls_semanticGraphInputReads binds that history to the actual constructor, registration, paired seed graph and exact semantic labels/addresses.'
domain='Fixed semantic vertices; complete returned-false insertion calls whose proposed pair is absent in the original graph and whose endpoints are root1 or incident to an original edge in either direction. Semantic graph rows may enumerate in a different native order after rejection. Root1 actual construction, guarded registrations and paired seed stages supply the initial memory/domain/graph layout. No AFTER reads, inverse-label oracle, unchanged set-order equality or SourceOuterMemory premise. Arbitrary accepted and mixed histories are not claimed.'
residual='Whole D3/snapshot_binding partial. Next dfsSnapshotReads_payload_unique: derive equality of all six saved payloads from native read functionality, then sourceRetainedRejectedCalls_snapshotReads transports the original constructor payload and exact row domains through chronological rejected calls. Complete all17 induction and arbitrary accepted/mixed histories remain. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=p.splitlines()
for i,line in enumerate(lines):
    if line.startswith('closed='):lines[i]='closed='+repr(closed)
    if line.startswith('domain='):lines[i]='domain='+repr(domain)
    if line.startswith('residual='):lines[i]='residual='+repr(residual)
    if line.startswith('logs='):lines[i]="match=re.search(r'Build: (\\d+) compiled, (\\d+) exact cache hits\\.',Path('/tmp/lnf-rejected-graph-history-2.log').read_text());assert match\nlogs=[('lnf-rejected-graph-history-2.log',int(match[1]),int(match[2]))]"
p='\n'.join(lines)+'\n'
p=p.replace("reader=(f/'source_caller_seed_insertion_bridge_binding.py').read_text()", "reader=(f/'source_caller_seed_retained_rejection_binding.py').read_text()")
p=p.replace("reader=reader.replace('import source_caller_registration_jungle_binding as preceding','import source_caller_seed_insertion_bridge_binding as preceding')", "reader=reader.replace('import source_caller_seed_insertion_bridge_binding as preceding','import source_caller_seed_retained_rejection_binding as preceding')")
p=p.replace('reader=reader.replace("name = \'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json\'","name = \'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json\'")', 'reader=reader.replace("name = \'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json\'","name = \'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json\'")')
p=p.replace('reader=reader.replace("path=FORMAL/\'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json\'","path=FORMAL/\'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json\'")', 'reader=reader.replace("path=FORMAL/\'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json\'","path=FORMAL/\'CALLER_REJECTED_GRAPH_HISTORY_SOURCE_BINDING.json\'")')
p=p.replace("f/'source_caller_seed_retained_rejection_binding.py'", "f/'source_caller_rejected_graph_history_binding.py'")
p=p.replace("reader=(f/'source_caller_rejected_graph_history_binding.py').read_text()", "reader=(f/'source_caller_seed_retained_rejection_binding.py').read_text()")
p=p.replace('witnesses/caller_seed_insertion_bridge/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/caller_seed_retained_rejection/CONTROLLER_AUDIT_BOUNDARY.json')
p=p.replace("witnesses/caller_seed_retained_rejection'", "witnesses/caller_rejected_graph_history'")
p=p.replace('Two changed modules passed; constructor row-witness equalities needed two rfl fixes, with failed log preserved.', 'Two changed modules passed after a dictionaryTyped field-name fix and an explicit absent-edge lemma import. Generic theorem compiled in the prior composed check and reused exactly by the final passing history check; failed logs retained. Four theorem roots.')
p=p.replace('turn212','turn213').replace('complete retained-endpoint rejected caller and snapshot rows','current semantic graph and chronological rejected-call history')
p=p.replace('Three roots','Four roots').replace("'registered_new_roots':3", "'registered_new_roots':4")
p=p.replace('sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads\',\'audited_rows_unchanged', 'dfsSnapshotReads_payload_unique\',\'audited_rows_unchanged')
p=p.replace('Derive complete returned-false caller cleanup from BEFORE semantic incidence; prove native six-field snapshot recovery and exact constructed row domains/references','Derive current native semantic graph after rejection and induct over actual chronological rejected calls from constructor/registration/seed')
Path('/tmp/lnf-rejected-graph-register.py').write_text(p)
