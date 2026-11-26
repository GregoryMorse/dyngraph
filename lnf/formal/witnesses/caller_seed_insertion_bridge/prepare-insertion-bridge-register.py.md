import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-jungle-register.py').read_text()
p=p.replace("modules=['SourceRegistrationJungle','SourceCallerSeedOuterJungle','SourceCallerSeedNonAdoptingFields']", "modules=['SourceCallerSeedInsertionEnvironment','SourceCallerSeedInsertionRollback']")
p=p.replace('assert len(roots)==6','assert len(roots)==3')
closed='sourceRedSeqStateRegistration_seedInsertion_callerEnvironment derives the live Jungle, all17 outer reads and caller environment through actual paired add and snapshot capture, then preserves every DFS field under native non-adoption. sourceCallerGraphInputReads_absentEdge derives both native absence guards from BEFORE semantic edge absence. sourceRedSeqStateRegistration_seedInsertion_rollbackData composes actual failed probe, six-part restore, crosscheck and paired withdrawal: six payloads, tree attributes, LNF state, graph dictionaries, originally owned graph memberships, row domains and restored row references.'
domain='Actual root1 construction, guarded registrations, injective virtual0/root1 labels and exact fixed semantic vertex coverage, followed by paired seed edges. Native parent inequality selects non-adoption. Graph membership restoration requires ordinary BEFORE semantic edge absence. Rollback row addresses may change; saved row values and valid references are proved. No desired AFTER equality, guard/frame certificate or SourceOuterMemory premise.'
residual='Whole D3/snapshot_binding partial. Next sourceRedSeqStateRegistration_rejectedInsertion_retainedCleanup_snapshotReads: derive BEFORE endpoint presence/incoming incidence from seeded graph reads, apply sourceRedSeqInsertionRun_existingRejectedOriginalData and bind constructed snapshot domains, including actual endpoint cleanup. Review whole D3 domain before extending to arbitrary accepted or mixed histories. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=p.splitlines()
for i,line in enumerate(lines):
    if line.startswith('closed='): lines[i]='closed='+repr(closed)
    if line.startswith('domain='): lines[i]='domain='+repr(domain)
    if line.startswith('residual='): lines[i]='residual='+repr(residual)
p='\n'.join(lines)+'\n'
p=p.replace("reader=(f/'source_caller_registration_interval_order_binding.py').read_text()", "reader=(f/'source_caller_registration_jungle_binding.py').read_text()")
p=p.replace("reader=reader.replace('import source_caller_retained_deletion_snapshot_binding as preceding','import source_caller_registration_interval_order_binding as preceding')", "reader=reader.replace('import source_caller_registration_interval_order_binding as preceding','import source_caller_registration_jungle_binding as preceding')")
p=p.replace('CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json','CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json')
# The predecessor name replacement must keep old Jungle as predecessor, new Insertion as product.
p=p.replace('reader=reader.replace("name = \'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json\'","name = \'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json\'")', 'reader=reader.replace("name = \'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json\'","name = \'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json\'")')
p=p.replace('reader=reader.replace("path=FORMAL/\'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json\'","path=FORMAL/\'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json\'")','reader=reader.replace("path=FORMAL/\'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json\'","path=FORMAL/\'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json\'")')
p=p.replace("f/'source_caller_registration_jungle_binding.py'", "f/'source_caller_seed_insertion_bridge_binding.py'")
# Restore the reader input after changing output paths.
p=p.replace("reader=(f/'source_caller_seed_insertion_bridge_binding.py').read_text()", "reader=(f/'source_caller_registration_jungle_binding.py').read_text()")
p=p.replace('witnesses/caller_registration_interval_order/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/caller_registration_jungle/CONTROLLER_AUDIT_BOUNDARY.json')
p=p.replace('witnesses/caller_registration_jungle\'','witnesses/caller_seed_insertion_bridge\'')
p=p.replace("logs=[('lnf-registration-jungle-2.log',1,451),('lnf-seed-jungle-1.log',1,453),('lnf-seed-nonadopting-1.log',1,454)]", "logs=[('lnf-seed-insertion-env-1.log',1,457),('lnf-seed-rollback-1.log',1,458)]")
p=p.replace('Three changed modules passed. The pure Jungle structure literal needed a syntax fix, with failed log retained; live correspondence and non-adoption passed first checks.','Two changed modules passed their first focused checks; three theorem roots.')
p=p.replace('turn210','turn211').replace('constructed live Jungle and non-adopting insertion fields','constructed paired insertion, snapshot and rollback bridge')
p=p.replace('Three changed targets','Two changed targets').replace('three changed modules','two changed modules').replace('Six roots','Three roots').replace("'registered_new_roots':6", "'registered_new_roots':3")
p=p.replace('sourceRedSeqStateRegistration_seedInsertion_callerEnvironment\',\'audited_rows_unchanged', 'sourceRedSeqStateRegistration_rejectedInsertion_retainedCleanup_snapshotReads\',\'audited_rows_unchanged')
p=p.replace('Construct structural Jungle from native rows; bind live caller parent/pre/post; compose actual literal non-adoption preservation','Bind actual paired-add and snapshot prefix to non-adoption fields; derive native absence guards and six-part rejection restore with exact domains')
Path('/tmp/lnf-insertion-bridge-register.py').write_text(p)
