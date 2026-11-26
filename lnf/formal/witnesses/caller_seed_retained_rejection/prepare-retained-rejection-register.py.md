import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-insertion-bridge-register.py').read_text()
p=p.replace("modules=['SourceCallerSeedInsertionEnvironment','SourceCallerSeedInsertionRollback']", "modules=['SourceCallerRetainedRejection','SourceCallerSeedRetainedRejection']")
closed='sourceCallerInsertionCleanupLoop_asRootDeletion identifies the actual root1 cleanup transition with the existing nonisolated cleanup proof. sourceRedSeqInsertionRun_retainedRejectedOriginalData derives full returned-false caller rollback, including actual endpoint registration/cleanup, from BEFORE presence, absent edge and root-or-incidence in either direction. sourceRedSeqStateRegistration_rejectedInsertion_retainedCleanup_snapshotReads derives every native premise from actual constructor/registration/paired seed semantics and proves shared before/after six-field payloads, original child/interval values, exact key domains, restored valid row references, tree/LNF frames and original graph memberships.'
domain='Fixed semantic vertices with injective virtual0/root1 labels, actual root1 construction, guarded registration and paired seed stages. The proposed pair is absent BEFORE; each endpoint is root or incident to an original semantic edge in either direction. Actual full SourceRedSeqInsertionRun returns false. No AFTER reads/frame/owner, cleanup-guard certificate or SourceOuterMemory premise. Saved row addresses may change; values and valid restored references are proved.'
residual='Whole D3/snapshot_binding partial. Next sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads: derive post-rejection semantic graph reads from current native registries, unchanged graph dictionary objects and restored original memberships, then compose chronological caller histories. Arbitrary accepted/mixed histories and complete all17 current-read induction remain. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=p.splitlines()
for i,line in enumerate(lines):
    if line.startswith('closed='):lines[i]='closed='+repr(closed)
    if line.startswith('domain='):lines[i]='domain='+repr(domain)
    if line.startswith('residual='):lines[i]='residual='+repr(residual)
p='\n'.join(lines)+'\n'
p=p.replace("reader=(f/'source_caller_registration_jungle_binding.py').read_text()", "reader=(f/'source_caller_seed_insertion_bridge_binding.py').read_text()")
p=p.replace("reader=reader.replace('import source_caller_registration_interval_order_binding as preceding','import source_caller_registration_jungle_binding as preceding')", "reader=reader.replace('import source_caller_registration_jungle_binding as preceding','import source_caller_seed_insertion_bridge_binding as preceding')")
p=p.replace('reader=reader.replace("name = \'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json\'","name = \'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json\'")', 'reader=reader.replace("name = \'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json\'","name = \'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json\'")')
p=p.replace('reader=reader.replace("path=FORMAL/\'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json\'","path=FORMAL/\'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json\'")', 'reader=reader.replace("path=FORMAL/\'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json\'","path=FORMAL/\'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json\'")')
p=p.replace("f/'source_caller_seed_insertion_bridge_binding.py'", "f/'source_caller_seed_retained_rejection_binding.py'")
p=p.replace("reader=(f/'source_caller_seed_retained_rejection_binding.py').read_text()", "reader=(f/'source_caller_seed_insertion_bridge_binding.py').read_text()")
p=p.replace('witnesses/caller_registration_jungle/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/caller_seed_insertion_bridge/CONTROLLER_AUDIT_BOUNDARY.json')
p=p.replace("witnesses/caller_seed_insertion_bridge'", "witnesses/caller_seed_retained_rejection'")
p=p.replace("logs=[('lnf-seed-insertion-env-1.log',1,457),('lnf-seed-rollback-1.log',1,458)]", "logs=[('lnf-retained-rejection-1.log',1,329),('lnf-seed-retained-rejection-2.log',1,461)]")
p=p.replace('Two changed modules passed their first focused checks; three theorem roots.', 'Two changed modules passed; constructor row-witness equalities needed two rfl fixes, with failed log preserved.')
p=p.replace('turn211','turn212').replace('constructed paired insertion, snapshot and rollback bridge','complete retained-endpoint rejected caller and snapshot rows')
p=p.replace('sourceRedSeqStateRegistration_rejectedInsertion_retainedCleanup_snapshotReads\',\'audited_rows_unchanged', 'sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads\',\'audited_rows_unchanged')
p=p.replace('Bind actual paired-add and snapshot prefix to non-adoption fields; derive native absence guards and six-part rejection restore with exact domains','Derive complete returned-false caller cleanup from BEFORE semantic incidence; prove native six-field snapshot recovery and exact constructed row domains/references')
Path('/tmp/lnf-retained-rejection-register.py').write_text(p)
