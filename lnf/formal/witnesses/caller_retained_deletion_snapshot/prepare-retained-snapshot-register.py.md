import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-retained-register.py').read_text()
s=s.replace("modules=['SourceCallerRetainedNonTreeFields','SourceCallerSeedRetainedDeletion']","modules=['SourceCallerRetainedDeletionSnapshot']").replace('assert len(roots)==5','assert len(roots)==2')
closed='sourceRedSeqStateRegistration_retainedDeletion_snapshotReads derives the same six native snapshot fields through the actual constructed full retained deletion caller. sourceRedSeqStateRegistration_retainedDeletion_snapshotRestore_rowDomain composes next actual capture, native registration and six-part restore, deriving saved payload contents, literal tuple, exact key domains and child/interval array references. No saved-content certificate, AFTER reads/frame or SourceOuterMemory premise.'
domain='Actual root1 constructor, guarded registration including repeats, injective Option-V labels virtual0/root1 and exact real-vertex scope/coverage, paired graph seed stages. Full actual returned-true non-tree deletion with surviving semantic endpoint incidence. Next actual DFS capture, native registration probe and restore share the same caller addresses and original payload. Valid restored row references are derived; identity with pre-capture row addresses is not claimed. Later probe labels are native Int registration inputs, not an added semantic vertex API theorem.'
residual='Whole D3/snapshot_binding partial: constructed retained-deletion capture/registration/restore branch closed, shared rejection caller and graph rollback plus accepted mixed histories remain. Insertion non-adoption still needs BEFORE Jungle parent/pre/post correspondence. Next sourceCallerInsertionRegisterLoop_registrationIntervalOrder: strengthen the native snapshot invariant with strict real-row disjointness and virtual-root bounds, induct on actual guarded registrations using sourceCallerAddNodeDfs_clockData/frontier, then build the corresponding Jungle on the live caller layout. No offline rebuild rebinding. Snapshot caller binding stays next; D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=s.splitlines()
for i,line in enumerate(lines):
    for k,v in [('closed',closed),('domain',domain),('residual',residual)]:
        if line.startswith(k+'='):lines[i]=k+'='+repr(v)
s='\n'.join(lines)+'\n'
s=s.replace("reader=(f/'source_caller_seed_removal_environment_binding.py').read_text()","reader=(f/'source_caller_retained_non_tree_binding.py').read_text()")
s=s.replace("import source_caller_seed_non_tree_fields_binding as preceding','import source_caller_seed_removal_environment_binding as preceding","import source_caller_seed_removal_environment_binding as preceding','import source_caller_retained_non_tree_binding as preceding")
s=s.replace("name = 'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'\",\"name = 'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'","name = 'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'\",\"name = 'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'")
s=s.replace("path=FORMAL/'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'","path=FORMAL/'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json'")
s=s.replace("(f/'source_caller_retained_non_tree_binding.py').write_text(reader)","(f/'source_caller_retained_deletion_snapshot_binding.py').write_text(reader)")
s=s.replace("str(f/'source_caller_retained_non_tree_binding.py')","str(f/'source_caller_retained_deletion_snapshot_binding.py')")
s=s.replace('caller_seed_removal_environment/CONTROLLER_AUDIT_BOUNDARY','caller_retained_non_tree/CONTROLLER_AUDIT_BOUNDARY').replace("a=f/'witnesses/caller_retained_non_tree'","a=f/'witnesses/caller_retained_deletion_snapshot'")
s=s.replace("logs=[('lnf-retained-nontree-2.log',2,453)]","logs=[('lnf-retained-snapshot-1.log',1,487)]")
s=s.replace('turn206','turn207').replace("'registered_new_roots':5","'registered_new_roots':2").replace('Five roots','Two roots')
s=s.replace('whole retained non-tree caller and constructor binding','retained deletion snapshot/registration/restore domains')
s=s.replace('whole retained non-tree caller and actual constructor binding','retained deletion snapshot/registration/restore domains')
s=s.replace('two changed modules','one changed module')
s=s.replace("'next_lemma':'sourceRedSeqStateRegistration_retainedDeletion_snapshotRestore_rowDomain'","'next_lemma':'sourceCallerInsertionRegisterLoop_registrationIntervalOrder'")
s=s.replace('Registered full retained non-tree caller and actual constructor roots','Registered actual retained deletion snapshot/registration/restore roots')
s=s.replace('Two changed modules passed: whole retained non-tree caller and actual constructor binding. One equality-substitution tactic fix retained; no guard/limit changes.','Changed module passed first focused check: actual retained deletion snapshot/registration/restore contents, domains and references. Existing field/row lemmas reused; no guard/limit changes.')
Path('/tmp/lnf-retained-snapshot-register.py').write_text(s)
