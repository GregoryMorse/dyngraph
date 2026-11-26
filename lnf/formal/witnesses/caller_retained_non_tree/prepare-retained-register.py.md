import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-removal-env-register.py').read_text()
s=s.replace("modules=['SourceCallerSeedRemovalEnvironment']","modules=['SourceCallerRetainedNonTreeFields','SourceCallerSeedRetainedDeletion']").replace('assert len(roots)==2','assert len(roots)==5')
closed='General native/semantic surviving-incidence lemmas derive skipped cleanup through actual removal and binder graph frames. sourceRedSeqDeletionRun_retainedNonTree_fields proves full returned-true caller tree/clock and exact graph preservation without Configuration. sourceRedSeqStateRegistration_seedRetainedDeletion_fields derives its live storage/hierarchy from actual constructor/registration/paired seed stages and composes the full caller result. No unchanged AFTER or SourceOuterMemory premise.'
domain='Actual root1 constructor, guarded registration including repeats, injective Option-V labels virtual0/root1, exact real-vertex scope/coverage and paired graph seed stages. Semantic surviving incidence: each endpoint is root or has incoming/outgoing seed edge other than the removed ordered pair. Actual full deletion caller returned true; V:Type. General theorem admits ordinary BEFORE joint memory, graph domain/reads, hierarchy, native non-tree inequality and surviving native incidence. No Configuration or desired AFTER reads.'
residual='Whole D3 review: full returned-true non-tree deletion now composes graph removal, DFS/LNF binder and skipped cleanup under explicit surviving incidence. Registration star is not a DFS Jungle for arbitrary seed graph; paired seed stages are not full accepted insertion calls. Insertion non-adoption still needs BEFORE Jungle parent/pre/post correspondence; accepted mixed histories remain. Next sourceRedSeqStateRegistration_retainedDeletion_snapshotRestore_rowDomain should reuse new full caller frames and dfsSnapshotReads_treeClockFrames to preserve six derived snapshot reads, then compose actual capture/registration/restore domains/references. Keep snapshot_binding next, then D1/D2 and repair/caller correctness; totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=s.splitlines()
for i,line in enumerate(lines):
    for k,v in [('closed',closed),('domain',domain),('residual',residual)]:
        if line.startswith(k+'='):lines[i]=k+'='+repr(v)
s='\n'.join(lines)+'\n'
s=s.replace("reader=(f/'source_caller_seed_non_tree_fields_binding.py').read_text()","reader=(f/'source_caller_seed_removal_environment_binding.py').read_text()")
s=s.replace("import source_caller_seed_outer_reads_binding as preceding','import source_caller_seed_non_tree_fields_binding as preceding","import source_caller_seed_non_tree_fields_binding as preceding','import source_caller_seed_removal_environment_binding as preceding")
s=s.replace("name = 'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json'\",\"name = 'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'","name = 'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'\",\"name = 'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'")
s=s.replace("path=FORMAL/'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'","path=FORMAL/'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'")
s=s.replace("(f/'source_caller_seed_removal_environment_binding.py').write_text(reader)","(f/'source_caller_retained_non_tree_binding.py').write_text(reader)")
s=s.replace("str(f/'source_caller_seed_removal_environment_binding.py')","str(f/'source_caller_retained_non_tree_binding.py')")
s=s.replace('caller_seed_non_tree_fields/CONTROLLER_AUDIT_BOUNDARY','caller_seed_removal_environment/CONTROLLER_AUDIT_BOUNDARY').replace("a=f/'witnesses/caller_seed_removal_environment'","a=f/'witnesses/caller_retained_non_tree'")
s=s.replace("logs=[('lnf-seed-removal-env-1.log',1,452)]","logs=[('lnf-retained-nontree-2.log',2,453)]")
s=s.replace('turn205','turn206').replace("'registered_new_roots':2","'registered_new_roots':5").replace('Two roots','Five roots')
s=s.replace('chronological removed-heap environment and whole deletion/binder frames','whole retained non-tree caller and constructor binding')
s=s.replace('chronological tuple/pred binding and whole deletion/binder frames','whole retained non-tree caller and actual constructor binding')
s=s.replace('one changed target','two changed modules')
s=s.replace("'next_lemma':'sourceRedSeqDeletionRun_retainedNonTree_fields'","'next_lemma':'sourceRedSeqStateRegistration_retainedDeletion_snapshotRestore_rowDomain'")
s=s.replace('Registered chronological deletion environment and whole/binder frame roots','Registered full retained non-tree caller and actual constructor roots')
old='Changed target passed on first focused check: chronological live tuple/pred binding after graph removal, whole DFS deletion and LNF binder frames. Existing semantic/source/storage lemmas reused; no guard/limit changes.'
s=s.replace(old,'Two changed modules passed: whole retained non-tree caller and actual constructor binding. One equality-substitution tactic fix retained; no guard/limit changes.')
Path('/tmp/lnf-retained-register.py').write_text(s)
