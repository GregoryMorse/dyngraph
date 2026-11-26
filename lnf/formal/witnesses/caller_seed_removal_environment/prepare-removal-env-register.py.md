import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-nontree-register.py').read_text()
s=s.replace("modules=['SourceCallerSeedNonTreeFields']","modules=['SourceCallerSeedRemovalEnvironment']").replace('assert len(roots)==1','assert len(roots)==2')
closed='sourceCallerEdgeRun_outerCallEnvironment proves live tuple operands reevaluate to the same environment after actual graph edits. sourceRedSeqStateRegistration_seedRemoval_deletionEnvironment derives that binding at the removed heap, binds pred to actual caller.predecessors, and composes actual whole DFS deletion and LNF binder to prove joint caller memory, graph payload, owned tree and clock payload frames. No desired AFTER reads or SourceOuterMemory input.'
domain='Live original storage; actual root1 constructor, guarded registration including repeats, injective Option-V labels virtual0/root1, exact real-vertex coverage/scope, paired graph-add seed stages then actual paired edge removal; real endpoints. Main binder theorem V:Type. Registration star parent yields native non-tree guard. Whole deletion/binder executions required; startup controls and future addresses remain parameters. Cleanup/full caller excluded.'
residual='Whole D3 remains partial: insertion needs BEFORE Jungle parent/pre/post correspondence; decoded registration star is not a DFS Jungle for arbitrary seed edges. Full caller deletion cleanup can remove isolated nodes, so fixed-vertex scope needs retained endpoint incidence or the existing rooted Configuration argument. Next sourceRedSeqDeletionRun_retainedNonTree_fields should reuse the derived whole/binder frames, semantic graph edge-removal matching and actual cleanup guard to prove no cleanup from current graph endpoint incidence. Accepted mixed histories and semantic correctness remain. Snapshot_binding next; D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=s.splitlines()
for i,line in enumerate(lines):
    for k,v in [('closed',closed),('domain',domain),('residual',residual)]:
        if line.startswith(k+'='):lines[i]=k+'='+repr(v)
s='\n'.join(lines)+'\n'
s=s.replace("reader=(f/'source_caller_seed_outer_reads_binding.py').read_text()","reader=(f/'source_caller_seed_non_tree_fields_binding.py').read_text()")
s=s.replace("import source_caller_registration_child_values_binding as preceding','import source_caller_seed_outer_reads_binding as preceding","import source_caller_seed_outer_reads_binding as preceding','import source_caller_seed_non_tree_fields_binding as preceding")
s=s.replace("name = 'CALLER_REGISTRATION_CHILD_VALUES_SOURCE_BINDING.json'\",\"name = 'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json'","name = 'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json'\",\"name = 'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'")
s=s.replace("path=FORMAL/'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'","path=FORMAL/'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'")
s=s.replace("(f/'source_caller_seed_non_tree_fields_binding.py').write_text(reader)","(f/'source_caller_seed_removal_environment_binding.py').write_text(reader)")
s=s.replace("str(f/'source_caller_seed_non_tree_fields_binding.py')","str(f/'source_caller_seed_removal_environment_binding.py')")
s=s.replace('caller_seed_outer_reads/CONTROLLER_AUDIT_BOUNDARY','caller_seed_non_tree_fields/CONTROLLER_AUDIT_BOUNDARY').replace("a=f/'witnesses/caller_seed_non_tree_fields'","a=f/'witnesses/caller_seed_removal_environment'")
s=s.replace("logs=[('lnf-seed-nontree-2.log',1,451)]","logs=[('lnf-seed-removal-env-1.log',1,452)]")
s=s.replace('turn204','turn205').replace("'registered_new_roots':1","'registered_new_roots':2").replace('One root','Two roots')
s=s.replace('constructed seed graph removal and literal non-tree deletion fields','chronological removed-heap environment and whole deletion/binder frames')
s=s.replace('actual graph removal and native non-tree literal deletion field preservation','chronological tuple/pred binding and whole deletion/binder frames')
s=s.replace('actual graph removal and literal native non-tree deletion field preservation','chronological tuple/pred binding and whole deletion/binder frames')
s=s.replace("'next_lemma':'sourceRedSeqStateRegistration_seedRemoval_deletionEnvironment'","'next_lemma':'sourceRedSeqDeletionRun_retainedNonTree_fields'")
s=s.replace('Registered actual seed graph removal and non-tree deletion root','Registered chronological deletion environment and whole/binder frame roots')
Path('/tmp/lnf-removal-env-register.py').write_text(s)
