import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-interval-register.py').read_text()
s=s.replace("modules=['SourceCallerRegistrationIntervalOrder']","modules=['SourceRegistrationJungle','SourceCallerSeedOuterJungle','SourceCallerSeedNonAdoptingFields']").replace('assert len(roots)==10','assert len(roots)==6')
closed='sourceRegistrationIntervals_jungle constructs the structural Jungle from strict native registration rows. sourceRedSeqStateRegistration_jungle derives native parent/pre/post/reverse correspondence from actual construction. sourceRedSeqStateRegistration_seedOuterJungle binds that same Jungle to the live seeded caller and all17 reads. sourceRedSeqStateRegistration_seedNonAdopting_allFields then proves actual literal non-adopting insertion preserves every original object, tree attribute and typed subscript observation, including interval/reverse contents.'
domain='Actual root1 constructor, guarded nonzero registrations including repeats, injective semantic Option-V labels virtual0/root1, exact real-vertex coverage and paired seed graph stages. The next literal DFS insertion runs on the same tuple, graph, environment and node/address layout. Non-adoption is the exact produced native parent inequality. Jungle is the registered star; no arbitrary seed-graph Configuration DFS-validity, full accepted insertion history or mixed-history theorem is claimed. No AFTER equality/frame or SourceOuterMemory premise.'
residual='Whole D3/snapshot_binding partial: constructed native non-adopting insertion and retained non-tree deletion branches now preserve all fields; shared rejection caller/graph rollback and accepted mixed histories remain. Next sourceRedSeqStateRegistration_seedInsertion_callerEnvironment: compose the actual caller paired-add prefix and literal DFS insertion environment with the live Jungle bridge, then review the exact full D3 statement/domain. Snapshot binding remains next. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=s.splitlines()
for i,line in enumerate(lines):
    for k,v in [('closed',closed),('domain',domain),('residual',residual)]:
        if line.startswith(k+'='):lines[i]=k+'='+repr(v)
s='\n'.join(lines)+'\n'
s=s.replace("reader=(f/'source_caller_retained_deletion_snapshot_binding.py').read_text()","reader=(f/'source_caller_registration_interval_order_binding.py').read_text()")
s=s.replace("import source_caller_retained_non_tree_binding as preceding','import source_caller_retained_deletion_snapshot_binding as preceding","import source_caller_retained_deletion_snapshot_binding as preceding','import source_caller_registration_interval_order_binding as preceding")
s=s.replace("name = 'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'\",\"name = 'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json'","name = 'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json'\",\"name = 'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json'")
s=s.replace("path=FORMAL/'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json'")
s=s.replace("(f/'source_caller_registration_interval_order_binding.py').write_text(reader)","(f/'source_caller_registration_jungle_binding.py').write_text(reader)")
s=s.replace("str(f/'source_caller_registration_interval_order_binding.py')","str(f/'source_caller_registration_jungle_binding.py')")
s=s.replace('caller_retained_deletion_snapshot/CONTROLLER_AUDIT_BOUNDARY','caller_registration_interval_order/CONTROLLER_AUDIT_BOUNDARY').replace("a=f/'witnesses/caller_registration_interval_order'","a=f/'witnesses/caller_registration_jungle'")
s=s.replace("logs=[('lnf-interval-order-1.log',1,449)]","logs=[('lnf-registration-jungle-2.log',1,451),('lnf-seed-jungle-1.log',1,453),('lnf-seed-nonadopting-1.log',1,CACHE_HITS)]")
s=s.replace('turn209','turn210').replace("'registered_new_roots':10","'registered_new_roots':6").replace('Ten roots','Six roots')
s=s.replace('native registration interval ordering','constructed live Jungle and non-adopting insertion fields')
s=s.replace("'next_lemma':'sourceRegistrationIntervals_jungle'","'next_lemma':'sourceRedSeqStateRegistration_seedInsertion_callerEnvironment'")
s=s.replace("'notes':'One changed module passed first focused check, deriving native interval order through actual constructor and guarded registration; no guard/limit changes.'","'notes':'Three changed modules passed. The pure Jungle structure literal needed a syntax fix, with failed log retained; live correspondence and non-adoption passed first checks. No guard/limit changes.'")
s=s.replace('One changed target passed','Three changed targets passed').replace('one changed module','three changed modules')
s=s.replace("'acceptance':'Derive strict real-row ordering, disjointness and root bounds from actual constructor and registration writes'","'acceptance':'Construct structural Jungle from native rows; bind live caller parent/pre/post; compose actual literal non-adoption preservation'")
s=s.replace('Registered actual retained deletion snapshot/registration/restore roots','Registered constructed live Jungle and non-adopting insertion roots')
Path('/tmp/lnf-jungle-register.template').write_text(s)
