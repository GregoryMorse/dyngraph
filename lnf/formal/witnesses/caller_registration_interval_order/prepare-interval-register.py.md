import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-retained-snapshot-register.py').read_text()
s=s.replace("modules=['SourceCallerRetainedDeletionSnapshot']","modules=['SourceCallerRegistrationIntervalOrder']").replace('assert len(roots)==2','assert len(roots)==10')
closed='sourceCallerInsertionRegisterLoop_registrationIntervalOrder derives native strict real-row intervals, pairwise sibling disjointness and enclosing virtual-root bounds through the actual guarded loop, including present-label branches. sourceRedSeqStateRegistration_registrationIntervalOrder derives the strengthened invariant from actual construction. Existing row, parent, child-value and reverse-shape clauses are retained; no desired AFTER payload or SourceOuterMemory premise.'
domain='Actual native root constructor with nonzero root, fresh guarded registration for nonzero labels and repeated labels taking the present branch. Six native snapshot reads and their exact registration domains are preserved alongside the derived order. Every nonvirtual row lies strictly inside the virtual interval; distinct nonvirtual rows are strictly disjoint. These are constructor/registration facts for building the fixed-vertex edge-update model, not arbitrary mixed edge histories or graph DFS-validity.'
residual='Whole D3 and snapshot_binding remain partial. Next sourceRegistrationIntervals_jungle: use derived natural clock rows, strict disjointness and registration parent-star shape to construct Jungle and prove its parent/pre/post correspondence on the live caller layout. Then compose actual non-adopting insertion field preservation. Shared rejection caller/graph rollback and accepted mixed histories remain. Snapshot binding stays next; D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
lines=s.splitlines()
for i,line in enumerate(lines):
    for k,v in [('closed',closed),('domain',domain),('residual',residual)]:
        if line.startswith(k+'='):lines[i]=k+'='+repr(v)
s='\n'.join(lines)+'\n'
s=s.replace("reader=(f/'source_caller_retained_non_tree_binding.py').read_text()","reader=(f/'source_caller_retained_deletion_snapshot_binding.py').read_text()")
s=s.replace("import source_caller_seed_removal_environment_binding as preceding','import source_caller_retained_non_tree_binding as preceding","import source_caller_retained_non_tree_binding as preceding','import source_caller_retained_deletion_snapshot_binding as preceding")
s=s.replace("name = 'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'\",\"name = 'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'","name = 'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'\",\"name = 'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json'")
s=s.replace("path=FORMAL/'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json'","path=FORMAL/'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json'\",\"path=FORMAL/'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json'")
s=s.replace("(f/'source_caller_retained_deletion_snapshot_binding.py').write_text(reader)","(f/'source_caller_registration_interval_order_binding.py').write_text(reader)")
s=s.replace("str(f/'source_caller_retained_deletion_snapshot_binding.py')","str(f/'source_caller_registration_interval_order_binding.py')")
s=s.replace('caller_retained_non_tree/CONTROLLER_AUDIT_BOUNDARY','caller_retained_deletion_snapshot/CONTROLLER_AUDIT_BOUNDARY').replace("a=f/'witnesses/caller_retained_deletion_snapshot'","a=f/'witnesses/caller_registration_interval_order'")
s=s.replace("logs=[('lnf-retained-snapshot-1.log',1,487)]","logs=[('lnf-interval-order-1.log',1,449)]")
s=s.replace('turn207','turn209').replace("'registered_new_roots':2","'registered_new_roots':10").replace('Two roots','Ten roots')
s=s.replace('retained deletion snapshot/registration/restore domains','native registration interval ordering')
s=s.replace("'next_lemma':'sourceCallerInsertionRegisterLoop_registrationIntervalOrder'","'next_lemma':'sourceRegistrationIntervals_jungle'")
s=s.replace("'notes':'Two changed modules passed: native registration interval ordering. One equality-substitution tactic fix retained; no guard/limit changes.'","'notes':'One changed module passed first focused check, deriving native interval order through actual constructor and guarded registration; no guard/limit changes.'")
s=s.replace("'acceptance':'Derive actual graph removal and native literal deletion field preservation'","'acceptance':'Derive strict real-row ordering, disjointness and root bounds from actual constructor and registration writes'")
Path('/tmp/lnf-interval-register.py').write_text(s)
