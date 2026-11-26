import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-retained-d3-register.py').read_text()
start=s.index("closed='");end=s.index('\nreader=',start)
closed='sourceRetainedD3Calls_currentOuterReads derives current caller memory/domain, original six-field native snapshot, unchanged tree object, exact chronological graph and all17 current reads at reconstructed row addresses, preserving the original semantic tree/clock. sourceRedSeqStateRegistration_d3Calls_currentOuterMemory composes actual constructor, guarded registration and paired seed with that general history and derives actual final tuple/environment operands and native memory.'
domain='Fixed semantic vertex edge updates; general initial represented tree for the history theorem. Ordinary BEFORE caller, graph, native snapshot and all17 reads only; actual chronological rejected insertion, accepted non-adopting insertion and retained non-tree deletion. Constructor specialization derives initial representation and addresses from actual runs. Graph and native row addresses may change; no desired AFTER reads or SourceOuterMemory input.'
residual='R01/D3/snapshot_binding remain partial pending whole-scope review/audit gates. D3-preserving histories now supply current all17/native representation; arbitrary adopting/tree-deleting histories require distinct D1/D2 representation correctness. Next sourceUfCapture_addNode_restore_forest: compose actual capture, complete UF add_node saved-memory/outer-snapshot frames and existing link/forest restore lemmas to derive original forest/link/parent/rank restoration, without protected AFTER premises; retain exact helper/caller and alias boundaries. General DFS/sweep/rebuild probe composition, rejection graph cleanup/direct/fallback/exception binding, D1/D2 repair/caller correctness, totality, physical/cost, sorted rebuild and both papers remain open. UF correction prepared/unapplied; original rejection witness unchanged.'
s=s[:start]+'closed='+repr(closed)+'\ndomain='+repr(domain)+'\nresidual='+repr(residual)+s[end:]
s=s.replace("modules=['SourceCallerAcceptedNonAdoptingSnapshot','SourceCallerRetainedD3History']","modules=['SourceCallerD3CurrentOuterReads','SourceCallerD3ConstructedOuterReads']")
s=s.replace('assert len(roots)==6','assert len(roots)==2')
# chain source template -> latest predecessor -> new product
s=s.replace("reader=(f/'source_caller_mixed_outer_binding.py').read_text()","reader=(f/'source_caller_retained_d3_history_binding.py').read_text()")
s=s.replace("reader.replace('import source_caller_retained_mixed_history_binding as preceding','import source_caller_mixed_outer_binding as preceding')","reader.replace('import source_caller_mixed_outer_binding as preceding','import source_caller_retained_d3_history_binding as preceding')")
s=s.replace('"name = \'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json\'","name = \'CALLER_MIXED_OUTER_SOURCE_BINDING.json\'"','"name = \'CALLER_MIXED_OUTER_SOURCE_BINDING.json\'","name = \'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json\'"')
s=s.replace('"path=FORMAL/\'CALLER_MIXED_OUTER_SOURCE_BINDING.json\'","path=FORMAL/\'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json\'"','"path=FORMAL/\'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json\'","path=FORMAL/\'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json\'"')
s=s.replace("(f/'source_caller_retained_d3_history_binding.py').write_text(reader)","(f/'source_caller_d3_current_outer_binding.py').write_text(reader)")
s=s.replace("str(f/'source_caller_retained_d3_history_binding.py'),'--write'","str(f/'source_caller_d3_current_outer_binding.py'),'--write'")
s=s.replace('witnesses/caller_mixed_outer/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/caller_retained_d3_history/CONTROLLER_AUDIT_BOUNDARY.json')
s=s.replace("a=f/'witnesses/caller_retained_d3_history'","a=f/'witnesses/caller_d3_current_outer'")
s=s.replace("['lnf-accepted-nonadopting-2.log','lnf-retained-d3-history-2.log']","['lnf-d3-current-outer-1.log','lnf-d3-constructed-outer-1.log']")
s=s.replace('Six theorem roots. Accepted non-adoption and chronological D3 history targets passed separately','Two theorem roots. General D3 current reads and actual constructed caller targets passed separately')
s=s.replace('R01 turn218 accepted non-adopting insertion and chronological D3 histories: ','R01 turn219 general and constructed current D3 outer reads: ')
s=s.replace('Acceptance met for actual accepted non-adopting insertion and chronological D3 histories.','Acceptance met for general current all17 reads and constructor/registration specialization.')
s=s.replace('Six roots/versioned binding','Two roots/versioned binding')
s=s.replace('R01 turn218: accepted non-adopting insertion and chronological D3 histories','R01 turn219: current D3 representation and whole-domain review')
s=s.replace('R01 accepted non-adopting insertions and chronological D3 histories','R01 current D3 representation and whole-domain review')
s=s.replace('Derive original native snapshot and current graph/domain/hierarchy through actual rejected insertion, accepted non-adopting insertion and non-tree deletion histories','Derive all17 current reads/native memory and actual constructor/registration binding through D3 histories without AFTER certificates')
s=s.replace("'registered_new_roots':6","'registered_new_roots':2")
s=s.replace("'next_lemma':'sourceRetainedD3Calls_currentOuterReads'","'next_lemma':'sourceUfCapture_addNode_restore_forest'")
s=s.replace('R01 turn218;','R01 turn219;').replace('Six roots/versioned binding','Two roots/versioned binding')
s=s.replace('Registered accepted non-adopting insertion and chronological D3 histories','Registered general and constructed D3 current native representation')
Path('/tmp/lnf-d3-current-register.py').write_text(s)
