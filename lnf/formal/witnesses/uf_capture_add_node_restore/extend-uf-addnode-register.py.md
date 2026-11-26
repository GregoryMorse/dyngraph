import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-uf-addnode-register.py');s=p.read_text()
s=s.replace("modules=['SourceUfCaptureAddNodeRestore']","modules=['SourceUfCaptureAddNodeRestore','SourceUfAddNodeOperationsRestore']").replace('assert len(roots)==2','assert len(roots)==3')
s=s.replace('every original forest item.', 'every original forest item. sourceUfCapture_addNode_operations_restore_forest extends the result through intervening actual UF find/union operations using dictionary/array frames.')
s=s.replace('Next sourceUfCapture_addNode_operations_restore_forest: transport derived saved forest dictionary/list/rows through actual SourceUfOperationsRun using existing dictionary/array frames, then reuse restore composition; retain original reference/order and every old parent/rank.', 'Next sourceUfCaller_registrationProbeSavedMemory: bind the actual endpoint registration guards and two endpoint source order; derive protected snapshot contents/owners from capture and complete add_node frames for each taken branch, without desired AFTER facts. Then extend through the actual DFS/sweep probe and full restore helper order.')
s=s.replace("['lnf-uf-capture-addnode-restore-2.log']","['lnf-uf-capture-addnode-restore-2.log','lnf-uf-addnode-operations-restore-1.log']")
s=s.replace('One changed module passed','Two changed modules passed').replace('Two theorem roots.','Three theorem roots.').replace('One changed target passed','Two changed targets passed').replace('Two roots/versioned','Three roots/versioned').replace("'registered_new_roots':2","'registered_new_roots':3").replace("'next_lemma':'sourceUfCapture_addNode_operations_restore_forest'","'next_lemma':'sourceUfCaller_registrationProbeSavedMemory'").replace('one changed module','two changed modules')
p.write_text(s)
