import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-uf-normalized-register.py').read_text()
p=p.replace("modules=['SourceUfNormalizedRows','SourceUfHelperNormalizedRows']","modules=['SourceUfRejectGraphCleanup','SourceUfRejectCallerInputs']").replace('assert len(roots)==3','assert len(roots)==5')
closed='Five roots bind the independent conditional reject discards in source order and prove native non-set/owner frames, maintained storage and all seven saved-input clauses. Actual capture/registration/edge/DFS/dry-call composition derives cleanup output inputs without an AFTER graph registry or unchanged heap premise.'
domain='Prepared unapplied correction; fixed-vertex scope, empty newly_added cleanup; finite normal native runs. Recorded had_succ/had_pred booleans parameterize both skip/discard cases independently. The actual caller root retains original maintained graph/DFS storage, loop/self roles, lp attributes distinct from self, forest role72, original payload/item typing and actual capture/registration/add/DFS/dry-call/cleanup runs. No desired AFTER reads, unchanged probe, content oracle or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryReject_restoreHelper_observations: factor the normal-helper proof over an actual cleanup prefix, using derived saved inputs and transporting original receiver/row domains through the native non-set frame; do not synthesize an unchanged dry-call state. Bind recorded guards to original membership and fixed-vertex newly_added emptiness, then rejection counter/return behavior. Original forest coverage, chronological DSU role71/entry, Jungle/graph/read/self/operand/semantic-node layout, fallback/rebuild/all rejection branches, D1/D2, repair/caller, totality and physical/cost remain open. Witness/proofs retained; correction prepared/unapplied.'
lines=p.splitlines()
for i,l in enumerate(lines):
 if l.startswith('closed='):lines[i]='closed='+repr(closed)
 if l.startswith('domain='):lines[i]='domain='+repr(domain)
 if l.startswith('residual='):lines[i]='residual='+repr(residual)
p='\n'.join(lines)+'\n'
p=p.replace("reader=(f/'source_uf_whole_restore_binding.py').read_text()","reader=(f/'source_uf_normalized_restore_binding.py').read_text()")
p=p.replace("reader=reader.replace('import source_uf_dry_call_loop_fields_binding as preceding','import source_uf_whole_restore_binding as preceding')","reader=reader.replace('import source_uf_whole_restore_binding as preceding','import source_uf_normalized_restore_binding as preceding')")
p=p.replace('reader=reader.replace("name = \'UF_DRY_CALL_LOOP_FIELDS_SOURCE_BINDING.json\'","name = \'UF_WHOLE_RESTORE_SOURCE_BINDING.json\'")','reader=reader.replace("name = \'UF_WHOLE_RESTORE_SOURCE_BINDING.json\'","name = \'UF_NORMALIZED_RESTORE_SOURCE_BINDING.json\'")')
p=p.replace('reader=reader.replace("path=FORMAL/\'UF_WHOLE_RESTORE_SOURCE_BINDING.json\'","path=FORMAL/\'UF_NORMALIZED_RESTORE_SOURCE_BINDING.json\'")','reader=reader.replace("path=FORMAL/\'UF_NORMALIZED_RESTORE_SOURCE_BINDING.json\'","path=FORMAL/\'UF_REJECT_CLEANUP_SOURCE_BINDING.json\'")')
p=p.replace('source_uf_normalized_restore_binding.py\').write_text(reader)','source_uf_reject_cleanup_binding.py\').write_text(reader)').replace("str(f/'source_uf_normalized_restore_binding.py')","str(f/'source_uf_reject_cleanup_binding.py')")
insert='''rejectTemplate = ast.parse('def reject():\\n    if not had_succ: self.succ[x].discard(y)\\n    if not had_pred: self.pred[y].discard(x)\\n    for n in reversed(newly_added):\\n        del self.succ[n]; del self.pred[n]\\n    _restore_uf_insertion(self, saved)\\n    self.rejected_ops += 1\\n    if not irreducible_is_error: return False\\n    raise ValueError("Irreducible")').body[0]
    rejectActual = next(n for n in insertion.body if isinstance(n,ast.FunctionDef) and n.name=='reject')
    require(digest(rejectActual)==digest(rejectTemplate),'Exact prepared reject discard/cleanup/restore/counter/return order changed')
    # Lean cleanup covers the first three statements with newly_added=[];
    # counters/return/raise are guarded here but remain explicit proof gaps.
    reusedProofs='''
p=p.replace("(f/'source_uf_reject_cleanup_binding.py').write_text(reader)","reader=reader.replace('    reusedProofs=',"+repr('    '+insert)+",1)\n(f/'source_uf_reject_cleanup_binding.py').write_text(reader)")
p=p.replace('witnesses/uf_whole_restore/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_normalized_restore/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_normalized_restore'","a=f/'witnesses/uf_reject_cleanup'")
p=p.replace("['lnf-uf-normalized-rows-2.log','lnf-uf-helper-normalized-2.log']","['lnf-uf-reject-cleanup-1.log','lnf-uf-reject-caller-1.log']")
p=p.replace('Two changed modules passed with exact cache reuse. Three theorem roots; complete normal helper observations with row selections and child/interval coverage derived; rejection/caller remains partial.','Two changed modules passed with exact cache reuse. Five theorem roots; saved-input protection through literal reject cleanup and actual caller composition; complete restoration/rejection remains partial.')
p=p.replace('turn236','turn237').replace('actual UF normalized helper restoration','actual UF reject cleanup saved-input protection').replace('UF normalized helper restoration','UF reject cleanup saved-input protection')
p=p.replace('Acceptance met for normal helper restoration with native row selections and child/interval coverage derived; rejection/caller binding remains open.','Acceptance met for actual cleanup saved-input protection with both recorded guard cases; helper-after-cleanup and whole rejection remain open.')
p=p.replace('Three roots/versioned binding','Five roots/versioned binding').replace('Three roots/versioned','Five roots/versioned')
p=p.replace("'registered_new_roots':3","'registered_new_roots':5").replace("'next_lemma':'sourceUfRejectGraphCleanup_savedInputs'","'next_lemma':'sourceUfDryReject_restoreHelper_observations'")
p=p.replace("'acceptance':'Derive saved-input protection through literal fixed-vertex reject graph cleanup before restore; compose restoration'","'acceptance':'Compose normal restoration after literal fixed-vertex reject cleanup using derived inputs and original receiver domains'")
Path('/tmp/lnf-uf-reject-register.py').write_text(p)
