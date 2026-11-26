import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-uf-reject-register.py').read_text()
p=p.replace("modules=['SourceUfRejectGraphCleanup','SourceUfRejectCallerInputs']","modules=['SourceUfDryRejectPrefix','SourceUfDryRejectRows','SourceUfDryRejectChildEntry']").replace('assert len(roots)==5','assert len(roots)==7')
closed='Seven roots derive all seven saved-input clauses and the three restored self DFS references after actual rejection cleanup and restore prefix, plus current live/tree-field storage, captured owner retention, eight saved-row frames, original row domains and complete child-row/dictionary restoration with selections and key coverage derived. Actual child-block/interleave saved-memory protection derives interval normalization and captured selection without an interval-selection premise.'
domain='Prepared unapplied correction; fixed-vertex scope with empty newly_added loop; finite normal native runs and independent recorded guard booleans. Original maintained graph/DFS storage, loop/self roles and exclusions, lp attributes distinct from self, forest role72, native payload/item typing; actual capture/registration/edge/DFS/dry-call/cleanup/restore-prefix and selected child-block/interleave/interval runs. Child target is the original children dictionary in the child-block root; literal helper receiver binding remains open. No AFTER storage/content certificate, desired reads, unchanged probe or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryReject_restoreInterval_dfsFields: compose derived interval normalization with original interval domains and the actual interval/reverse restores, retaining child/pred/root/enabled-level fields. Then forest/loop suffix and sourceUfDryReject_restoreHelper_observations; bind literal child receiver. Recorded guards/original membership, fixed-vertex newly_added emptiness and rejection counter/return remain open. Forest coverage, chronological DSU role71/entry, Jungle/graph/read/self/operand/semantic-node layout, fallback/rebuild/all rejection branches, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Witness/proofs retained; correction prepared/unapplied.'
lines=p.splitlines()
for i,l in enumerate(lines):
 if l.startswith('closed='):lines[i]='closed='+repr(closed)
 if l.startswith('domain='):lines[i]='domain='+repr(domain)
 if l.startswith('residual='):lines[i]='residual='+repr(residual)
p='\n'.join(lines)+'\n'
p=p.replace("reader=(f/'source_uf_normalized_restore_binding.py').read_text()","reader=(f/'source_uf_reject_cleanup_binding.py').read_text()")
p=p.replace("reader=reader.replace('import source_uf_whole_restore_binding as preceding','import source_uf_normalized_restore_binding as preceding')","reader=reader.replace('import source_uf_normalized_restore_binding as preceding','import source_uf_reject_cleanup_binding as preceding')")
p=p.replace('reader=reader.replace("name = \'UF_WHOLE_RESTORE_SOURCE_BINDING.json\'","name = \'UF_NORMALIZED_RESTORE_SOURCE_BINDING.json\'")','reader=reader.replace("name = \'UF_NORMALIZED_RESTORE_SOURCE_BINDING.json\'","name = \'UF_REJECT_CLEANUP_SOURCE_BINDING.json\'")')
p=p.replace('reader=reader.replace("path=FORMAL/\'UF_NORMALIZED_RESTORE_SOURCE_BINDING.json\'","path=FORMAL/\'UF_REJECT_CLEANUP_SOURCE_BINDING.json\'")','reader=reader.replace("path=FORMAL/\'UF_REJECT_CLEANUP_SOURCE_BINDING.json\'","path=FORMAL/\'UF_DRY_REJECT_ROWS_SOURCE_BINDING.json\'")')
p='\n'.join(l for l in p.splitlines() if not l.startswith("reader=reader.replace('    reusedProofs='"))+'\n'
p=p.replace("(f/'source_uf_reject_cleanup_binding.py').write_text(reader)","(f/'source_uf_dry_reject_rows_binding.py').write_text(reader)").replace("str(f/'source_uf_reject_cleanup_binding.py')","str(f/'source_uf_dry_reject_rows_binding.py')")
p=p.replace('witnesses/uf_normalized_restore/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_reject_cleanup/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_reject_cleanup'","a=f/'witnesses/uf_dry_reject_rows'")
p=p.replace("['lnf-uf-reject-cleanup-1.log','lnf-uf-reject-caller-1.log']","['lnf-uf-dry-reject-1.log','lnf-uf-dry-reject-child-1.log']")
p=p.replace('Two changed modules passed with exact cache reuse. Five theorem roots; saved-input protection through literal reject cleanup and actual caller composition; complete restoration/rejection remains partial.','Three changed modules passed in two focused target checks with exact cache reuse. Seven theorem roots; actual cleanup/prefix/child/interleave protection and derived interval normalization; whole helper/rejection remains partial.')
p=p.replace('Five roots/versioned binding','Seven roots/versioned binding').replace("'registered_new_roots':5","'registered_new_roots':7")
p=p.replace('turn237','turn238').replace('actual UF reject cleanup saved-input protection','actual UF restoration prefix/children after reject cleanup').replace('UF reject cleanup saved-input protection','UF restoration prefix/children after reject cleanup')
p=p.replace('Acceptance met for actual cleanup saved-input protection with both recorded guard cases; helper-after-cleanup and whole rejection remain open.','Acceptance met for actual prefix entry and selected child-block restoration after cleanup; later helper phases and whole rejection remain open.')
p=p.replace("'next_lemma':'sourceUfDryReject_restoreHelper_observations'","'next_lemma':'sourceUfDryReject_restoreInterval_dfsFields'")
p=p.replace("'acceptance':'Compose normal restoration after literal fixed-vertex reject cleanup using derived inputs and original receiver domains'","'acceptance':'Compose interval/reverse fields and later helper phases after actual cleanup/child/interleave'")
p=p.replace('passed: two changed modules','passed: three changed modules')
Path('/tmp/lnf-uf-dry-reject-register.py').write_text(p)
