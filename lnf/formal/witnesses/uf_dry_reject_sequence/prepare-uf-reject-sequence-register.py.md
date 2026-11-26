import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-uf-dry-reject-register.py').read_text()
closed='Two roots restore all six DFS observation clauses through actual reject cleanup, prefix, child block, pred/root/enabled-level interleave, interval and reverse restores, with row selections and key coverage derived. The complete actual helper now yields this DFS segment and its actual forest/loop suffix runs; tuple locals and the post-slice child receiver are derived from capture and actual history.'
domain='Prepared unapplied correction, fixed-vertex scope with empty newly_added loop, finite normal native runs and independent recorded guard booleans. Original maintained graph/DFS storage, loop/self roles and exclusions, lp attributes distinct from self, forest role72, native payload/item typing and actual capture/registration/edge/DFS/dry-call/cleanup. The interval root takes actual selected restore phases with original child receiver; the helper-segment root derives that receiver and tuple locals from the complete helper run and original lp role71. No supplied row selection/key coverage, AFTER storage/content certificate, desired reads, unchanged probe or SourceOuterMemory.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryReject_restoreForest_dfsFields: use the helper-segment actual forest run, derived row-state ownership and protected saved forest/link contents to carry six DFS fields through forest restoration; then compose loop suffix and sourceUfDryReject_restoreHelper_observations. Original forest key coverage, recorded guards/original membership, fixed-vertex newly_added emptiness and rejection counter/return remain open. Chronological DSU role71/entry, Jungle/graph/read/self/operand/semantic-node layout, fallback/rebuild/all rejection branches, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Witness/proofs retained; correction prepared/unapplied.'
p=p.replace("modules=['SourceUfDryRejectPrefix','SourceUfDryRejectRows','SourceUfDryRejectChildEntry']","modules=['SourceUfDryRejectSequence','SourceUfDryRejectHelperSegment']").replace('assert len(roots)==7','assert len(roots)==2')
lines=p.splitlines()
for i,line in enumerate(lines):
 for key,value in [('closed',closed),('domain',domain),('residual',residual)]:
  if line.startswith(key+'='):lines[i]=key+'='+repr(value)
 if line.startswith('reader=') or line.startswith('reader=('):
  lines[i]=line.replace('source_uf_reject_cleanup_binding.py','source_uf_dry_reject_rows_binding.py').replace('import source_uf_normalized_restore_binding as preceding','import source_uf_reject_cleanup_binding as preceding').replace('import source_uf_reject_cleanup_binding as preceding\')','import source_uf_dry_reject_rows_binding as preceding\')').replace('UF_NORMALIZED_RESTORE_SOURCE_BINDING.json','UF_REJECT_CLEANUP_SOURCE_BINDING.json').replace("UF_REJECT_CLEANUP_SOURCE_BINDING.json\\'\")","UF_DRY_REJECT_ROWS_SOURCE_BINDING.json\\'\")")
# Set the four reader-chain operations explicitly, preserving the full reader.
lines=[line for line in lines if not (line.startswith('reader=') or line.startswith('reader=('))]
at=next(i for i,line in enumerate(lines) if line.startswith('roots='))
# Insert after closed/domain/residual declarations, before the first reader use.
at=next(i for i,line in enumerate(lines) if line.startswith("for key,value in [('domain'"))
lines[at:at]=[
 "reader=(f/'source_uf_dry_reject_rows_binding.py').read_text()",
 "reader=reader.replace('import source_uf_reject_cleanup_binding as preceding','import source_uf_dry_reject_rows_binding as preceding')",
 'reader=reader.replace("name = \'UF_REJECT_CLEANUP_SOURCE_BINDING.json\'","name = \'UF_DRY_REJECT_ROWS_SOURCE_BINDING.json\'")',
 'reader=reader.replace("path=FORMAL/\'UF_DRY_REJECT_ROWS_SOURCE_BINDING.json\'","path=FORMAL/\'UF_DRY_REJECT_SEQUENCE_SOURCE_BINDING.json\'")',
 "reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+\" + list(json.loads(raw)['lean_modules_sha256'])\\n\",reader,count=1)",
 "reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)"]
p='\n'.join(lines)+'\n'
p=p.replace("(f/'source_uf_dry_reject_rows_binding.py').write_text(reader)","(f/'source_uf_dry_reject_sequence_binding.py').write_text(reader)").replace("str(f/'source_uf_dry_reject_rows_binding.py')","str(f/'source_uf_dry_reject_sequence_binding.py')")
p=p.replace('witnesses/uf_reject_cleanup/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_dry_reject_rows/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_dry_reject_rows'","a=f/'witnesses/uf_dry_reject_sequence'")
p=p.replace("['lnf-uf-dry-reject-1.log','lnf-uf-dry-reject-child-1.log']","['lnf-uf-reject-sequence-1.log','lnf-uf-reject-helper-segment-1.log']")
p=p.replace('Three changed modules passed in two focused target checks with exact cache reuse. Seven theorem roots; actual cleanup/prefix/child/interleave protection and derived interval normalization; whole helper/rejection remains partial.','Two changed modules passed once each with exact cache reuse. Two theorem roots; six DFS observations after interval/reverse restoration and literal helper tuple/child binding; forest/loop suffix and whole rejection remain partial.')
p=p.replace('Seven roots/versioned binding','Two roots/versioned binding').replace("'registered_new_roots':7","'registered_new_roots':2")
p=p.replace('turn238','turn239').replace('actual UF restoration prefix/children after reject cleanup','actual UF interval/reverse restoration and literal helper segment after reject cleanup').replace('UF restoration prefix/children after reject cleanup','UF interval/reverse restoration and literal helper segment after reject cleanup')
p=p.replace('Acceptance met for actual prefix entry and selected child-block restoration after cleanup; later helper phases and whole rejection remain open.','Acceptance met for all six DFS observations at the reverse-state boundary and actual literal helper phase/receiver binding; forest/loop suffix and whole rejection remain open.')
p=p.replace("'next_lemma':'sourceUfDryReject_restoreInterval_dfsFields'","'next_lemma':'sourceUfDryReject_restoreForest_dfsFields'")
p=p.replace("'acceptance':'Compose interval/reverse fields and later helper phases after actual cleanup/child/interleave'","'acceptance':'Carry restored DFS fields and saved inputs through actual forest and loop suffixes; compose complete helper'")
p=p.replace('passed: three changed modules','passed: two changed modules')
Path('/tmp/lnf-uf-reject-sequence-register.py').write_text(p)
