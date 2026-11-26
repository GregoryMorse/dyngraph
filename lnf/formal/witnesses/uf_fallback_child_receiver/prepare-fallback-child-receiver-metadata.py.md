import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import re
f=Path('lnf/formal');modules=['SourceRebuildOldTreeAttributes','SourceUfFallbackChildReceiver']
closed='sourceBackendSeed_existingOwnerFrame derives exact existing object/owner preservation through the fresh tree constructor and native clock allocation. sourceWholeRebuild_existingAttributeFrame handles any existing owned attribute object through setup, seed, actual DFS traversal and result allocation. sourceUfRebuild_oldTreeAttributeFrame and sourceUfFallbackFailure_oldTreeAttributeFrame preserve the original tree attributes through caller result assignments and interrupted UF sweep. sourceUfFallbackReject_restoreChild_receiver derives the original child receiver after actual capture/registration/incremental DFS/counter/failed fallback/cleanup/helper prefix/row slices. sourceUfFallbackReject_restoreHelper_childBlock decodes the actual helper tuples, binds that receiver and derives exact original child dictionary and referenced array restoration at the actual child-block endpoint.'
domain='Fixed registered vertices and actual native execution. Ordinary original BEFORE maintained backend/both graph registries, parent/type/caller ownership and exclusions, lp attribute type/private71 ownership, forest72 ownership, native payload reads/item typing; actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/full helper run. No desired AFTER reads, owners, frames or contents; no SourceOuterMemory or unchanged after-state premise. Child-block theorem states the actual intermediate restoration endpoint, not preservation through the later helper suffix. Generic seed/whole-rebuild roots allow arbitrary existing ownership; UF caller frames separate original treeAttributes from private caller ownership.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreChild_entryMemory: transport tree registry, original child/row owners and saved inputs through the actual bound child block, then compose DFS interleaving, interval/reverse and forest/link/loop suffix, original UF item parent/rank and reject counter/return. Full helper final observations, dispatch/catch, chronological original membership flags/caller histories remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=(f/'source_uf_fallback_restore_rows_binding.py').read_text()
s=s.replace("MODULES=['SourceUfRestoreRuntimeTypes', 'SourceUfFallbackRestoreRows']",'MODULES='+repr(modules)).replace('UF_FALLBACK_RESTORE_ENTRY_SOURCE_BINDING.json','UF_FALLBACK_RESTORE_ROWS_SOURCE_BINDING.json').replace('len(roots)==4','len(roots)==6').replace('UF_FALLBACK_RESTORE_ROWS_SOURCE_BINDING.json\'\n    if args.write','UF_FALLBACK_CHILD_RECEIVER_SOURCE_BINDING.json\'\n    if args.write')
# Replace return product prose without touching checked bindings.
s=re.sub(r"'scope':'.*?','before_domain':'.*?','native_boundary':'.*?','whole_scope_closed'",lambda _:"'scope':"+repr(closed)+",'before_domain':"+repr(domain)+",'native_boundary':'Actual helper child-block endpoint after native failed fallback; later helper suffix remains open.','whole_scope_closed'",s)
s=re.sub(r"'residual':'.*?'\}",lambda _:"'residual':"+repr(residual)+'}',s)
s=s.replace('Fallback restore rows binding stale','Fallback child receiver binding stale').replace('Finite fallback restore rows binding passed','Finite fallback child receiver binding passed')
(f/'source_uf_fallback_child_receiver_binding.py').write_text(s)
s=Path('/tmp/lnf-uf-fallback-restore-rows-register.py').read_text()
s=s.replace("modules=['SourceUfRestoreRuntimeTypes', 'SourceUfFallbackRestoreRows']",'modules='+repr(modules)).replace('len(roots)==4','len(roots)==6')
lines=s.splitlines()
for i,line in enumerate(lines):
 for key,value in [('closed',closed),('domain',domain),('residual',residual)]:
  if line.startswith(key+'='):lines[i]=key+'='+repr(value)
s='\n'.join(lines)+'\n'
s=s.replace('witnesses/uf_fallback_restore_entry/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_fallback_restore_rows/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_fallback_restore_rows'","a=f/'witnesses/uf_fallback_child_receiver'")
s=s.replace("['lnf-uf-fallback-restore-rows-4.log']","['lnf-rebuild-old-tree-1.log','lnf-fallback-child-receiver-2.log']")
s=s.replace('turn289','turn290').replace('original child-row restoration through actual failed fallback','actual fallback helper child receiver and child-block restoration')
s=s.replace('Two modules passed under Lean4.35.0-rc3. Four roots derive runtime dictionary type, capture-relative row frames/domains and original child dictionary/array restoration through actual failed fallback. Full helper receiver binding and suffix remain open.','Two modules passed under Lean4.35.0-rc3. Six roots derive native existing-tree attribute frames, actual fallback child receiver and original child dictionary/array restoration at the child-block endpoint of the actual helper. Later helper suffix remains open.')
s=s.replace('Acceptance met for actual failed-fallback child dictionary/original row restoration; runtime type, normalization, coverage and saved input frames derived. Full helper literal receiver binding and suffix remain open.','Acceptance met for actual full-helper child receiver binding and original child dictionary/array restoration at the actual child-block endpoint; later suffix remains open.')
s=s.replace('Four Lean roots registered','Six Lean roots registered').replace("'registered_new_roots':4","'registered_new_roots':6").replace("'next_lemma':'sourceUfFallbackReject_restoreChild_receiver'","'next_lemma':'sourceUfFallbackReject_restoreChild_entryMemory'")
s=s.replace('Derive original tree succ/child receiver at actual full-helper evaluation; carry child-entry storage/owners/saved inputs into interval/reverse/forest/link/loop suffix','Carry native tree registry, original child/row owners and saved inputs through the actual bound child block; compose interval/reverse/forest/link/loop suffix')
a=s.index("progress='# Current proof state");b=s.index('\nassert len(progress.split())',a)
progress='''# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn290; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; UF witness retained.

Closed: sourceBackendSeed_existingOwnerFrame preserves arbitrary existing owned objects through fresh constructor/clock allocation. sourceWholeRebuild_existingAttributeFrame preserves existing owned attributes through actual setup/seed/DFS/return allocation. sourceUfRebuild_oldTreeAttributeFrame and sourceUfFallbackFailure_oldTreeAttributeFrame preserve original tree attributes through caller assignments and interrupted UF sweep. sourceUfFallbackReject_restoreChild_receiver derives the original child receiver through capture/registration/incremental DFS/counter/failed fallback/cleanup/helper prefix/row slices. sourceUfFallbackReject_restoreHelper_childBlock decodes actual helper tuples and composes original child dictionary/referenced array restoration at its actual child-block endpoint.

Exact domain: ordinary original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership, forest72, payload reads/item typing; actual native chronology/full helper. Fixed registered vertices; arbitrary cleanup membership flags. No desired AFTER frame/read/owner/content, SourceOuterMemory or unchanged-state premise. Original receiver and row contents are derived. Child-block endpoint is intermediate; later helper suffix preservation is unproved.

Acceptance met for actual fallback helper child receiver and child-block restoration. Six roots registered; focused pinned Lean logs/cache counts and finite binding retained in witnesses/uf_fallback_child_receiver. Recursive source gate pending preserved256MiB failure; whole statuses unchanged.

AUDITBOUNDARY

Next exact lemma/tactic: sourceUfFallbackReject_restoreChild_entryMemory — carry native tree registry, target/row owners and saved inputs through the bound child block; compose actual DFS interleaving/interval/reverse and forest/link/loop suffix, original UF item parent/rank and reject counter/return.

Residual: full helper final observations, dispatch/catch, chronological original membership flags/caller histories, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.
'''
expr=repr(progress).replace('AUDITBOUNDARY',"Controller boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.")
s=s[:a]+'progress='+expr+'\n'+s[b:]
s=s.replace('Registered four focused-pass Lean roots','Registered six focused-pass Lean roots')
Path('/tmp/lnf-fallback-child-receiver-register.py').write_text(s)
Path('/tmp/fallback-child-receiver-review.md').write_text('# Native fallback child receiver — R01 turn290\n\n'+closed+'\n\nExact domain: '+domain+'\n\nAcceptance: derive allocation separation from the actual fresh tree allocation; native tree assignments touch only that new tree. Preserve ordinary existing owners through constructor/clock allocation. Reuse maintained-history attribute and owner frames for actual DFS traversal. Separate old tree from private caller before result stores. Interrupted sweep preserves objects present at its entry. Derive original succ read from actual capture, transport through the entire caller prefix and native fallback, then graph cleanup and helper prefix. Array-only child slices preserve attributes. Compare the literal evaluated field with the derived read to identify the target; decode actual outer/inner tuples and compose previously verified original-row restoration. This proves the intermediate child block, not final helper rollback.\n\nResidual: '+residual+'\n')
s=Path('/tmp/validate-uf-fallback-restore-rows.py').read_text().replace('uf_fallback_restore_rows','uf_fallback_child_receiver').replace('uf-fallback-restore-rows','fallback-child-receiver').replace('UF_FALLBACK_RESTORE_ROWS_SOURCE_BINDING','UF_FALLBACK_CHILD_RECEIVER_SOURCE_BINDING').replace('len(roots)==4','len(roots)==6').replace('PASS four','PASS six')
s=s.replace("'create-fallback-child-receiver.py','prepare-fallback-child-receiver-metadata.py'","'create-rebuild-old-tree.py','create-fallback-child-receiver.py','extend-fallback-child-block.py','prepare-fallback-child-receiver-metadata.py'")
s=s.replace("paths += sorted(Path('/tmp').glob('lnf-fallback-child-receiver-*.log'))","paths += sorted(Path('/tmp').glob('lnf-fallback-child-receiver-*.log')) + sorted(Path('/tmp').glob('lnf-rebuild-old-tree-*.log'))")
Path('/tmp/validate-fallback-child-receiver.py').write_text(s)
print('Prepared six-root finite binding, acceptance review and registration scripts.')
