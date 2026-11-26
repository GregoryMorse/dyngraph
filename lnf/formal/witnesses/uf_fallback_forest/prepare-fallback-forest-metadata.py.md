import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import re
f=Path('lnf/formal');modules=['SourceUfFallbackAttributeFrame','SourceUfFallbackForestReceiver','SourceUfFallbackForestLinks','SourceUfFallbackHelperForest']
closed='sourceUfRebuild_existingAttributeFrame and sourceUfFallbackFailure_existingAttributeFrame derive exact preservation of arbitrary original owned native attributes outside the caller through rebuild/interrupted sweep. sourceUfFallbackReject_restoreDfs_forestReceiver derives the original lp/forest receiver and outer tuple fields after native fallback, cleanup and DFS restoration. sourceUfFallbackReject_restoreDfs_forestLinks restores the original forest dictionary, caller lp and every original forest item parent/rank through actual forest/link restoration. sourceUfFallbackReject_restoreHelper_forestLinks binds that forest endpoint and following actual loop run to the full helper and original tuple.'
domain='Fixed registered vertices; ordinary original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership and lp not self, forest72, payload reads/item typing. Forest/link observation roots additionally require original forest key-order completeness. Actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/helper prefix/row/interleave/reverse/forest runs. No desired AFTER frame/read/owner/content, SourceOuterMemory or unchanged after-state premise. Full-helper endpoint precedes actual loop restoration, whose execution is bound but final effects remain unproved.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreForest_dfsFields: derive pred/root/level observations from native interleaving and preserve all original DFS dictionaries/row arrays through actual forest/link restore, then compose loop restoration, item parent/rank preservation and reject counter/return. Final helper rollback, dispatch/catch, chronological membership flags/caller histories and derivation of all native BEFORE domains remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=(f/'source_uf_fallback_sequence_binding.py').read_text()
s=re.sub(r'^MODULES=.*$',lambda _:'MODULES='+repr(modules),s,flags=re.M)
s=s.replace('UF_FALLBACK_INTERVAL_ROWS_SOURCE_BINDING.json','UF_FALLBACK_SEQUENCE_SOURCE_BINDING.json').replace("path=FORMAL/'UF_FALLBACK_SEQUENCE_SOURCE_BINDING.json'","path=FORMAL/'UF_FALLBACK_FOREST_SOURCE_BINDING.json'")
s=s.replace('len(roots)==4','len(roots)==5')
s=re.sub(r"'scope':'.*?','before_domain':'.*?','native_boundary':'.*?','whole_scope_closed'",lambda _:"'scope':"+repr(closed)+",'before_domain':"+repr(domain)+",'native_boundary':'Actual failed-fallback helper forest/link endpoint; loop suffix final effects remain open.','whole_scope_closed'",s)
s=re.sub(r"'residual':'.*?'\}",lambda _:"'residual':"+repr(residual)+'}',s).replace('Fallback sequence binding stale','Fallback forest binding stale').replace('Finite fallback sequence binding passed','Finite fallback forest binding passed')
(f/'source_uf_fallback_forest_binding.py').write_text(s)
s=Path('/tmp/lnf-fallback-sequence-register.py').read_text()
s=re.sub(r"f=Path\('lnf/formal'\); modules=.*",lambda _:"f=Path('lnf/formal'); modules="+repr(modules),s)
lines=s.splitlines()
for i,line in enumerate(lines):
 for key,value in [('closed',closed),('domain',domain),('residual',residual)]:
  if line.startswith(key+'='):lines[i]=key+'='+repr(value)
s='\n'.join(lines)+'\n'
s=s.replace('witnesses/uf_fallback_interval_rows/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_fallback_sequence/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_fallback_sequence'","a=f/'witnesses/uf_fallback_forest'")
s=s.replace("['lnf-fallback-sequence-1.log','lnf-fallback-helper-sequence-1.log','lnf-fallback-sequence-memory-2.log']","['lnf-fallback-attribute-frame-1.log','lnf-fallback-forest-receiver-1.log','lnf-fallback-forest-links-1.log','lnf-fallback-helper-forest-2.log']")
s=s.replace('turn292','turn293').replace('actual fallback reverse endpoint and forest inputs','actual fallback original forest receiver and link restoration')
s=s.replace('Three modules passed under Lean4.35.0-rc3. Four roots restore original reverse and preserve original child/interval dictionaries and arrays through actual full-helper reverse endpoint; derive native entry memory and forest inputs. Forest/link/loop suffix remains open.','Four modules passed under Lean4.35.0-rc3. Five roots derive existing attribute preservation, original lp/forest receiver, original forest dictionary and item parent/rank restoration through actual full-helper forest/link endpoint. Later loop effects and DFS preservation through forest remain open.')
s=s.replace('Acceptance met for original reverse and preserved original child/interval dictionaries and arrays at actual full-helper reverse endpoint, with native forest-entry memory and saved inputs derived; forest/link/loop suffix remains open.','Acceptance met for native original lp/forest receiver and exact original forest dictionary/item parent/rank at actual full-helper forest/link endpoint. DFS preservation through forest and later loop effects remain open; original forest key-order completeness is explicit.')
s=s.replace("'next_lemma':'sourceUfFallbackReject_restoreDfs_forestReceiver'","'next_lemma':'sourceUfFallbackReject_restoreForest_dfsFields'")
s=s.replace('Derive actual original lp forest receiver and compose forest/link/loop suffix preserving restored DFS and original UF item links','Derive pred/root/level and preserve all original DFS observations through actual forest/link restoration; compose loop suffix and reject return')
s=s.replace('len(roots)==4','len(roots)==5').replace("'registered_new_roots':4","'registered_new_roots':5").replace('Four Lean roots registered','Five Lean roots registered').replace('Registered four focused-pass Lean roots','Registered five focused-pass Lean roots')
a=s.index("progress='# Current proof state");b=s.index('\nassert len(progress.split())',a)
p='''# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn293; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; original UF witness retained.

Closed: sourceUfRebuild_existingAttributeFrame and sourceUfFallbackFailure_existingAttributeFrame preserve original owned native attributes outside the caller through rebuild/interrupted sweep. sourceUfFallbackReject_restoreDfs_forestReceiver derives original lp/forest receiver and tuple fields at reverse endpoint. sourceUfFallbackReject_restoreDfs_forestLinks restores original forest dictionary, caller lp and every original forest item parent/rank through actual forest/link block. sourceUfFallbackReject_restoreHelper_forestLinks binds that endpoint and the following actual loop run to full-helper execution and original tuple.

Exact domain: fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership and lp not self, forest72, payload reads/item typing; actual caller/fallback/cleanup/helper prefix/row/interleave/reverse/forest runs. Forest observation roots explicitly require original forest key-order completeness. No desired AFTER reads/frames/owners/contents, SourceOuterMemory or unchanged-state premise. Endpoint precedes loop restore; final loop effects remain unproved.

Acceptance met for original forest receiver and exact forest dictionary/item parent/rank at actual full-helper forest endpoint. Five roots registered; focused pinned Lean logs/cache counts and finite binding retained in witnesses/uf_fallback_forest. Recursive source gate pending preserved256MiB failure; whole statuses unchanged.

AUDITBOUNDARY

Next exact lemma/tactic: sourceUfFallbackReject_restoreForest_dfsFields — derive original pred/root/level observations from actual interleaving, preserve all DFS dictionaries and row arrays through native forest/link restoration, then compose loop block and preserve original forest/item links to final helper return.

Residual: final helper observations/counter/return, dispatch/catch, chronological original membership flags/caller histories, derivation of all native BEFORE domains, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.
'''
expr=repr(p).replace('AUDITBOUNDARY',"Controller boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.")
s=s[:a]+'progress='+expr+'\n'+s[b:]
Path('/tmp/lnf-fallback-forest-register.py').write_text(s)
Path('/tmp/fallback-forest-review.md').write_text('# Actual fallback forest/link endpoint — R01 turn293\n\n'+closed+'\n\nDomain: '+domain+'\n\nAcceptance: existing owned attribute frames use allocation freshness, native maintained history and actual nonaliasing caller assignments. Interrupting UF sweep retains preexisting objects. Original caller lp field follows registration/DFS and counter/fallback/cleanup/prefix/row/reverse frames. Saved tuple evaluation yields literal lp, forest-values and link-list locals. Native forest clear/update plus captured link-row restoration yields original forest contents and item parent/rank. Full-helper inversion binds actual forest and following loop runs. No final loop or whole-helper equality claim. Original forest key-order completeness remains explicit, not derived here.\n\nResidual: '+residual+'\n')
s=Path('/tmp/validate-fallback-sequence.py').read_text().replace('uf_fallback_sequence','uf_fallback_forest').replace('fallback-sequence','fallback-forest').replace('UF_FALLBACK_SEQUENCE_SOURCE_BINDING','UF_FALLBACK_FOREST_SOURCE_BINDING')
a=s.index("+[Path('/tmp')/n for n in [");b=s.index('\nfor path in paths:',a)
s=s[:a]+"+[Path('/tmp')/n for n in ['create-fallback-attribute-frame.py','create-fallback-forest-receiver.py','create-fallback-forest-links.py','create-fallback-helper-forest.py','prepare-fallback-forest-metadata.py','lnf-fallback-forest-register.py','lnf-fallback-forest-register.log','validate-fallback-forest.py']]\npaths += sorted(Path('/tmp').glob('lnf-fallback-attribute-frame-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-forest-receiver-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-forest-links-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-helper-forest-*.log'))\n"+s[b:]
s=s.replace('len(roots)==4','len(roots)==5').replace('PASS four','PASS five')
Path('/tmp/validate-fallback-forest.py').write_text(s)
print('Prepared forest finite binding, registration and review scripts.')
