import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import re
f=Path('lnf/formal');modules=['SourceUfFallbackDfsFields','SourceUfFallbackForestDfs','SourceUfFallbackHelperForestObservations','SourceUfFallbackLoopInputs']
closed='sourceUfFallbackReject_restoreRows_dfsFields derives restored pred/root/enabled-level payloads from protected actual saved contents and native interleaving, composing exact original reverse/child/interval dictionaries and all original row arrays at reverse endpoint. sourceUfFallbackReject_restoreForest_dfsFields preserves every such observation through actual forest/link restoration. sourceUfFallbackReject_restoreHelper_forestObservations binds all these DFS observations together with original forest dictionary, caller lp and original item parent/rank to the actual full-helper forest endpoint and following actual loop run. sourceUfFallbackReject_restoreForest_loopInputs derives saved parent/type/count/outer-tuple contents and outer saved ownership at forest endpoint, supplying native inputs for remaining loop restoration.'
domain='Fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership and lp not self, forest72, payload reads/item typing. Actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/helper prefix/row/interleave/reverse/forest runs. Only the combined full-helper forest observation root requires original forest key-order completeness, inherited from exact forest/link restoration. Native selections and saved contents are derived, no desired AFTER reads/frames/owners/contents, SourceOuterMemory or unchanged after-state. Final loop effects remain unproved.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreLoop_state: compose actual loop dictionary/reference/count/schedule restoration from derived saved inputs, then preserve DFS/forest/item parent-rank observations to final helper and bind reject counter/return. Actual caller DFS references, final helper rollback, dispatch/catch, chronological membership flags/caller histories and all native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=(f/'source_uf_fallback_forest_binding.py').read_text()
s=re.sub(r'^MODULES=.*$',lambda _:'MODULES='+repr(modules),s,flags=re.M)
s=s.replace('UF_FALLBACK_SEQUENCE_SOURCE_BINDING.json','UF_FALLBACK_FOREST_SOURCE_BINDING.json').replace("path=FORMAL/'UF_FALLBACK_FOREST_SOURCE_BINDING.json'","path=FORMAL/'UF_FALLBACK_FOREST_DFS_SOURCE_BINDING.json'")
s=s.replace('len(roots)==5','len(roots)==4')
s=re.sub(r"'scope':'.*?','before_domain':'.*?','native_boundary':'.*?','whole_scope_closed'",lambda _:"'scope':"+repr(closed)+",'before_domain':"+repr(domain)+",'native_boundary':'Actual failed-fallback helper forest endpoint with all DFS observations preserved and loop saved inputs derived; final loop effects open.','whole_scope_closed'",s)
s=re.sub(r"'residual':'.*?'\}",lambda _:"'residual':"+repr(residual)+'}',s).replace('Fallback forest binding stale','Fallback forest DFS binding stale').replace('Finite fallback forest binding passed','Finite fallback forest DFS binding passed')
(f/'source_uf_fallback_forest_dfs_binding.py').write_text(s)
s=Path('/tmp/lnf-fallback-forest-register.py').read_text()
s=re.sub(r"f=Path\('lnf/formal'\); modules=.*",lambda _:"f=Path('lnf/formal'); modules="+repr(modules),s)
lines=s.splitlines()
for i,line in enumerate(lines):
 for key,value in [('closed',closed),('domain',domain),('residual',residual)]:
  if line.startswith(key+'='):lines[i]=key+'='+repr(value)
s='\n'.join(lines)+'\n'
s=s.replace('witnesses/uf_fallback_sequence/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_fallback_forest/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_fallback_forest'","a=f/'witnesses/uf_fallback_forest_dfs'")
s=s.replace("['lnf-fallback-attribute-frame-1.log','lnf-fallback-forest-receiver-1.log','lnf-fallback-forest-links-1.log','lnf-fallback-helper-forest-2.log']","['lnf-fallback-dfs-fields-1.log','lnf-fallback-forest-dfs-1.log','lnf-fallback-loop-inputs-1.log']")
s=s.replace('turn293','turn294').replace('actual fallback original forest receiver and link restoration','actual fallback DFS preservation through forest and loop inputs')
s=s.replace('Four modules passed under Lean4.35.0-rc3. Five roots derive existing attribute preservation, original lp/forest receiver, original forest dictionary and item parent/rank restoration through actual full-helper forest/link endpoint. Later loop effects and DFS preservation through forest remain open.','Four modules passed under Lean4.35.0-rc3. Four roots derive auxiliary DFS restoration, exact original reverse/row preservation through actual forest/link restoration, combined actual full-helper forest observations and native loop inputs. Final loop effects remain open.')
s=s.replace('Acceptance met for native original lp/forest receiver and exact original forest dictionary/item parent/rank at actual full-helper forest/link endpoint. DFS preservation through forest and later loop effects remain open; original forest key-order completeness is explicit.','Acceptance met for auxiliary DFS restoration, all original DFS dictionaries/row arrays preserved through actual forest endpoint, combined actual full-helper forest/item observations and derived native loop inputs. Later loop effects remain open; combined root retains original forest key-order completeness.')
s=s.replace("'next_lemma':'sourceUfFallbackReject_restoreForest_dfsFields'","'next_lemma':'sourceUfFallbackReject_restoreLoop_state'")
s=s.replace('Derive pred/root/level and preserve all original DFS observations through actual forest/link restoration; compose loop suffix and reject return','Compose actual loop dictionary/reference/count/schedule restoration from derived native inputs and preserve all restored DFS/forest/item observations to final helper')
s=s.replace('len(roots)==5','len(roots)==4').replace("'registered_new_roots':5","'registered_new_roots':4").replace('Five Lean roots registered','Four Lean roots registered').replace('Registered five focused-pass Lean roots','Registered four focused-pass Lean roots')
a=s.index("progress='# Current proof state");b=s.index('\nassert len(progress.split())',a)
p='''# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn294; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; original UF witness retained.

Closed: sourceUfFallbackReject_restoreRows_dfsFields derives restored pred/root/enabled-level payloads through protected actual snapshot/interleaving, interval and reverse blocks, with exact original reverse/child/interval dictionaries and row arrays. sourceUfFallbackReject_restoreForest_dfsFields preserves all those DFS observations through actual forest/link restoration. sourceUfFallbackReject_restoreHelper_forestObservations binds them together with original forest dictionary, caller lp and original item parent/rank to the actual full-helper forest endpoint and following loop run. sourceUfFallbackReject_restoreForest_loopInputs derives native saved parent/type/count/outer-tuple contents and outer saved ownership at that endpoint.

Exact domain: fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership and lp not self, forest72, payload reads/item typing; actual caller/fallback/cleanup/helper prefix/row/interleave/reverse/forest runs. Combined full-helper forest observation root retains original forest key-order completeness. Native row selections and saved contents are derived. No desired AFTER reads/frames/owners/contents, SourceOuterMemory or unchanged-state premise. Final loop effects remain unproved.

Acceptance met for all DFS observations at actual forest endpoint and derived native loop inputs. Four roots registered; focused pinned Lean logs/cache counts and finite binding retained in witnesses/uf_fallback_forest_dfs. Recursive source gate pending preserved256MiB failure; whole statuses unchanged.

AUDITBOUNDARY

Next exact lemma/tactic: sourceUfFallbackReject_restoreLoop_state — compose native loop dictionary/reference/count/schedule restoration using derived saved inputs, then carry DFS/forest/item parent-rank observations to final helper and bind reject counter/return.

Residual: actual caller DFS references, final helper observations, dispatch/catch, chronological original membership flags/caller histories, all native BEFORE-domain derivations, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.
'''
expr=repr(p).replace('AUDITBOUNDARY',"Controller boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.")
s=s[:a]+'progress='+expr+'\n'+s[b:]
Path('/tmp/lnf-fallback-forest-dfs-register.py').write_text(s)
Path('/tmp/fallback-forest-dfs-review.md').write_text('# Actual fallback DFS observations through forest — R01 turn294\n\n'+closed+'\n\nDomain: '+domain+'\n\nAcceptance: derive auxiliary pred/root/level saved contents via private frame through actual child block. Native interleave restores these payloads; role-based interval/reverse tail frames preserve them. Reuse exact original row dictionary/array restoration. Derive original forest receiver and old owners from prior actual-run roots; native forest suffix dictionary, array and pointer frames preserve every DFS observation. Actual helper tuple/receiver inversion binds combined DFS and forest/item observations to the same forest endpoint and following loop run. Private-role separation preserves saved parent/type/count/tuple contents and native outer ownership, without supplying desired AFTER inputs. No final helper rollback claim.\n\nResidual: '+residual+'\n')
s=Path('/tmp/validate-fallback-forest.py').read_text().replace('uf_fallback_forest','uf_fallback_forest_dfs').replace('fallback-forest','fallback-forest-dfs').replace('UF_FALLBACK_FOREST_SOURCE_BINDING','UF_FALLBACK_FOREST_DFS_SOURCE_BINDING')
a=s.index("+[Path('/tmp')/n for n in [");b=s.index('\nfor path in paths:',a)
s=s[:a]+"+[Path('/tmp')/n for n in ['create-fallback-dfs-fields.py','create-fallback-forest-dfs.py','create-fallback-helper-forest-observations.py','create-fallback-loop-inputs.py','prepare-fallback-forest-dfs-metadata.py','lnf-fallback-forest-dfs-register.py','lnf-fallback-forest-dfs-register.log','validate-fallback-forest-dfs.py']]\npaths += sorted(Path('/tmp').glob('lnf-fallback-dfs-fields-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-forest-dfs-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-loop-inputs-*.log'))\n"+s[b:]
s=s.replace('len(roots)==5','len(roots)==4').replace('PASS five','PASS four')
Path('/tmp/validate-fallback-forest-dfs.py').write_text(s)
print('Prepared finite forest DFS binding, registration and review scripts.')
