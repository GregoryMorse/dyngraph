import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import re
f=Path('lnf/formal')
modules=['SourceUfFallbackLoopState','SourceUfFallbackLoopPointer','SourceUfFallbackLoopDfs','SourceUfFallbackLoopForest','SourceUfFallbackHelperLoopObservations']
closed='sourceUfFallbackReject_restoreLoop_state derives exact original parent/type/count dictionaries and array, work/last_size and caller loop references from native saved inputs, fresh capture and actual loop. sourceUfFallbackReject_restoreLoop_treePointerFrame derives old tree pointers through actual caller, failed fallback, cleanup and restore. sourceUfFallbackReject_restoreLoop_dfsFields preserves auxiliary pred/root/enabled-level payloads, reverse/child/interval dictionaries and every original referenced row array through the loop, handling original container aliases. sourceUfFallbackReject_restoreLoop_dfsForestFields additionally preserves original forest dictionary, caller lp and original item parent/rank. sourceUfFallbackReject_restoreHelper_loopObservations binds all these observations and loop state to the actual full-helper FINAL state.'
domain='Fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership and lp not self, forest72, payload reads/item typing. Actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/helper prefix/row/interleave/reverse/forest/loop transitions; full-helper root inverts actual helper run. Forest roots require original forest key-order completeness. Native selections, saved contents and suffix frames are derived. No desired AFTER reads/frames/owners/contents, SourceOuterMemory or unchanged after-state.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreHelper_dfsReferences: propagate three caller DFS pointers assigned by actual helper prefix through actual row/interleave/reverse/forest/loop suffix; combine final helper observations and bind reject counter/return. Dispatch/catch, chronological membership flags/caller histories and all native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=(f/'source_uf_fallback_forest_dfs_binding.py').read_text()
s=re.sub(r'^MODULES=.*$',lambda _:'MODULES='+repr(modules),s,flags=re.M)
s=s.replace('UF_FALLBACK_FOREST_SOURCE_BINDING.json','UF_FALLBACK_FOREST_DFS_SOURCE_BINDING.json').replace("path=FORMAL/'UF_FALLBACK_FOREST_DFS_SOURCE_BINDING.json'","path=FORMAL/'UF_FALLBACK_LOOP_SOURCE_BINDING.json'")
s=s.replace('len(roots)==4','len(roots)==5')
s=re.sub(r"'scope':'.*?','before_domain':'.*?','native_boundary':'.*?','whole_scope_closed'",lambda _:"'scope':"+repr(closed)+",'before_domain':"+repr(domain)+",'native_boundary':'Actual full-helper final DFS/forest/item and loop observations; caller DFS references and reject return remain open.','whole_scope_closed'",s)
s=re.sub(r"'residual':'.*?'\}",lambda _:"'residual':"+repr(residual)+'}',s).replace('Fallback forest DFS binding stale','Fallback loop binding stale').replace('Finite fallback forest DFS binding passed','Finite fallback loop binding passed')
(f/'source_uf_fallback_loop_binding.py').write_text(s)
s=Path('/tmp/lnf-fallback-forest-dfs-register.py').read_text()
s=re.sub(r"f=Path\('lnf/formal'\); modules=.*",lambda _:"f=Path('lnf/formal'); modules="+repr(modules),s)
lines=s.splitlines()
for i,line in enumerate(lines):
 for key,value in [('closed',closed),('domain',domain),('residual',residual)]:
  if line.startswith(key+'='):lines[i]=key+'='+repr(value)
s='\n'.join(lines)+'\n'
s=s.replace('witnesses/uf_fallback_forest/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_fallback_forest_dfs/CONTROLLER_AUDIT_BOUNDARY.json').replace("a=f/'witnesses/uf_fallback_forest_dfs'","a=f/'witnesses/uf_fallback_loop'")
s=s.replace("['lnf-fallback-dfs-fields-1.log','lnf-fallback-forest-dfs-1.log','lnf-fallback-loop-inputs-1.log']","['lnf-fallback-loop-state-1.log','lnf-fallback-loop-dfs-1.log','lnf-fallback-helper-loop-1.log','lnf-fallback-helper-loop-2.log']")
s=s.replace('turn294','turn295').replace('actual fallback DFS preservation through forest and loop inputs','actual fallback final loop and helper restoration')
s=s.replace('Four modules passed under Lean4.35.0-rc3. Four roots derive auxiliary DFS restoration, exact original reverse/row preservation through actual forest/link restoration, combined actual full-helper forest observations and native loop inputs. Final loop effects remain open.','Five modules passed under Lean4.35.0-rc3. Five roots derive actual final loop state, tree pointer preservation, DFS/forest/item observations through loop and combined full-helper FINAL observations. Caller DFS references and reject counter/return remain open.')
s=s.replace('Acceptance met for auxiliary DFS restoration, all original DFS dictionaries/row arrays preserved through actual forest endpoint, combined actual full-helper forest/item observations and derived native loop inputs. Later loop effects remain open; combined root retains original forest key-order completeness.','Acceptance met for actual loop dictionaries/references/count/schedule and preservation of DFS/forest/item observations to final helper; forest roots retain original forest key-order completeness. Caller DFS pointers and reject counter/return remain open.')
s=s.replace("'next_lemma':'sourceUfFallbackReject_restoreLoop_state'","'next_lemma':'sourceUfFallbackReject_restoreHelper_dfsReferences'")
s=s.replace('Compose actual loop dictionary/reference/count/schedule restoration from derived native inputs and preserve all restored DFS/forest/item observations to final helper','Derive caller DFS references through actual full helper suffix, combine final helper observations and bind reject counter/return')
s=s.replace('len(roots)==4','len(roots)==5').replace("'registered_new_roots':4","'registered_new_roots':5").replace('Four Lean roots registered','Five Lean roots registered').replace('Registered four focused-pass Lean roots','Registered five focused-pass Lean roots')
a=s.index("progress='# Current proof state");b=s.index('\nassert len(progress.split())',a)
p='''# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn295; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; original UF witness retained.

Closed: sourceUfFallbackReject_restoreLoop_state derives original parent/type/count containers, work/last_size and caller loop references from native saved inputs and actual loop. sourceUfFallbackReject_restoreLoop_treePointerFrame derives original tree pointers through caller/fallback/cleanup/restore. sourceUfFallbackReject_restoreLoop_dfsFields preserves pred/root/enabled-level payloads, original reverse/child/interval dictionaries and every original row array through loop, handling possible restored-container aliases. sourceUfFallbackReject_restoreLoop_dfsForestFields also preserves original forest, caller lp and original item parent/rank. sourceUfFallbackReject_restoreHelper_loopObservations binds all these observations and loop state to the actual full-helper FINAL state.

Exact domain: fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership and lp not self, forest72, payload reads/item typing; actual caller/fallback/cleanup/restore transitions. Forest roots retain original forest key-order completeness. Native row selections, saved contents and suffix frames are derived. No desired AFTER reads/frames/owners/contents, SourceOuterMemory or unchanged-state premise.

Acceptance met for actual loop state and DFS/forest/item preservation to final helper. Five roots registered; focused pinned Lean logs/cache counts and finite binding retained in witnesses/uf_fallback_loop. Recursive source gate pending preserved256MiB failure; whole statuses unchanged.

AUDITBOUNDARY

Next exact lemma/tactic: sourceUfFallbackReject_restoreHelper_dfsReferences — propagate three caller DFS references from actual helper prefix through native row/interleave/reverse/forest/loop suffix frames; combine final helper observations and bind reject counter/return.

Residual: caller DFS references, reject counter/return, dispatch/catch, chronological original membership flags/caller histories, native BEFORE-domain derivations, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.
'''
expr=repr(p).replace('AUDITBOUNDARY',"Controller boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.")
s=s[:a]+'progress='+expr+'\n'+s[b:]
Path('/tmp/lnf-fallback-loop-register.py').write_text(s)
Path('/tmp/fallback-loop-review.md').write_text('# Actual fallback loop and final helper — R01 turn295\n\n'+closed+'\n\nDomain: '+domain+'\n\nAcceptance: native saved parent/type/count contents and tuple/outer ownership come from prior actual-run derivations. Capture freshness separates saved dictionaries from restored original targets, and original reads handle permitted parent/type aliases. Actual native loop restoration produces original dictionary/count contents and caller references/schedule. Pointer frames derive original pred/root/level receivers through failed fallback and restore. Dictionary/array frames handle restored-container aliases explicitly. Loop parent/rank frames preserve restored original forest items. Actual full-helper tuple/receiver inversion binds these to final helper state. Caller DFS references, counter/return and outer catch/caller scope remain unproved. No whole rollback promotion.\n\nResidual: '+residual+'\n')
s=Path('/tmp/validate-fallback-forest-dfs.py').read_text().replace('uf_fallback_forest_dfs','uf_fallback_loop').replace('fallback-forest-dfs','fallback-loop').replace('UF_FALLBACK_FOREST_DFS_SOURCE_BINDING','UF_FALLBACK_LOOP_SOURCE_BINDING')
a=s.index("+[Path('/tmp')/n for n in [");b=s.index('\nfor path in paths:',a)
s=s[:a]+"+[Path('/tmp')/n for n in ['create-fallback-loop-state.py','create-fallback-loop-dfs.py','finish-fallback-loop-pointer.py','create-fallback-loop-forest.py','create-fallback-helper-loop.py','prepare-fallback-loop-metadata.py','lnf-fallback-loop-register.py','lnf-fallback-loop-register.log','validate-fallback-loop.py']]\npaths += sorted(Path('/tmp').glob('lnf-fallback-loop-state-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-loop-dfs-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-helper-loop-*.log'))\n"+s[b:]
s=s.replace('len(roots)==4','len(roots)==5').replace('PASS four','PASS five')
Path('/tmp/validate-fallback-loop.py').write_text(s)
print('Prepared five-root loop binding, registration and source-scope review.')
