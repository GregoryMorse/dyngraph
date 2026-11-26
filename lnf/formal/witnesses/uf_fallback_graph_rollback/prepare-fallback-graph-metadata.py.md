from pathlib import Path
import ast,re
f=Path('lnf/formal')
modules=['SourceUfFallbackGraphSets','SourceUfFallbackGraphRows','SourceUfFallbackPairedGraphRollback']
closed='sourceUfRebuild_graphSetFrame protects graph-role sets through actual fresh DFS construction and traversal, separating them from fresh visited. sourceUfFallbackFailure_graphSetFrame extends this through the interrupted sweep with exact owners. sourceUfFallbackReject_graphRows preserves both graph dictionaries and every original referenced row through actual insertion DFS, fallback counter write and failing fallback. sourceUfFallbackReject_pairedGraphRollback composes actual paired insertion and conditional discard to recover all original graph dictionary reads and integer set memberships, allowing endpoint aliasing and self edges.'
domain='Fixed registered-vertex edge updates. Native BEFORE CallerGraphStorage, actual endpoint reads and original Boolean membership equivalences, native caller private ownership, actual paired add/insertion DFS/fallback counter write/failing fallback/conditional cleanup. Generic rebuild-set roots use BEFORE live, graph registry, native set type and graphSuccessorRole ownership. No desired AFTER reads, owners, contents or frames, SourceOuterMemory or unchanged-state premises. Membership flags remain chronological caller obligations; graph scope is integer membership, not set list order.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreHelper_graphRollback: transport original graph observations through registration/capture and actual full helper, then compose backend observations and reject tail. Chronological membership flag derivation, original pre-call counter binding, outer dispatch/catch, chronological caller histories and native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
old=Path('/tmp/lnf-fallback-reject-state-register.py').read_text()
s=old.replace('uf_fallback_reject_state','uf_fallback_graph_rollback').replace('fallback-reject-state','fallback-graph').replace('turn296','turn297')
for name,value in [('modules',modules),('closed',closed),('domain',domain),('residual',residual)]:
    if name=='modules':s=re.sub(r'modules=\[[^\n]+\]',lambda m:'modules='+repr(value),s,count=1)
    else:s=re.sub(r'^'+name+r'=[^\n]+',lambda m:name+'='+repr(value),s,count=1,flags=re.M)
s=s.replace('len(roots)==6','len(roots)==4').replace("'registered_new_roots':6","'registered_new_roots':4")
s=s.replace('witnesses/uf_fallback_loop/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_fallback_reject_state/CONTROLLER_AUDIT_BOUNDARY.json')
s=s.replace("['lnf-fallback-helper-observations-1.log','lnf-fallback-reject-counter-4.log']","['lnf-fallback-paired-graph-1.log']")
s=re.sub(r"'notes':'[^']*'",lambda m:"'notes':"+repr('Three changed modules successfully compiled, four public roots, pinned Lean4.35.0-rc3. Initial graph-set heap placeholders and graph dictionary role simplification failed; fixes retained with failed logs. Graph sets compiled in the intermediate command; final paired command reused that exact cache and compiled row/rollback modules. No whole row promotion; recursive source gate remains pending preserved256MiB failure.'),s,count=1)
a=s.index("review='R01");b=s.index("\nrow['remaining']",a)
s=s[:a]+"review='R01 turn297 actual failing fallback paired graph rollback: '+closed+' Exact domain: '+domain+' Acceptance: general graph dictionary/row preservation and actual paired cleanup recover original integer memberships, without desired AFTER premises. Caller preamble/helper/tail composition remains open. Four focused-pass roots registered, full scopes partial; recursive gate pending preserved256MiB failure. Residual: '+residual"+s[b:]
s=s.replace('actual fallback caller DFS references and reject-state observations','actual failing fallback paired graph rollback').replace('sourceUfFallbackReject_pairedGraphRollback\',\'recursive','sourceUfFallbackReject_restoreHelper_graphRollback\',\'recursive')
s=s.replace('Derive paired graph dictionary/cell preservation through actual failed fallback and compose chronological cleanup/helper/reject tail','Compose graph rollback with original capture/registration, actual full restore helper and reject tail')
a=s.index("progress='# Current proof state");b=s.index('\nassert len(progress.split())',a)
p='''# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn297; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; original witness retained.

Closed: sourceUfRebuild_graphSetFrame protects graph sets through actual fresh DFS construction/traversal, distinguishing fresh visited. sourceUfFallbackFailure_graphSetFrame extends through interrupted sweep with exact owners. sourceUfFallbackReject_graphRows protects both graph dictionaries and every referenced row through actual insertion DFS/fallback increment/failing rebuild. sourceUfFallbackReject_pairedGraphRollback recovers original graph dictionary reads and all integer set memberships through actual paired insertion and recorded-flag conditional cleanup. Endpoint rows may alias and x=y is allowed; set list order is not claimed.

Exact domain: fixed registered vertices; native BEFORE CallerGraphStorage, caller private owner, original endpoint reads and Boolean membership equivalences; actual add/DFS/increment/failure/cleanup. Freshness, contents and frames derived; no desired AFTER premises, SourceOuterMemory or unchanged-state premise. Flags require later chronological caller binding. Generic graph set roots retain native BEFORE live/graph/type/graph ownership.

Acceptance met: four general roots in three modules compiled under pinned Lean; cache reused. Failed placeholder and role-simplification attempts retained. Evidence/finite binding: witnesses/uf_fallback_graph_rollback. Whole statuses unchanged; recursive source gate pending preserved256MiB failure.

AUDITBOUNDARY

Next exact lemma/tactic: sourceUfFallbackReject_restoreHelper_graphRollback — transport actual graph rollback across original capture/registration and full helper, compose existing backend observations and reject tail; use native graph frames, not assumed output observations.

Residual: chronological flags and original pre-call counter binding; outer dispatch/catch, caller histories/native BEFORE-domain derivations; DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.
'''
s=s[:a]+'progress='+repr(p).replace('AUDITBOUNDARY',"Controller boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.")+'\n'+s[b:]
s=s.replace('Registered six successfully compiled Lean roots','Registered four successfully compiled Lean roots')
Path('/tmp/lnf-fallback-graph-register.py').write_text(s)
# Finite file/source binding retains predecessor and its immutable module hashes.
s=(f/'source_uf_fallback_reject_state_binding.py').read_text()
s=s.replace("MODULES="+repr(['SourceUfFallbackHelperReferences', 'SourceUfFallbackHelperObservations', 'SourceUfFallbackReturnObservations', 'SourceUfFallbackCounterFrame', 'SourceUfFallbackRejectCounter']), 'MODULES='+repr(modules))
s=s.replace('UF_FALLBACK_LOOP_SOURCE_BINDING','UF_FALLBACK_REJECT_STATE_SOURCE_BINDING').replace('len(roots)==6','len(roots)==4')
s=s.replace('UF_FALLBACK_REJECT_STATE_SOURCE_BINDING.json\'\n    if args.write','UF_FALLBACK_GRAPH_ROLLBACK_SOURCE_BINDING.json\'\n    if args.write')
# Replace object strings using Python AST locations for literal values.
tree=ast.parse(s);replacements=[]
for node in ast.walk(tree):
 if isinstance(node,ast.Dict):
  for key,value in zip(node.keys,node.values):
   if isinstance(key,ast.Constant) and isinstance(value,ast.Constant) and key.value in ['scope','before_domain','native_boundary','residual']:
    text={'scope':closed,'before_domain':domain,'native_boundary':'Actual paired graph rollback through failing fallback and cleanup; caller/helper/tail binding remains open.','residual':residual}[key.value]
    lines=s.splitlines(keepends=True);start=sum(map(len,lines[:value.lineno-1]))+value.col_offset;end=sum(map(len,lines[:value.end_lineno-1]))+value.end_col_offset;replacements.append((start,end,repr(text)))
for a,b,text in sorted(replacements,reverse=True):s=s[:a]+text+s[b:]
s=s.replace('Finite fallback reject-state binding passed','Finite fallback graph-rollback binding passed')
(f/'source_uf_fallback_graph_rollback_binding.py').write_text(s)
Path('/tmp/fallback-graph-review.md').write_text('# Actual failing fallback paired graph rollback — R01 turn297\n\n'+closed+'\n\nDomain: '+domain+'\n\nAcceptance: fresh allocation and ownership separate graph cells from visited; actual scan/descent preserve sets. Existing saved-dictionary theorem applies to native graph dictionary role. Interrupted sweep preserves all existing objects and owners. Actual counter write frames native sets/dictionaries. General paired-add/conditional-discard cancellation permits aliased endpoints; no replay or AFTER assumptions.\n\nResidual: '+residual+'\n')
s=Path('/tmp/validate-fallback-reject-state.py').read_text().replace('uf_fallback_reject_state','uf_fallback_graph_rollback').replace('fallback-reject-state','fallback-graph').replace('UF_FALLBACK_REJECT_STATE_SOURCE_BINDING','UF_FALLBACK_GRAPH_ROLLBACK_SOURCE_BINDING').replace('len(roots)==6','len(roots)==4').replace('PASS six','PASS four')
a=s.index("+[Path('/tmp')/n for n in [");b=s.index('\nfor path in paths:',a)
s=s[:a]+"+[Path('/tmp')/n for n in ['create-fallback-graph.py','create-fallback-graph-rows.py','create-fallback-paired-graph.py','prepare-fallback-graph-metadata.py','lnf-fallback-graph-register.py','lnf-fallback-graph-register.log','validate-fallback-graph.py']]\npaths += [Path('/tmp')/n for n in ['lnf-fallback-graph-sets-1.log','lnf-fallback-graph-rows-1.log','lnf-fallback-paired-graph-1.log']]\n"+s[b:]
Path('/tmp/validate-fallback-graph.py').write_text(s)
print('Prepared four-root registration and finite binding')
