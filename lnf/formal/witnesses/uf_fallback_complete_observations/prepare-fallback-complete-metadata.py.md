from pathlib import Path
import ast,re
f=Path('lnf/formal')
modules=['SourceUfFallbackHelperGraph','SourceUfFallbackRestoreGraphRollback','SourceUfFallbackSnapshotObservations','SourceUfFallbackOriginalCounter']
closed='sourceUfFallbackReject_restoreHelper_graphFrame protects actual cleanup graph dictionaries, graph sets and owners through the full helper. sourceUfFallbackReject_restoreHelper_graphRollback derives chronological membership flags from the actual fixed-vertex preamble and restores original graph dictionary reads and integer row memberships. sourceUfFallbackReject_restoreHelper_snapshotObservations and sourceUfFallbackReject_return_snapshotObservations compose full backend/graph snapshots through helper and reject tail. sourceUfInsertionPreamble_rejectedCounter transports the original counter through capture, registration, paired insertion and DFS; sourceUfFallbackReject_originalCounterAndCompletion derives final original-counter-plus-one and logical-error completion through actual fallback failure, cleanup, helper and reject tail.'
domain='Fixed registered-vertex edge updates; native original maintained-backend/graph registries, payload reads, auxiliary/loop-parent/forest ownership and typed saved rows; actual preamble, paired insertion, DFS, counter increment, failed fallback, cleanup, helper and reject return. Chronological membership flags are derived, allowing endpoint aliasing. Original-counter root requires native original rejected_ops read and non-frame token. Complete forest observations require native original forest completeness. No desired AFTER reads, owners, contents or frames, SourceOuterMemory or unchanged-state premises. Graph restoration concerns integer membership, not set enumeration order.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_dispatchBinding: bind concrete prepared fallback branch dispatch/catch and receiver addresses to these chronological runs, then review exact whole-D3 scope. Actual legal caller histories and native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
s=Path('/tmp/lnf-fallback-graph-register.py').read_text().replace('turn297','turn298')
s=s.replace("a=f/'witnesses/uf_fallback_graph_rollback'","a=f/'witnesses/uf_fallback_complete_observations'")
s=s.replace('witnesses/uf_fallback_reject_state/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_fallback_graph_rollback/CONTROLLER_AUDIT_BOUNDARY.json')
for name,value in [('modules',modules),('closed',closed),('domain',domain),('residual',residual)]:
 pattern=r'modules=\[[^\n]+\]' if name=='modules' else r'^'+name+r'=[^\n]+'
 s=re.sub(pattern,lambda m:name+'='+repr(value),s,count=1,flags=re.M)
s=s.replace('len(roots)==4','len(roots)==6').replace("'registered_new_roots':4","'registered_new_roots':6")
s=s.replace("['lnf-fallback-paired-graph-1.log']",repr(['lnf-fallback-helper-graph-1.log','lnf-fallback-restore-graph-1.log','lnf-fallback-snapshot-observations-1.log','lnf-fallback-original-counter-1.log']))
s=re.sub(r"'notes':'[^']*'",lambda m:"'notes':"+repr('Four changed modules successfully compiled, six public roots, pinned Lean4.35.0-rc3. Each changed target checked once with exact cache reuse. No whole row promotion; recursive source gate remains pending preserved256MiB failure.'),s,count=1)
a=s.index("review='R01");b=s.index("\nrow['remaining']",a)
s=s[:a]+"review='R01 turn298 complete failing-fallback snapshot and original counter observations: '+closed+' Exact domain: '+domain+' Acceptance: general chronological graph/backend snapshot restoration plus original counter increment and logical-error completion, without desired AFTER premises. Six focused-pass roots registered; full scopes partial and recursive gate pending preserved256MiB failure. Residual: '+residual"+s[b:]
s=s.replace('actual failing fallback paired graph rollback','complete failing-fallback snapshot and original counter observations')
s=s.replace('/tmp/lnf-exhaustion-render.py','/tmp/lnf-render-stream.py')
s=s.replace('Compose graph rollback with original capture/registration, actual full restore helper and reject tail','Bind concrete prepared fallback dispatch/catch and receiver addresses to chronological restoration runs, then review whole D3')
s=s.replace("'next_lemma':'sourceUfFallbackReject_restoreHelper_graphRollback'","'next_lemma':'sourceUfFallbackReject_dispatchBinding'")
a=s.index("progress='# Current proof state");b=s.index('\nassert len(progress.split())',a)
p='''# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn298; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; original witness retained.

Closed: sourceUfFallbackReject_restoreHelper_graphFrame and sourceUfFallbackReject_restoreHelper_graphRollback protect cleanup graph storage through the actual helper and recover original graph reads/integer memberships. The latter derives membership flags through actual fixed-vertex preamble. sourceUfFallbackReject_restoreHelper_snapshotObservations and sourceUfFallbackReject_return_snapshotObservations compose full graph/backend snapshots through helper/reject tail. sourceUfInsertionPreamble_rejectedCounter transports original counter through capture/registration/insertion/DFS; sourceUfFallbackReject_originalCounterAndCompletion derives original counter plus one and logical-error completion through failed fallback/cleanup/helper/tail.

Exact domain: fixed registered vertices; native original backend/graph storage, typed saved rows, payload reads, caller/auxiliary/loop-parent/forest ownership; actual chronological source runs. Full forest observations require original forest completeness; original-counter clause requires original counter read and non-frame token. No desired AFTER reads/owners/contents/frames, SourceOuterMemory or unchanged-state premise. Endpoint aliasing allowed; graph scope is integer membership, not set enumeration order.

Acceptance met: six general roots in four changed modules passed pinned Lean4.35.0-rc3, each target checked once with exact cache reuse. Evidence/finite binding: witnesses/uf_fallback_complete_observations. Whole statuses unchanged; recursive source gate pending preserved256MiB failure.

AUDITBOUNDARY

Next exact lemma/tactic: sourceUfFallbackReject_dispatchBinding — invert concrete prepared fallback dispatch/catch and receiver reads, compose existing chronological restoration observations, and review exact whole-D3 statement/domain before any additional layer.

Residual: concrete outer dispatch/catch and receivers; actual legal caller histories/native BEFORE-domain derivations; DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.
'''
s=s[:a]+'progress='+repr(p).replace('AUDITBOUNDARY',"Controller boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. This batch awaits trusted capture/controller audit.")+'\n'+s[b:]
s=s.replace('Registered four successfully compiled Lean roots','Registered six successfully compiled Lean roots')
Path('/tmp/lnf-fallback-complete-register.py').write_text(s)
s=(f/'source_uf_fallback_graph_rollback_binding.py').read_text()
s=re.sub(r'^MODULES=.*',lambda m:'MODULES='+repr(modules),s,count=1,flags=re.M)
s=s.replace("['UF_FALLBACK_REJECT_STATE_SOURCE_BINDING.json']","['UF_FALLBACK_GRAPH_ROLLBACK_SOURCE_BINDING.json']")
s=s.replace('len(roots)==4','len(roots)==6')
s=s.replace("path=FORMAL/'UF_FALLBACK_GRAPH_ROLLBACK_SOURCE_BINDING.json'","path=FORMAL/'UF_FALLBACK_COMPLETE_OBSERVATIONS_SOURCE_BINDING.json'")
tree=ast.parse(s);replacements=[];lines=s.splitlines(keepends=True)
for node in ast.walk(tree):
 if isinstance(node,ast.Dict):
  for key,value in zip(node.keys,node.values):
   if isinstance(key,ast.Constant) and isinstance(value,ast.Constant) and key.value in ['scope','before_domain','native_boundary','residual']:
    valueText={'scope':closed,'before_domain':domain,'native_boundary':'Actual original preamble through failed fallback, full restore helper and rejection return; concrete dispatch/catch and native legal-history domain binding remain open.','residual':residual}[key.value]
    start=sum(map(len,lines[:value.lineno-1]))+value.col_offset;end=sum(map(len,lines[:value.end_lineno-1]))+value.end_col_offset;replacements.append((start,end,repr(valueText)))
for a,b,value in sorted(replacements,reverse=True):s=s[:a]+value+s[b:]
s=s.replace('Finite fallback graph-rollback binding passed','Finite fallback complete-observations binding passed')
(f/'source_uf_fallback_complete_observations_binding.py').write_text(s)
Path('/tmp/fallback-complete-review.md').write_text('# Failing-fallback snapshot and original counter observations — R01 turn298\n\n'+closed+'\n\nDomain: '+domain+'\n\nAcceptance: chronological original preamble supplies membership flags and registration identity. Native capture/registration/DFS frames preserve original counter. Existing actual helper graph frames preserve cleanup graph dictionaries/sets. General paired rollback and original captured frames recover graph observations; audited backend observation and reject-tail lemmas compose full snapshot. Existing actual fallback counter result gives original-counter-plus-one and completion. No finite replay substitutes for these universal kernel proofs. Concrete branch dispatch/catch and legal-history domain derivations still require proof.\n\nResidual: '+residual+'\n')
s=Path('/tmp/validate-fallback-graph.py').read_text().replace('uf_fallback_graph_rollback','uf_fallback_complete_observations').replace('UF_FALLBACK_GRAPH_ROLLBACK_SOURCE_BINDING','UF_FALLBACK_COMPLETE_OBSERVATIONS_SOURCE_BINDING').replace('len(roots)==4','len(roots)==6').replace('PASS four','PASS six')
s=s.replace('/tmp/fallback-graph-review.md','/tmp/fallback-complete-review.md')
a=s.index("+[Path('/tmp')/n for n in [");b=s.index('\nfor path in paths:',a)
files=['create-fallback-helper-graph.py','create-fallback-restore-graph-rollback.py','create-fallback-snapshot-observations.py','create-fallback-original-counter.py','prepare-fallback-complete-metadata.py','lnf-fallback-complete-register.py','lnf-fallback-complete-register.log','validate-fallback-complete.py','lnf-render-stream.py']
logs=['lnf-fallback-helper-graph-1.log','lnf-fallback-restore-graph-1.log','lnf-fallback-snapshot-observations-1.log','lnf-fallback-original-counter-1.log']
s=s[:a]+"+[Path('/tmp')/n for n in "+repr(files+logs)+']\n'+s[b:]
Path('/tmp/validate-fallback-complete.py').write_text(s)
print('Prepared six-root batch registration and finite binding')
