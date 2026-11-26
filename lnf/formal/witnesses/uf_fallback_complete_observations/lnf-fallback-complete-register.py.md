import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfFallbackHelperGraph', 'SourceUfFallbackRestoreGraphRollback', 'SourceUfFallbackSnapshotObservations', 'SourceUfFallbackOriginalCounter']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==6
closed='sourceUfFallbackReject_restoreHelper_graphFrame protects actual cleanup graph dictionaries, graph sets and owners through the full helper. sourceUfFallbackReject_restoreHelper_graphRollback derives chronological membership flags from the actual fixed-vertex preamble and restores original graph dictionary reads and integer row memberships. sourceUfFallbackReject_restoreHelper_snapshotObservations and sourceUfFallbackReject_return_snapshotObservations compose full backend/graph snapshots through helper and reject tail. sourceUfInsertionPreamble_rejectedCounter transports the original counter through capture, registration, paired insertion and DFS; sourceUfFallbackReject_originalCounterAndCompletion derives final original-counter-plus-one and logical-error completion through actual fallback failure, cleanup, helper and reject tail.'
domain='Fixed registered-vertex edge updates; native original maintained-backend/graph registries, payload reads, auxiliary/loop-parent/forest ownership and typed saved rows; actual preamble, paired insertion, DFS, counter increment, failed fallback, cleanup, helper and reject return. Chronological membership flags are derived, allowing endpoint aliasing. Original-counter root requires native original rejected_ops read and non-frame token. Complete forest observations require native original forest completeness. No desired AFTER reads, owners, contents or frames, SourceOuterMemory or unchanged-state premises. Graph restoration concerns integer membership, not set enumeration order.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_dispatchBinding: bind concrete prepared fallback branch dispatch/catch and receiver addresses to these chronological runs, then review exact whole-D3 scope. Actual legal caller histories and native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_fallback_graph_rollback/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_fallback_complete_observations';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-fallback-helper-graph-1.log', 'lnf-fallback-restore-graph-1.log', 'lnf-fallback-snapshot-observations-1.log', 'lnf-fallback-original-counter-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Four changed modules successfully compiled, six public roots, pinned Lean4.35.0-rc3. Each changed target checked once with exact cache reuse. No whole row promotion; recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn298 complete failing-fallback snapshot and original counter observations: '+closed+' Exact domain: '+domain+' Acceptance: general chronological graph/backend snapshot restoration plus original counter increment and logical-error completion, without desired AFTER premises. Six focused-pass roots registered; full scopes partial and recursive gate pending preserved256MiB failure. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-render-stream.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn298: complete failing-fallback snapshot and original counter observations\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Bind concrete prepared fallback dispatch/catch and receiver addresses to chronological restoration runs, then review whole D3','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':6,'closed_finite_clause':closed,'next_lemma':'sourceUfFallbackReject_dispatchBinding','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn298; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; original witness retained.\n\nClosed: sourceUfFallbackReject_restoreHelper_graphFrame and sourceUfFallbackReject_restoreHelper_graphRollback protect cleanup graph storage through the actual helper and recover original graph reads/integer memberships. The latter derives membership flags through actual fixed-vertex preamble. sourceUfFallbackReject_restoreHelper_snapshotObservations and sourceUfFallbackReject_return_snapshotObservations compose full graph/backend snapshots through helper/reject tail. sourceUfInsertionPreamble_rejectedCounter transports original counter through capture/registration/insertion/DFS; sourceUfFallbackReject_originalCounterAndCompletion derives original counter plus one and logical-error completion through failed fallback/cleanup/helper/tail.\n\nExact domain: fixed registered vertices; native original backend/graph storage, typed saved rows, payload reads, caller/auxiliary/loop-parent/forest ownership; actual chronological source runs. Full forest observations require original forest completeness; original-counter clause requires original counter read and non-frame token. No desired AFTER reads/owners/contents/frames, SourceOuterMemory or unchanged-state premise. Endpoint aliasing allowed; graph scope is integer membership, not set enumeration order.\n\nAcceptance met: six general roots in four changed modules passed pinned Lean4.35.0-rc3, each target checked once with exact cache reuse. Evidence/finite binding: witnesses/uf_fallback_complete_observations. Whole statuses unchanged; recursive source gate pending preserved256MiB failure.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. This batch awaits trusted capture/controller audit.\n\nNext exact lemma/tactic: sourceUfFallbackReject_dispatchBinding — invert concrete prepared fallback dispatch/catch and receiver reads, compose existing chronological restoration observations, and review exact whole-D3 statement/domain before any additional layer.\n\nResidual: concrete outer dispatch/catch and receivers; actual legal caller histories/native BEFORE-domain derivations; DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.\n'

assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered six successfully compiled Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
