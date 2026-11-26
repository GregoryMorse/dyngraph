import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfFallbackGraphSets', 'SourceUfFallbackGraphRows', 'SourceUfFallbackPairedGraphRollback']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==4
closed='sourceUfRebuild_graphSetFrame protects graph-role sets through actual fresh DFS construction and traversal, separating them from fresh visited. sourceUfFallbackFailure_graphSetFrame extends this through the interrupted sweep with exact owners. sourceUfFallbackReject_graphRows preserves both graph dictionaries and every original referenced row through actual insertion DFS, fallback counter write and failing fallback. sourceUfFallbackReject_pairedGraphRollback composes actual paired insertion and conditional discard to recover all original graph dictionary reads and integer set memberships, allowing endpoint aliasing and self edges.'
domain='Fixed registered-vertex edge updates. Native BEFORE CallerGraphStorage, actual endpoint reads and original Boolean membership equivalences, native caller private ownership, actual paired add/insertion DFS/fallback counter write/failing fallback/conditional cleanup. Generic rebuild-set roots use BEFORE live, graph registry, native set type and graphSuccessorRole ownership. No desired AFTER reads, owners, contents or frames, SourceOuterMemory or unchanged-state premises. Membership flags remain chronological caller obligations; graph scope is integer membership, not set list order.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreHelper_graphRollback: transport original graph observations through registration/capture and actual full helper, then compose backend observations and reject tail. Chronological membership flag derivation, original pre-call counter binding, outer dispatch/catch, chronological caller histories and native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_fallback_reject_state/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_fallback_graph_rollback';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-fallback-paired-graph-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Three changed modules successfully compiled, four public roots, pinned Lean4.35.0-rc3. Initial graph-set heap placeholders and graph dictionary role simplification failed; fixes retained with failed logs. Graph sets compiled in the intermediate command; final paired command reused that exact cache and compiled row/rollback modules. No whole row promotion; recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn297 actual failing fallback paired graph rollback: '+closed+' Exact domain: '+domain+' Acceptance: general graph dictionary/row preservation and actual paired cleanup recover original integer memberships, without desired AFTER premises. Caller preamble/helper/tail composition remains open. Four focused-pass roots registered, full scopes partial; recursive gate pending preserved256MiB failure. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn297: actual failing fallback paired graph rollback\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Compose graph rollback with original capture/registration, actual full restore helper and reject tail','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':4,'closed_finite_clause':closed,'next_lemma':'sourceUfFallbackReject_restoreHelper_graphRollback','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn297; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; original witness retained.\n\nClosed: sourceUfRebuild_graphSetFrame protects graph sets through actual fresh DFS construction/traversal, distinguishing fresh visited. sourceUfFallbackFailure_graphSetFrame extends through interrupted sweep with exact owners. sourceUfFallbackReject_graphRows protects both graph dictionaries and every referenced row through actual insertion DFS/fallback increment/failing rebuild. sourceUfFallbackReject_pairedGraphRollback recovers original graph dictionary reads and all integer set memberships through actual paired insertion and recorded-flag conditional cleanup. Endpoint rows may alias and x=y is allowed; set list order is not claimed.\n\nExact domain: fixed registered vertices; native BEFORE CallerGraphStorage, caller private owner, original endpoint reads and Boolean membership equivalences; actual add/DFS/increment/failure/cleanup. Freshness, contents and frames derived; no desired AFTER premises, SourceOuterMemory or unchanged-state premise. Flags require later chronological caller binding. Generic graph set roots retain native BEFORE live/graph/type/graph ownership.\n\nAcceptance met: four general roots in three modules compiled under pinned Lean; cache reused. Failed placeholder and role-simplification attempts retained. Evidence/finite binding: witnesses/uf_fallback_graph_rollback. Whole statuses unchanged; recursive source gate pending preserved256MiB failure.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.\n\nNext exact lemma/tactic: sourceUfFallbackReject_restoreHelper_graphRollback — transport actual graph rollback across original capture/registration and full helper, compose existing backend observations and reject tail; use native graph frames, not assumed output observations.\n\nResidual: chronological flags and original pre-call counter binding; outer dispatch/catch, caller histories/native BEFORE-domain derivations; DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.\n'

assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered four successfully compiled Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
