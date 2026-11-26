import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRetainedD3JungleGuards','SourceCallerSeededRetainedD3Jungle']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='sourceRetainedD3Calls_currentJungleGuards transports SAME Jungle/clock through actual retained D3 history and derives both literal guards at relocated row addresses. sourceRedSeqStateRegistration_d3Calls_currentJungleGuards derives initial reads/Jungle from actual root construction, registration and seed edges, then binds current graph, caller tuple/environment and both guards.'
domain='Fixed registered vertices; actual rejected absent-pair insertions with retained incidence, accepted non-adopting insertions and non-tree deletions with surviving incidence. First root uses ordinary BEFORE caller/graph/snapshot/all17 reads and Jungle correspondence; second derives those from actual constructor/registration/seed. Guard results preserve same tree, Jungle, clock, all old objects/fields/subscripts. No desired AFTER premises or SourceOuterMemory input. Structural Jungle does not establish arbitrary seeded Configuration validity.'
residual='R01/D3/snapshot_binding partial. Existing constructedOuterJungle and seedOuterJungle already derive finite entry semantics; do not reconstruct them. Next sourceUfRebuild_sweepCounterSnapshotReads: from ordinary BEFORE caller storage/private owner/native DFS snapshot reads and SAME actual sweep-plus-counter run, derive unchanged snapshot reads via private-memory and named-field frames. Then compose UF actual capture/restore caller. Whole D3 legal-history/domain review remains; adopting/tree-deleting histories, D1/D2, repair/caller correctness, Counter/library realization, recursive binding (preserved256MiB failure), totality/physical/cost and both papers open. Correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_init_normal/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_retained_d3_jungle';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-retained-jungle-2.log','lnf-seeded-retained-jungle-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Both changed targets passed under Lean4.35.0-rc3: 1/700 and 1/701 compiled/cache. First target initial missing DecidableEq declaration diagnostic retained/fixed; second passed first attempt. No unchanged rechecking or full audit. Finite predecessor module/source hash binding only; recursive ancestor gate pending preserved256MiB failure. No source/checker/resource or whole-scope status change.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn272 actual retained D3 histories and constructed caller Jungle guards: '+closed+' Exact domain: '+domain+' Acceptance met for both endpoint D3 guards across the explicit native retained history and constructor/seed specialization; unrestricted legal histories and realization remain open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. One changed target passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. Two Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn272: actual retained D3 histories and constructed caller Jungle guards\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Bind native UF sweep/counter snapshot frames to actual capture/restore caller','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceUfRebuild_sweepCounterSnapshotReads','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn272; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for both endpoint D3 guards across the explicit native retained history and constructor/seed specialization; unrestricted legal histories and realization remain open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. Two Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered two focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
