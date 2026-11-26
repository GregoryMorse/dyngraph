import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfRebuildPredecessor']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='maintainedHistory_otherGraphRegistry transports an arbitrary graph registry through actual maintained backend history; sourceUfRebuild_predecessorRegistry transports the ordinary BEFORE predecessor registry through the actual first UF rebuild statement. Aliased graph dictionaries/shared set cells are allowed. Both roots use actual primitive/history induction, with no unchanged AFTER heap assumption.'
domain='Only BEFORE StorageLive, actual DFS successor GraphCellRegistry, predecessor GraphCellRegistry and actual SourceUfRebuildDfsRun. No self ownership, graph separation, AFTER storage/frame/read/ownership premise or SourceOuterMemory input. General history transport additionally takes its ordinary BEFORE maintained backend storage. Native allocation, role and type frames derive all intermediate registries.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_sweepInputs: compose passed DFS result/input field roots, backend storage and predecessor registry for the SAME run, then bind actual _full_uf_sweep argument reads and results. Compose initializer ownership and chronological fixed-vertex history; rebuild counters, scratch/forest/DSU layout and other rejection paths remain. Jungle/clock/current semantic-node correspondence open. Recursive source binding pending preserved 256MiB failure; finite rebuild leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_rebuild_dfs_storage/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_rebuild_predecessor';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-rebuild-predecessor-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Pinned focused Lean build passed: two public roots; first focused attempt passed. Existing native allocation, role, type and graph mutation frames reused. Recursive source-binding validation remains pending the PRIOR unchanged 256MiB failures under witnesses/uf_reject_guards; not rerun this turn. No runtime source or existing checker/guard/cap changed, no whole claim advanced.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn258 actual DFS predecessor registry transport: '+closed+' Exact domain: '+domain+' Acceptance met for arbitrary graph registry preservation through actual backend history and predecessor registry through actual first rebuild statement. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. One changed target passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. Two Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn258: actual DFS predecessor registry transport\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Compose derived first-statement fields and both graph registries, then bind actual UF sweep/history','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceUfRebuild_sweepInputs','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn258; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for arbitrary graph registry preservation through actual backend history and predecessor registry through actual first rebuild statement. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. Two Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered two focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
