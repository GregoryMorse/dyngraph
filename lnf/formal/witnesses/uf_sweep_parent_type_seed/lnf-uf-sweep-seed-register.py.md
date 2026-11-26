import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfSweepParentTypeSeed']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==1
closed='sourceUfSweep_parentTypeSeed derives both actual initial loopParent/looptype dictionaries: exactly zero on the predecessor iteration keys plus vertex zero, absent elsewhere. It derives equality of both comprehension key domains through actual fresh allocation/native-write frames, handles zero already present and repeated iteration keys, and preserves maintained backend storage and predecessor registry.'
domain='Only BEFORE MaintainedBackendStorage, predecessor GraphCellRegistry and actual SourceUfSweepParentTypeSeedRun. Each comprehension reads its own actual current predecessor key order, allocates an empty dictionary and performs native ordered writes; then two actual zero overrides. No AFTER contents/frame/domain equality or SourceOuterMemory premise. NONHEADER=0 is source-bound. Order uniqueness/key completeness and physical iterator details are separate.'
residual='R01/D3/snapshot_binding partial. Next sourceUfSweep_disjointSetSeed: bind graph.DisjointSet(pred.keys()) and derive actual fresh lp/forest initialization from the SAME preserved predecessor key domain using existing SourceOfflineDsuConstructorRun/sourceOfflineDsuConstructorRun_memory and forest lemmas. Then bind sweep loop/results and rebuild counters. Compose initializer ownership and chronological fixed-vertex history, scratch/forest/DSU layout and other rejection paths. Jungle/clock/current semantic-node correspondence open. Recursive binding pending preserved 256MiB failure; finite seed leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_rebuild_sweep_inputs/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_sweep_parent_type_seed';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-sweep-parent-type-seed-5.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Pinned focused Lean build passed: one public root. First attempt exposed an unused unconstrained declaration and unavailable convert tactic; second uses direct owner transport and explicit function equalities; third supplies backend parameters for final history; fourth names final dictionary key-order witnesses; fifth explicitly qualifies Value.integer in function equalities. All failed sources/logs retained. Existing actual native mutation/history frames reused. Recursive source-binding validation remains pending the PRIOR unchanged 256MiB failures under witnesses/uf_reject_guards; not rerun this turn. No runtime source or existing checker/guard/cap changed, no whole claim advanced.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn260 actual UF sweep parent/type seed: '+closed+' Exact domain: '+domain+' Acceptance met for actual parent/type seed contents, domain and retained storage/registry; DSU constructor and sweep loop remain open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. One changed target passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. One Lean root registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn260: actual UF sweep parent/type seed\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Bind actual DisjointSet predecessor-key constructor, then sweep history/results','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':1,'closed_finite_clause':closed,'next_lemma':'sourceUfSweep_disjointSetSeed','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn260; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for actual parent/type seed contents, domain and retained storage/registry; DSU constructor and sweep loop remain open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. One Lean root registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered one focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
