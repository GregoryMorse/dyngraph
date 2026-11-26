import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceDfsRegistrationSnapshotStep','SourceDfsRegistrationSnapshotHistory']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==7
closed='Actual fresh nonzero default registration histories derive updated six-field snapshot data, unique/complete and sound child/interval key orders, exact child/parent/interval row domains and a maintained reverse-clock frontier. Actual constructor plus history now needs no initial or intermediate snapshot read/frontier certificate.'
domain='Fixed-address default DFS constructor/registration support, native input graph before constructor, actual SourceDfsRegistrationHistory, distinct final registered labels excluding virtual zero. General history theorem takes ordinary initial storage/reads/registration invariant; constructor corollary derives them. No desired AFTER data, SourceOuterMemory or semantic Jungle premise.'
residual='Next sourceInitDfs_registration_nextSnapshotRestore_rowDomain: compose constructed registration snapshot reads with actual next capture and subsequent registration/restore, retaining unique nonzero registration scope. Then bind legal caller registration freshness/labels and derive semantic hierarchy/all17 entry production through legal mixed histories. Whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both papers remain open.'
reader=(f/'source_dfs_initial_snapshot_reads_binding.py').read_text()
reader=reader.replace('import source_caller_non_tree_deletion_snapshot_binding as preceding','import source_dfs_initial_snapshot_reads_binding as preceding')
reader=reader.replace("name = 'CALLER_NON_TREE_DELETION_SNAPSHOT_SOURCE_BINDING.json'","name = 'DFS_INITIAL_SNAPSHOT_READS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'DFS_INITIAL_SNAPSHOT_READS_SOURCE_BINDING.json'","path=FORMAL/'DFS_REGISTRATION_SNAPSHOT_READS_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for chronological non-tree deletion snapshot, next capture and registration/restore.','Versioned binding for actual fresh default DFS registration snapshot histories.')
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
reader=reader.replace('Versioned binding for chronological actual non-tree deletion hierarchy, fields and graph contents.','Versioned binding for chronological non-tree deletion snapshot, next capture and registration/restore.')
reader=reader.replace('Non-tree deletion history binding changed','Non-tree deletion snapshot binding changed').replace('Caller non-tree deletion history source binding passed','Caller non-tree deletion snapshot source binding passed')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_dfs_registration_snapshot_reads_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_dfs_registration_snapshot_reads_binding.py'),'--write'],check=True)
savedObserved=f/'witnesses/dfs_registration_snapshot_reads/CURRENT_CONTROLLER_RESULT.json'
observed=json.loads((savedObserved if savedObserved.exists() else Path('.lnf-grind/result.json')).read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/dfs_initial_snapshot_reads/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json'])
assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/dfs_registration_snapshot_reads';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:
        json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
for name in ['lnf-registration-snapshot-step-1.log','lnf-registration-snapshot-step-2.log','lnf-registration-snapshot-step-3.log','lnf-registration-snapshot-history-1.log','lnf-registration-snapshot-history-2.log','lnf-registration-snapshot-history-3.log']:
    p=Path('/tmp')/name;raw=p.read_bytes()
    (a/(p.name+'.md')).write_bytes(raw)
    (a/(p.name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+p.name+'.md\n')
finalLog=(a/'lnf-registration-snapshot-history-3.log.md').read_text()
assert 'Build: 1 compiled,' in finalLog
hits=int(re.search(r'(\d+) exact cache hits',finalLog).group(1))
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'attempts_per_target':[3,3],'compiled_per_pass':[1,1],'exact_cache_hits_per_pass':[272,hits],'prior_errors':'One-step key order uses existing nodup_append and explicit root instantiation; all attempts retained, statements/guards preserved.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3')
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn195 registration snapshot history: '+closed+' Exact domain: '+domain+' Acceptance met for six-field reads through actual fresh registration histories. Lean4.35.0-rc3 focused passes: two changed modules, cache count retained in focused results; all attempt logs/SHA retained. Seven roots and versioned binding registered for trusted capture/controller audit; no whole row promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn195: registration snapshot reads/history\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 actual fresh registration snapshot histories','acceptance':'Derive six-field snapshot reads, exact row domains and clock frontier from actual constructor/fresh registration history without intermediate data certificates','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':7,'closed_finite_clause':closed,'next_lemma':'sourceInitDfs_registration_nextSnapshotRestore_rowDomain','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn195; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for six-field reads through actual fresh registration histories. Lean4.35.0-rc3 passed: two changed modules, exact cache count in evidence. Six attempt logs/SHA retained. Seven roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered seven registration snapshot/history roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
