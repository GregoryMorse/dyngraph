import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceDfsInitialSnapshotReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='Actual default DFS construction derives all six native snapshot fields, unique and complete child/interval key orders, and the next actual capture contents and tuple, with no initial read certificate.'
domain='Actual SourceInitDfsRun with virtual root zero, check/depth false, arbitrary initial OwnedHeap and legal fresh allocations; next-capture conclusion requires actual SourceDfsSnapshotRun. Payload contains Python None parent, empty roots/children, interval [1,2] and reverse 1/2 to zero. No storage, semantic Jungle or desired AFTER premises.'
residual='Next sourceDfsRegistrationHistory_snapshotReads: induct actual registration history, use native add-node payload updates to construct updated six-field data and unique/complete key orders; compose initial constructor reads. Initial hierarchy/all17 production for legal mixed histories, whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_non_tree_deletion_snapshot_binding.py').read_text()
reader=reader.replace('import source_caller_non_tree_deletion_history_binding as preceding','import source_caller_non_tree_deletion_snapshot_binding as preceding')
reader=reader.replace("name = 'CALLER_NON_TREE_DELETION_HISTORY_SOURCE_BINDING.json'","name = 'CALLER_NON_TREE_DELETION_SNAPSHOT_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_NON_TREE_DELETION_SNAPSHOT_SOURCE_BINDING.json'","path=FORMAL/'DFS_INITIAL_SNAPSHOT_READS_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
reader=reader.replace('Versioned binding for chronological actual non-tree deletion hierarchy, fields and graph contents.','Versioned binding for chronological non-tree deletion snapshot, next capture and registration/restore.')
reader=reader.replace('Non-tree deletion history binding changed','Non-tree deletion snapshot binding changed').replace('Caller non-tree deletion history source binding passed','Caller non-tree deletion snapshot source binding passed')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_dfs_initial_snapshot_reads_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_dfs_initial_snapshot_reads_binding.py'),'--write'],check=True)
savedObserved=f/'witnesses/dfs_initial_snapshot_reads/CURRENT_CONTROLLER_RESULT.json'
observed=json.loads((savedObserved if savedObserved.exists() else Path('.lnf-grind/result.json')).read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_non_tree_deletion_snapshot/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json'])
assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/dfs_initial_snapshot_reads';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:
        json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
for name in ['lnf-initial-snapshot-1.log','lnf-initial-snapshot-2.log']:
    p=Path('/tmp')/name;raw=p.read_bytes()
    (a/(p.name+'.md')).write_bytes(raw)
    (a/(p.name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+p.name+'.md\n')
finalLog=(a/'lnf-initial-snapshot-2.log.md').read_text()
assert 'Build: 1 compiled,' in finalLog
hits=int(re.search(r'(\d+) exact cache hits',finalLog).group(1))
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'attempts_per_target':[2],'compiled_per_pass':[1],'exact_cache_hits_per_pass':[hits],'prior_errors':'Reserved initialize identifier renamed seed; no statement or guard change.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3')
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn194 constructor snapshot representation/capture: '+closed+' Exact domain: '+domain+' Acceptance met for native six-field initial reads and next capture from actual constructor. Lean4.35.0-rc3 focused passes: one changed module, cache count retained in focused results; all attempt logs/SHA retained. Two roots and versioned binding registered for trusted capture/controller audit; no whole row promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn194: constructor snapshot reads/capture\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 initial snapshot representation','acceptance':'Derive all six initial native fields and unique complete row orders through actual constructor, then bind actual capture','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceDfsRegistrationHistory_snapshotReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn194; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for native six-field initial reads and next capture from actual constructor. Lean4.35.0-rc3 passed: one changed module, exact cache count in evidence. Two attempt logs/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered two constructor snapshot/capture roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
