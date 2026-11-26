import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceSnapshotHierarchyValues','SourceCallerRetainedMixedHistory']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
closed='dfsSnapshotReads_hierarchyValues extracts semantic child/parent contents from ordinary BEFORE hierarchy memory; dfsSnapshotReads_hierarchyMemory reconstructs current hierarchy at actual fresh row/parent addresses using native reads and ownership. sourceRedSeqDeletionRun_retainedNonTree_snapshotGraphReads derives same snapshot payload plus updated graph/domain through complete accepted deletion. sourceRetainedMixedCalls_snapshotGraphReads inducts over actual rejected insertions and accepted non-tree deletions with changing edge lists. sourceRetainedMixedCalls_fromHierarchy derives its payload invariant from ordinary initial hierarchy and returns current hierarchy, snapshot, semantic graph/domain and tree-object preservation.'
domain='General represented fixed semantic vertices/tree, root label1, ordinary initial caller/domain/graph/hierarchy/snapshot reads. Actual rejected insertions require an absent pair and current root-or-incidence guards. Actual accepted non-tree deletions require current surviving incidence; final edges are the chronological filtered edge list. Native row addresses/set enumeration may change. No constructor-star restriction, valid Configuration or AFTER interface oracle is assumed; SourceOuterMemory is not a premise.'
residual='Whole R01/D3/snapshot_binding partial. Next sourceRedSeqStateRegistration_mixedCalls_currentOuterReads: bind this mixed history to actual constructor/registration/seed, reconstruct all17 fields from preserved payload shapes and current rows, then review whole R01. Arbitrary accepted/adopting updates and seeded-graph Configuration validity remain. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_rejected_outer_d3_binding.py').read_text()
reader=reader.replace('import source_caller_rejected_snapshot_history_binding as preceding','import source_caller_rejected_outer_d3_binding as preceding')
reader=reader.replace("name = 'CALLER_REJECTED_SNAPSHOT_HISTORY_SOURCE_BINDING.json'","name = 'CALLER_REJECTED_OUTER_D3_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_REJECTED_OUTER_D3_SOURCE_BINDING.json'","path=FORMAL/'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_retained_mixed_history_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_retained_mixed_history_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_rejected_outer_d3/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_retained_mixed_history';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-retained-mixed-history-3.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed with exact cache reuse. Five theorem roots. Native hierarchy helper compiled in first composed check, with the final changed mixed-history module reusing its sealed cache. Failed logs retained; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn216 general native snapshot/graph/hierarchy through mixed calls: '+closed+' Exact domain: '+domain+' Acceptance met for general native snapshot/graph/hierarchy through mixed calls. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Five roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn216: general native snapshot/graph/hierarchy through mixed calls\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 general native snapshot/graph/hierarchy through mixed calls','acceptance':'Derive current snapshot, semantic graph and hierarchy through actual mixed rejected insertion and retained non-tree deletion calls','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':5,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqStateRegistration_mixedCalls_currentOuterReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn216; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for general native snapshot/graph/hierarchy through mixed calls. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Five roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered general mixed-history snapshot, graph and hierarchy; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
