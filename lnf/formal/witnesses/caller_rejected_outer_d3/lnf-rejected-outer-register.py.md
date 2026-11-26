import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRejectedOuterReads','SourceCallerRejectedOuterJungle','SourceCallerRejectedD3Fields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==6
closed='sourceRetainedRejectedCalls_attributeFrame derives actual chronological tree-object preservation. sourceRedSeqStateRegistration_rejectedCalls_currentOuterReads and currentOuterMemory reconstruct all17 current clauses and derived storage from the identical constructor payload with current row/parent addresses. currentOuterJungle binds native parent/pre/post to the constructed structural Jungle. rejectedCalls_nonAdopting_allFields proves all original objects/fields unchanged by the next actually non-adopting DFS insertion. rejectedCalls_retainedDeletion_fields proves full accepted retained non-tree caller deletion preserves every tree/clock payload and derives the updated semantic graph.'
domain='Fixed semantic vertices; root1 actual constructor, guarded registration with injective Option labels/exact coverage, paired seed graph, then finite actual rejected-call histories with absent proposed pairs and endpoint root-or-original-incidence guards. Native row addresses/enumeration may change. The next insertion uses the actual produced-parent non-adoption guard; the next accepted deletion uses surviving BEFORE incidence and the derived non-tree parent guard. No AFTER reads or SourceOuterMemory premise.'
residual='Whole R01/D3/snapshot_binding partial. Next sourceRedSeqDeletionRun_retainedNonTree_snapshotGraphReads: compose existing caller deletion tree/clock frames with dfsSnapshotReads_treeClockFrames and current semantic graph/domain, then induct mixed rejected-insertion/non-tree-deletion histories with changing edges. Arbitrary accepted/adopting histories and seeded-graph Configuration validity remain. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_rejected_snapshot_history_binding.py').read_text()
reader=reader.replace('import source_caller_rejected_graph_history_binding as preceding','import source_caller_rejected_snapshot_history_binding as preceding')
reader=reader.replace("name = 'CALLER_REJECTED_GRAPH_HISTORY_SOURCE_BINDING.json'","name = 'CALLER_REJECTED_SNAPSHOT_HISTORY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_REJECTED_SNAPSHOT_HISTORY_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REJECTED_OUTER_D3_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_rejected_outer_d3_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_rejected_outer_d3_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_rejected_snapshot_history/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_rejected_outer_d3';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-rejected-outer-reads-1.log','lnf-rejected-d3-fields-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Three changed modules passed with exact cache reuse. Six theorem roots. Current17, structural Jungle and both guarded D3 field bridges; no seeded Configuration validity asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn215 current17 and guarded D3 after rejected histories: '+closed+' Exact domain: '+domain+' Acceptance met for current17 and guarded D3 after rejected histories. Three changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Six roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn215: current17 and guarded D3 after rejected histories\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 current17 and guarded D3 after rejected histories','acceptance':'Derive all17 current observations, structural Jungle and both guarded D3 field bridges after actual rejected histories','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':6,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqDeletionRun_retainedNonTree_snapshotGraphReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn215; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for current17 and guarded D3 after rejected histories. Lean4.35.0-rc3 passed: three changed modules, all logs/SHA and exact cache counts retained. Six roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered current17, structural Jungle and guarded D3 after rejected histories; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
