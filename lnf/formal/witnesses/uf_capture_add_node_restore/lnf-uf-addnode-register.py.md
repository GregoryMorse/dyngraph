import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfCaptureAddNodeRestore','SourceUfAddNodeOperationsRestore']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
closed='sourceUfCapture_addNode_savedForest derives protected original forest copy, saved parent/rank rows/list and native saved memory through actual capture and complete UF add_node. sourceUfCapture_addNode_restore_forest composes actual clear/update and native saved-value restore, recovering the exact original forest dictionary/order and parent/rank of every original forest item. sourceUfCapture_addNode_operations_restore_forest extends the result through intervening actual UF find/union operations using dictionary/array frames.'
domain='Prepared UF correction, unchanged original source retained. Ordinary BEFORE maintained DFS/graph storage, predecessor registry, loop/self owners outside snapshot payload roles, lp attributes, forest ownership/complete dictionary and item typing. Actual complete capture and default-mode UF registration, then actual forest clear/update and saved-value loop. Saved contents, current registry/owners and forest/source separation are derived; no protected AFTER premise. This covers registration between capture and forest/link restore, not the complete rejection helper/caller.'
residual='R01/D3/snapshot_binding remain partial. Next sourceUfCaller_registrationProbeSavedMemory: bind the actual endpoint registration guards and two endpoint source order; derive protected snapshot contents/owners from capture and complete add_node frames for each taken branch, without desired AFTER facts. Then extend through the actual DFS/sweep probe and full restore helper order. Compose remaining actual DFS/sweep/rebuild probes, complete helper ordering, candidate graph/fresh-key cleanup and direct/fallback/exception rejection control flow. D1/D2 adopting/tree-deleting representation, repair/caller correctness, totality, physical/cost/alias scope, sorted rebuild and both papers remain open. Correction prepared/unapplied; original rejection witness retained.'
reader=(f/'source_caller_d3_current_outer_binding.py').read_text()
reader=reader.replace('import source_caller_retained_d3_history_binding as preceding','import source_caller_d3_current_outer_binding as preceding')
reader=reader.replace("name = 'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json'","name = 'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json'","path=FORMAL/'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
reader=reader.replace("'claim_id': 'red:inline:dfs_d3'","'claim_id': 'red:inline:snapshot_binding'").replace("'shared_dependency': 'red:inline:snapshot_binding'","'shared_dependency': 'red:inline:dfs_d3'")
reader=reader.replace('import source_caller_d3_current_outer_binding as preceding', 'import source_caller_d3_current_outer_binding as preceding\nimport source_uf_add_node_outer_snapshot_binding as ufPreceding')
reader=reader.replace("    modules = ", "    ufName = 'UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'\n    ufRaw = (FORMAL / ufName).read_bytes()\n    require(ufRaw == (json.dumps(ufPreceding.products(), indent=2) + '\\n').encode(), 'UF source predecessor changed')\n    modules = ",1)
reader=reader.replace("{name: hashlib.sha256(raw).hexdigest()}", "{name: hashlib.sha256(raw).hexdigest(), ufName: hashlib.sha256(ufRaw).hexdigest()}")
reader=reader.replace('Versioned binding for actual registration clocks and constructed seed all17 outer reads/memory.', 'Versioned actual UF capture, complete registration and forest/link restore composition.')
(f/'source_uf_capture_add_node_restore_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_capture_add_node_restore_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_d3_current_outer/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_capture_add_node_restore';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-capture-addnode-restore-2.log','lnf-uf-addnode-operations-restore-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed with exact cache reuse. Three theorem roots. Actual capture, complete UF registration and forest/link restore composed; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn220 actual UF capture/registration/forest restore: '+closed+' Exact domain: '+domain+' Acceptance met for actual complete registration between capture and forest/link restore. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Three roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn220: UF capture, complete registration and forest/link restore\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF registration/restore composition','acceptance':'Derive exact original forest and old item parent/rank through capture, complete add_node and actual forest/link restore','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':3,'closed_finite_clause':closed,'next_lemma':'sourceUfCaller_registrationProbeSavedMemory','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn220; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for actual complete registration between capture and forest/link restore. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Three roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF capture/complete registration/forest restore; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
