import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerD3CurrentOuterReads','SourceCallerD3ConstructedOuterReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='sourceRetainedD3Calls_currentOuterReads derives current caller memory/domain, original six-field native snapshot, unchanged tree object, exact chronological graph and all17 current reads at reconstructed row addresses, preserving the original semantic tree/clock. sourceRedSeqStateRegistration_d3Calls_currentOuterMemory composes actual constructor, guarded registration and paired seed with that general history and derives actual final tuple/environment operands and native memory.'
domain='Fixed semantic vertex edge updates; general initial represented tree for the history theorem. Ordinary BEFORE caller, graph, native snapshot and all17 reads only; actual chronological rejected insertion, accepted non-adopting insertion and retained non-tree deletion. Constructor specialization derives initial representation and addresses from actual runs. Graph and native row addresses may change; no desired AFTER reads or SourceOuterMemory input.'
residual='R01/D3/snapshot_binding remain partial pending whole-scope review/audit gates. D3-preserving histories now supply current all17/native representation; arbitrary adopting/tree-deleting histories require distinct D1/D2 representation correctness. Next sourceUfCapture_addNode_restore_forest: compose actual capture, complete UF add_node saved-memory/outer-snapshot frames and existing link/forest restore lemmas to derive original forest/link/parent/rank restoration, without protected AFTER premises; retain exact helper/caller and alias boundaries. General DFS/sweep/rebuild probe composition, rejection graph cleanup/direct/fallback/exception binding, D1/D2 repair/caller correctness, totality, physical/cost, sorted rebuild and both papers remain open. UF correction prepared/unapplied; original rejection witness unchanged.'
reader=(f/'source_caller_retained_d3_history_binding.py').read_text()
reader=reader.replace('import source_caller_mixed_outer_binding as preceding','import source_caller_retained_d3_history_binding as preceding')
reader=reader.replace("name = 'CALLER_MIXED_OUTER_SOURCE_BINDING.json'","name = 'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json'","path=FORMAL/'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_d3_current_outer_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_d3_current_outer_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_retained_d3_history/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_d3_current_outer';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-d3-current-outer-1.log','lnf-d3-constructed-outer-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed with exact cache reuse. Two theorem roots. General D3 current reads and actual constructed caller targets passed separately; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn219 general and constructed current D3 outer reads: '+closed+' Exact domain: '+domain+' Acceptance met for general current all17 reads and constructor/registration specialization. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn219: current D3 representation and whole-domain review\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 current D3 representation and whole-domain review','acceptance':'Derive all17 current reads/native memory and actual constructor/registration binding through D3 histories without AFTER certificates','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceUfCapture_addNode_restore_forest','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn219; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for general current all17 reads and constructor/registration specialization. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Two roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered general and constructed D3 current native representation; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
