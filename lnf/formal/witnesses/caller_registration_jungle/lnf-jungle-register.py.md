import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceRegistrationJungle','SourceCallerSeedOuterJungle','SourceCallerSeedNonAdoptingFields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==6
closed='sourceRegistrationIntervals_jungle constructs the structural Jungle from strict native registration rows. sourceRedSeqStateRegistration_jungle derives native parent/pre/post/reverse correspondence from actual construction. sourceRedSeqStateRegistration_seedOuterJungle binds that same Jungle to the live seeded caller and all17 reads. sourceRedSeqStateRegistration_seedNonAdopting_allFields then proves actual literal non-adopting insertion preserves every original object, tree attribute and typed subscript observation, including interval/reverse contents.'
domain='Actual root1 constructor, guarded nonzero registrations including repeats, injective semantic Option-V labels virtual0/root1, exact real-vertex coverage and paired seed graph stages. The next literal DFS insertion runs on the same tuple, graph, environment and node/address layout. Non-adoption is the exact produced native parent inequality. Jungle is the registered star; no arbitrary seed-graph Configuration DFS-validity, full accepted insertion history or mixed-history theorem is claimed. No AFTER equality/frame or SourceOuterMemory premise.'
residual='Whole D3/snapshot_binding partial: constructed native non-adopting insertion and retained non-tree deletion branches now preserve all fields; shared rejection caller/graph rollback and accepted mixed histories remain. Next sourceRedSeqStateRegistration_seedInsertion_callerEnvironment: compose the actual caller paired-add prefix and literal DFS insertion environment with the live Jungle bridge, then review the exact full D3 statement/domain. Snapshot binding remains next. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_registration_interval_order_binding.py').read_text()
reader=reader.replace('import source_caller_retained_deletion_snapshot_binding as preceding','import source_caller_registration_interval_order_binding as preceding')
reader=reader.replace("name = 'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json'","name = 'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_registration_jungle_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_registration_jungle_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_registration_interval_order/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_registration_jungle';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[('lnf-registration-jungle-2.log',1,451),('lnf-seed-jungle-1.log',1,453),('lnf-seed-nonadopting-1.log',1,454)]
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Three changed modules passed. The pure Jungle structure literal needed a syntax fix, with failed log retained; live correspondence and non-adoption passed first checks. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn210 constructed live Jungle and non-adopting insertion fields: '+closed+' Exact domain: '+domain+' Acceptance met for constructed live Jungle and non-adopting insertion fields. Three changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Six roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn210: constructed live Jungle and non-adopting insertion fields\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 constructed live Jungle and non-adopting insertion fields','acceptance':'Construct structural Jungle from native rows; bind live caller parent/pre/post; compose actual literal non-adoption preservation','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':6,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqStateRegistration_seedInsertion_callerEnvironment','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn210; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for constructed live Jungle and non-adopting insertion fields. Lean4.35.0-rc3 passed: three changed modules, all logs/SHA and exact cache counts retained. Six roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered constructed live Jungle and non-adopting insertion roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
