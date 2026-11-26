import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRegistrationChildValues','SourceCallerSeedChildReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==12
closed='Actual constructor and guarded registration derive that every native child-row value is an integer label of a registered real vertex. Exact semantic scope then decodes ordered rows on the same seeded heap and proves their uniqueness and consistency with the derived virtual-root-star parents, retaining native six-field reads, parent/root clauses, graph bindings and actual row addresses.'
domain='Live BEFORE storage, nonzero constructor root, actual constructor and nonzero guarded registrations including repeats. Semantic seed branch: root1, injective Option-V labels with virtual0/root1, exact real-vertex coverage/scope and actual chronological paired graph-add stages. No desired AFTER reads, child encoding or SourceOuterMemory; registration-star semantics do not assert DFS-Jungle validity for arbitrary seed edges.'
residual='Next sourceRedSeqStateRegistration_clockShape: derive exact native registration interval/reverse values from initial frontier and actual fresh-node updates, then compose same-state semantic interval/reverse reads. Review all17 constructor/legal-history clauses before any further layer. Actual accepted mixed legal histories and semantic clock correspondence remain for whole R01/D3/snapshot. D1/D2, accepted repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_registration_parent_root_binding.py').read_text()
reader=reader.replace('import source_caller_registration_consistency_binding as preceding','import source_caller_registration_parent_root_binding as preceding')
reader=reader.replace("name = 'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'","name = 'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REGISTRATION_CHILD_VALUES_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for actual registration parent/root reads and semantic seed parent values.','Versioned binding for actual child-value range and ordered semantic seed child rows.')
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_registration_child_values_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_registration_child_values_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_registration_parent_root/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_registration_child_values';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[('lnf-registration-child-values-2.log',1,446),('lnf-seed-child-reads-2.log',1,447)]
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Both changed targets passed after concrete tactic fixes. Initial failures retained; exact registration data and snapshot/frame lemmas reused; no guard or limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn201 actual child-value range and ordered semantic seed rows: '+closed+' Exact domain: '+domain+' Acceptance met for derived native child-value range, ordered semantic rows and parent consistency/uniqueness on the same actual seeded heap. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Twelve roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn201: actual child-value range and ordered semantic seed rows\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 actual child-value range and ordered semantic seed rows','acceptance':'Derive native child-value range, ordered semantic rows and parent consistency/uniqueness on the same actual seeded caller layout','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':12,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqStateRegistration_clockShape','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn201; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for native child-value range, ordered semantic rows and parent consistency/uniqueness on the same actual seeded layout. Lean4.35.0-rc3 passed: two changed targets, all logs/SHA and exact cache counts retained. Twelve roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered twelve native child-value and ordered semantic seed row roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
