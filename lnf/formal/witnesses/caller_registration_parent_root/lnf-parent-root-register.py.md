import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRegistrationParentRoot','SourceCallerSeedParentRootReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==12
closed='Actual constructor and guarded registration derive native parent zero = None and every present nonzero parent = integer zero, preserving six-field reads, consistency, uniqueness and exact key scope. Same-state seed composition now derives semantic virtual-root-star parent reads, parent dictionary typing, root-nil/only-root and disabled-depth field typing without initial or AFTER correctness certificates.'
domain='Live BEFORE storage, nonzero constructor root, actual caller constructor and nonzero guarded registrations including repeats. Semantic seed branch: root1, injective Option-V labels with virtual0/root1, exact real-vertex coverage/scope and actual chronological paired graph-add stages. No desired AFTER reads/owners or SourceOuterMemory; registered star parent semantics do not assert DFS-Jungle validity for arbitrary seed edges.'
residual='Next sourceRedSeqStateRegistration_childValues: derive that every actual child-row value is an integer label of a registered real vertex from initial empty rows and exact fresh registration root appends, then decode ordered child rows on the same injective semantic labels and bind encoded consistency/uniqueness with the proved parent reads. Interval/reverse semantic clock correspondence and actual accepted mixed legal histories remain for whole R01/D3/snapshot review. Existing first-five history reads and literal all17 roots remain reusable. D1/D2, accepted repair/caller/totality/physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_registration_consistency_binding.py').read_text()
reader=reader.replace('import source_caller_seed_snapshot_reads_binding as preceding','import source_caller_registration_consistency_binding as preceding')
reader=reader.replace("name = 'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json'","name = 'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for actual guarded caller registration consistency and seed rows.','Versioned binding for actual registration parent/root reads and semantic seed parent values.')
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_registration_parent_root_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_registration_parent_root_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_registration_consistency/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_registration_parent_root';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[('lnf-registration-parent-root-1.log',1,444),('lnf-seed-parent-root-1.log',1,445)]
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Both changed targets passed their first focused check. Native parent update and existing snapshot/frame lemmas reused; no guard or limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn200 actual registration parent/root reads and semantic seed parents: '+closed+' Exact domain: '+domain+' Acceptance met for derived exact native/semantic parent reads, root clauses and disabled-depth typing through actual constructor/guarded registration and seed stages. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Twelve roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn200: actual registration parent/root reads and semantic seed parents\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 actual registration parent/root reads and semantic seed parents','acceptance':'Derive native parent values, semantic parent reads, root-nil/only-root and depth typing on the same actual seeded caller layout','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':12,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqStateRegistration_childValues','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn200; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for exact native/semantic parent reads, root-nil/only-root and depth typing on the same actual seeded layout. Lean4.35.0-rc3 passed: two changed targets, all logs/SHA and exact cache counts retained. Twelve roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered twelve actual registration parent/root and semantic seed parent roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
