import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRegistrationConsistency','SourceCallerSeedSnapshotConsistency']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==8
closed='Actual caller construction and guarded registration, including repeated keys, derive native child/parent consistency and duplicate-free child rows together with six-field reads and row/frontier invariants. The same final seed graph, exact semantic label scope and actual row addresses now carry both consistency properties; no initial consistency certificate is assumed.'
domain='Live BEFORE storage, nonzero constructor root, actual caller constructor and nonzero guarded registrations; semantic seed composition uses root1, injective Option-V labels, virtual label0/root label1, exact real-vertex coverage/scope and actual paired graph-add stages. No desired AFTER reads, consistency, owners or SourceOuterMemory. Seed stages are not complete DFS/LNF updates or a graph DFS-Jungle validity claim.'
residual='Next sourceRedSeqStateRegistration_parentRootReads: derive parent zero = native None and every registered nonzero parent = integer zero from the actual constructor/fresh registration payload, preserve through present branches and graph/LNF frames, then combine the disabled-depth invariant with native parent typing/root-nil/only-root obligations. Semantic child/parent value and clock/reverse correspondence through actual accepted mixed legal histories remain for whole R01/D3 review. Existing first-five history reads and literal all17 results remain reusable. D1/D2, accepted repair/caller/totality/physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_seed_snapshot_reads_binding.py').read_text()
reader=reader.replace('import source_caller_root_snapshot_reads_binding as preceding','import source_caller_seed_snapshot_reads_binding as preceding')
reader=reader.replace("name = 'CALLER_ROOT_SNAPSHOT_READS_SOURCE_BINDING.json'","name = 'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for actual caller construction and semantic seed snapshot rows.','Versioned binding for actual guarded caller registration consistency and seed rows.')
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_registration_consistency_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_registration_consistency_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_seed_snapshot_reads/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_registration_consistency';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[('lnf-registration-consistency-1.log',1,441),('lnf-seed-consistency-2.log',1,443)]
failed='lnf-seed-consistency-1.log'
raw=(Path('/tmp')/failed).read_bytes();assert b'unknown universe level' in raw
(a/(failed+'.md')).write_bytes(raw);(a/(failed+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+failed+'.md\n')
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Registration consistency passed first attempt; seed composition passed after declaring its universe explicitly. The initial diagnostic and inherited unused-simp warnings are retained. No guard or limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn199 actual guarded registration and seed snapshot consistency: '+closed+' Exact domain: '+domain+' Acceptance met for derived native row consistency/uniqueness through actual caller construction/guarded registration and same-state seed graph/addresses. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Eight roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn199: actual guarded registration and seed snapshot consistency\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 actual guarded registration and seed snapshot consistency','acceptance':'Derive native consistency and unique child lists from actual constructor/guarded history on the same seed graph and row addresses','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':8,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqStateRegistration_parentRootReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn199; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for native consistency/uniqueness through actual guarded history and same-state seed graph/semantic row addresses. Lean4.35.0-rc3 passed: two changed targets, all logs/SHA and exact cache counts retained. Eight roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered eight guarded registration and seed consistency roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
