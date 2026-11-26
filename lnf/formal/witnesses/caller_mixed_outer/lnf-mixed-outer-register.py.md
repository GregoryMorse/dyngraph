import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerMixedOuterReads','SourceCallerMixedOuterJungle']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
closed='sourceRedSeqStateRegistration_mixedCalls_currentOuterReads derives all17 final hierarchy/clock/environment reads and chronological final-edge graph semantics from actual constructor, registration, paired seeding and mixed retained caller runs. sourceRedSeqStateRegistration_mixedCalls_currentOuterMemory derives native storage as a conclusion. sourceRedSeqStateRegistration_mixedCalls_currentOuterJungle derives final Jungle parent/pre/post correspondence from registered ordered clocks and preserved snapshot contents.'
domain='Fixed semantic vertices, injective labels, virtual0/root1, exact registration coverage and scope, actual paired seed, then actual rejected insertions with absent-pair/current-incidence guards and accepted non-tree deletions with surviving-incidence guards. Parent remains registrationSourceParent; final edges follow chronological deletion filtering. Fresh row addresses are reconstructed. No desired AFTER reads or SourceOuterMemory premise; structural Jungle is proved, seeded-graph valid Configuration is not.'
residual='Whole R01/D3/snapshot_binding partial. Next sourceRedSeqInsertionRun_acceptedNonAdopting_snapshotReads: derive preservation of original native snapshot contents through an actual accepted non-adopting probe and LNF apply, using literal D3 and existing callback frames; extend chronological histories beyond rejected insertions. Broader adopting/tree-deleting histories need current Jungle representation. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_retained_mixed_history_binding.py').read_text()
reader=reader.replace('import source_caller_rejected_outer_d3_binding as preceding','import source_caller_retained_mixed_history_binding as preceding')
reader=reader.replace("name = 'CALLER_REJECTED_OUTER_D3_SOURCE_BINDING.json'","name = 'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json'","path=FORMAL/'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json'","path=FORMAL/'CALLER_MIXED_OUTER_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_mixed_outer_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_mixed_outer_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_retained_mixed_history/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_mixed_outer';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-mixed-outer-reads-1.log','lnf-mixed-outer-jungle-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed with exact cache reuse. Three theorem roots. All17 and structural Jungle targets passed separately; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn217 actual constructor and mixed-history all17/Jungle domain review: '+closed+' Exact domain: '+domain+' Acceptance met for general native snapshot/graph/hierarchy through mixed calls. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Three roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn217: actual constructor and mixed-history all17/Jungle domain review\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 mixed-history all17/Jungle and whole-domain review','acceptance':'Derive all17 current reads and Jungle correspondence from actual constructor, registration, seed and mixed retained calls','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':3,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqInsertionRun_acceptedNonAdopting_snapshotReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn217; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for general native snapshot/graph/hierarchy through mixed calls. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Three roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered general mixed-history snapshot, graph and hierarchy; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
