import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRetainedNonTreeFields','SourceCallerSeedRetainedDeletion']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
closed='General native/semantic surviving-incidence lemmas derive skipped cleanup through actual removal and binder graph frames. sourceRedSeqDeletionRun_retainedNonTree_fields proves full returned-true caller tree/clock and exact graph preservation without Configuration. sourceRedSeqStateRegistration_seedRetainedDeletion_fields derives its live storage/hierarchy from actual constructor/registration/paired seed stages and composes the full caller result. No unchanged AFTER or SourceOuterMemory premise.'
domain='Actual root1 constructor, guarded registration including repeats, injective Option-V labels virtual0/root1, exact real-vertex scope/coverage and paired graph seed stages. Semantic surviving incidence: each endpoint is root or has incoming/outgoing seed edge other than the removed ordered pair. Actual full deletion caller returned true; V:Type. General theorem admits ordinary BEFORE joint memory, graph domain/reads, hierarchy, native non-tree inequality and surviving native incidence. No Configuration or desired AFTER reads.'
residual='Whole D3 review: full returned-true non-tree deletion now composes graph removal, DFS/LNF binder and skipped cleanup under explicit surviving incidence. Registration star is not a DFS Jungle for arbitrary seed graph; paired seed stages are not full accepted insertion calls. Insertion non-adoption still needs BEFORE Jungle parent/pre/post correspondence; accepted mixed histories remain. Next sourceRedSeqStateRegistration_retainedDeletion_snapshotRestore_rowDomain should reuse new full caller frames and dfsSnapshotReads_treeClockFrames to preserve six derived snapshot reads, then compose actual capture/registration/restore domains/references. Keep snapshot_binding next, then D1/D2 and repair/caller correctness; totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_seed_removal_environment_binding.py').read_text()
reader=reader.replace('import source_caller_seed_non_tree_fields_binding as preceding','import source_caller_seed_removal_environment_binding as preceding')
reader=reader.replace("name = 'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'","name = 'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'","path=FORMAL/'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_retained_non_tree_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_retained_non_tree_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_seed_removal_environment/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_retained_non_tree';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[('lnf-retained-nontree-2.log',2,453)]
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed: whole retained non-tree caller and actual constructor binding. One equality-substitution tactic fix retained; no guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn206 whole retained non-tree caller and constructor binding: '+closed+' Exact domain: '+domain+' Acceptance met for whole retained non-tree caller and actual constructor binding. One changed target passed under Lean4.35.0-rc3, all logs/SHA retained. Five roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn206: whole retained non-tree caller and constructor binding\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 whole retained non-tree caller and constructor binding','acceptance':'Derive actual graph removal and native literal deletion field preservation','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':5,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqStateRegistration_retainedDeletion_snapshotRestore_rowDomain','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn206; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for whole retained non-tree caller and actual constructor binding. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Five roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered full retained non-tree caller and actual constructor roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
