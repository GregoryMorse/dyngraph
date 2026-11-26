import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerNonTreeDeletionSnapshot','SourceCallerNonTreeSnapshotRestore']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==4
closed='Four roots derive ordinary six-field DfsSnapshotReads through tree/clock frames using initial backend owner registries; preserve one original payload through chronological actual non-tree deletions; bind the next actual capture and native tuple; and compose actual registrations/six-part restore to recover original data, exact restored child/interval key domains and native row references. No intermediate read or saved-content certificate is supplied.'
domain='Fixed vertices/addresses; ordinary initial joint caller storage, graph domain/reads, hierarchy and rooted Configuration, one initial six-field snapshot read representation, actual returned-true non-tree deletion history. Capture/registration/restore conclusions require those actual executions. Restored row references may relocate. No SourceOuterMemory, desired AFTER reads, unchanged AFTER state or offline/live Jungle substitution.'
residual='Next sourceInitDfs_snapshotReads: derive the ordinary initial six-field snapshot representation and unique/complete key orders from actual constructor/clock payload lemmas; then sourceDfsRegistrationHistory_snapshotReads should construct updated payloads from actual default registration. Reuse native field/row ownership and keep the live caller distinct from offline rebuild. Initial hierarchy/all17 production for all legal mixed histories, whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_non_tree_deletion_history_binding.py').read_text()
reader=reader.replace('import source_caller_hierarchy_deletion_caller_fields_binding as preceding','import source_caller_non_tree_deletion_history_binding as preceding')
reader=reader.replace("name = 'CALLER_HIERARCHY_DELETION_CALLER_FIELDS_SOURCE_BINDING.json'","name = 'CALLER_NON_TREE_DELETION_HISTORY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_NON_TREE_DELETION_HISTORY_SOURCE_BINDING.json'","path=FORMAL/'CALLER_NON_TREE_DELETION_SNAPSHOT_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
reader=reader.replace('Versioned binding for chronological actual non-tree deletion hierarchy, fields and graph contents.','Versioned binding for chronological non-tree deletion snapshot, next capture and registration/restore.')
reader=reader.replace('Non-tree deletion history binding changed','Non-tree deletion snapshot binding changed').replace('Caller non-tree deletion history source binding passed','Caller non-tree deletion snapshot source binding passed')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_non_tree_deletion_snapshot_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_non_tree_deletion_snapshot_binding.py'),'--write'],check=True)
savedObserved=f/'witnesses/caller_non_tree_deletion_snapshot/CURRENT_CONTROLLER_RESULT.json'
observed=json.loads((savedObserved if savedObserved.exists() else Path('.lnf-grind/result.json')).read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_non_tree_deletion_history/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json'])
assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_non_tree_deletion_snapshot';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:
        json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
for name in ['lnf-nontree-snapshot-1.log','lnf-nontree-snapshot-2.log','lnf-nontree-snapshot-restore-1.log']:
    p=Path('/tmp')/name;raw=p.read_bytes()
    (a/(p.name+'.md')).write_bytes(raw)
    (a/(p.name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+p.name+'.md\n')
assert 'Build: 1 compiled, 430 exact cache hits.' in (a/'lnf-nontree-snapshot-2.log.md').read_text()
finalLog=(a/'lnf-nontree-snapshot-restore-1.log.md').read_text()
assert 'Build: 1 compiled,' in finalLog
hits=int(re.search(r'(\d+) exact cache hits',finalLog).group(1))
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'compiled_modules':modules,'attempts_per_target':[2,1],'compiled_per_pass':[1,1],'exact_cache_hits_per_pass':[430,hits],'prior_errors':'Explicit tree/clock regions supplied to existing polymorphic snapshot transport lemma after inference chose equality; no hypothesis weakening. All attempts retained.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3')
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn193 non-tree history snapshot/capture/restore: '+closed+' Exact domain: '+domain+' Acceptance met for original-data capture/registration/restore after represented non-tree deletion histories. Lean4.35.0-rc3 focused passes: two changed modules, cache counts retained in focused results; all attempt logs/SHA retained. Four roots and versioned binding registered for trusted capture/controller audit; no whole row promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn193: chronological non-tree snapshot/restore\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 chronological non-tree snapshot/capture/registration/restore','acceptance':'Derive six-field snapshot data through actual deletion chronology, next capture and registration/restore, including exact restored row domains/references without intermediate certificates','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':4,'closed_finite_clause':closed,'next_lemma':'sourceInitDfs_snapshotReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn193; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for original-data capture/registration/restore after represented non-tree deletion histories. Lean4.35.0-rc3 passed: two changed modules, exact cache counts in evidence. Three attempt logs/SHA retained. Four roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered four chronological snapshot/capture/restore roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
