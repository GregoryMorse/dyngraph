import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); module='SourceCallerNonTreeDeletionHistory'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{module}.lean').read_text(),re.M)]
assert len(roots)==2
closed='sourceRedSeqNonTreeDeletionHistory_hierarchyFields inducts arbitrary chronological actual returned-true non-tree deletion calls from ONE initial hierarchy and Configuration, deriving intermediate hierarchy, graph reads and Configuration validity. Final graph edges are exactly initial edges excluding the deletion list; a chronological source trace and tree/clock frames are derived. sourceRedSeqNonTreeDeletionHistory_allFields preserves every tree attribute and original owned tree/clock subscript.'
domain='Fixed vertices and labels/addresses; ordinary BEFORE joint caller memory, graph domain/read representation, hierarchy representation, rooted Configuration parent correspondence/edge inclusion, distinct graph dictionaries. Each history step supplies only actual returned-true deletion execution and its semantic non-tree condition. No per-step hierarchy/Configuration/read witness, SourceOuterMemory, desired AFTER state or offline rebuilt Jungle is assumed.'
residual='Next sourceRedSeqNonTreeDeletionHistory_snapshotData: transport the ordinary initial six-field DfsSnapshotReads through the derived tree/clock frames, obtaining required object/row owners from initial caller storage; compose actual next snapshot capture rather than assuming saved or AFTER contents. Review the exact snapshot caller domain. R01 initial hierarchy/all17 witness production through arbitrary legal mixed histories, whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_hierarchy_deletion_caller_fields_binding.py').read_text()
reader=reader.replace('import source_caller_hierarchy_parent_entry_binding as preceding','import source_caller_hierarchy_deletion_caller_fields_binding as preceding')
reader=reader.replace("name = 'CALLER_HIERARCHY_PARENT_ENTRY_SOURCE_BINDING.json'","name = 'CALLER_HIERARCHY_DELETION_CALLER_FIELDS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_HIERARCHY_DELETION_CALLER_FIELDS_SOURCE_BINDING.json'","path=FORMAL/'CALLER_NON_TREE_DELETION_HISTORY_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n',"    modules = ['"+module+"'] + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
reader=reader.replace('Versioned binding for complete actual non-tree deletion caller fields and graph reads.','Versioned binding for chronological actual non-tree deletion hierarchy, fields and graph contents.')
reader=reader.replace('Hierarchy deletion caller fields binding changed','Non-tree deletion history binding changed').replace('Caller hierarchy deletion caller fields source binding passed','Caller non-tree deletion history source binding passed')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_non_tree_deletion_history_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_non_tree_deletion_history_binding.py'),'--write'],check=True)
savedObserved=f/'witnesses/caller_non_tree_deletion_history/CURRENT_CONTROLLER_RESULT.json'
observed=json.loads((savedObserved if savedObserved.exists() else Path('.lnf-grind/result.json')).read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_hierarchy_deletion_caller_fields/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json'])
assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_non_tree_deletion_history';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:
        json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
for n in [1,2]:
    p=Path(f'/tmp/lnf-nontree-history-{n}.log');raw=p.read_bytes()
    (a/(p.name+'.md')).write_bytes(raw)
    (a/(p.name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+p.name+'.md\n')
assert 'Build: 1 compiled, 429 exact cache hits.' in (a/'lnf-nontree-history-2.log.md').read_text()
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+module],'compiled_modules':[module],'attempts_per_target':[2],'compiled_per_pass':[1],'exact_cache_hits_per_pass':[429],'prior_errors':'Unavailable not_and_or lemma replaced by direct proof of endpoint separation; hypotheses/conclusions unchanged; both logs retained.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+module]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3')
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn192 chronological non-tree deletion: '+closed+' Exact domain: '+domain+' Acceptance met for represented non-tree deletion histories without per-step entry certificates. Lean4.35.0-rc3 focused pass: 1 compiled/429 exact cache hits; two attempt logs/SHA retained. Two roots and versioned binding registered for trusted capture/controller audit; no whole row promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn192: chronological non-tree deletion\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 chronological non-tree deletion hierarchy/graph preservation','acceptance':'Derive chronological exact graph updates and unchanged hierarchy/tree/clock from one represented initial entry, without per-step hierarchy or Configuration premises','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqNonTreeDeletionHistory_snapshotData','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn192; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for chronological represented non-tree deletion histories. Lean4.35.0-rc3 passed: 1 compiled/429 exact cache hits. Two attempt logs/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered two chronological non-tree deletion roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
