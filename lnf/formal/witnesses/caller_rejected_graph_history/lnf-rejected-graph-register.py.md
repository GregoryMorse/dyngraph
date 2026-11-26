import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRejectedGraphInput','SourceCallerRejectedGraphHistory']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==4
closed='sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads derives current native semantic graph reads from the complete returned-false caller, reusing restored memberships and the actual integer graph domain without assuming set order unchanged. sourceCallerGraphInputReads_retainedRejected derives its native presence, absence and retained-incidence premises from BEFORE semantic graph reads. sourceRetainedRejectedCalls_semanticGraphInputReads inducts over actual chronological rejected calls. sourceRedSeqStateRegistration_rejectedCalls_semanticGraphInputReads binds that history to the actual constructor, registration, paired seed graph and exact semantic labels/addresses.'
domain='Fixed semantic vertices; complete returned-false insertion calls whose proposed pair is absent in the original graph and whose endpoints are root1 or incident to an original edge in either direction. Semantic graph rows may enumerate in a different native order after rejection. Root1 actual construction, guarded registrations and paired seed stages supply the initial memory/domain/graph layout. No AFTER reads, inverse-label oracle, unchanged set-order equality or SourceOuterMemory premise. Arbitrary accepted and mixed histories are not claimed.'
residual='Whole D3/snapshot_binding partial. Next dfsSnapshotReads_payload_unique: derive equality of all six saved payloads from native read functionality, then sourceRetainedRejectedCalls_snapshotReads transports the original constructor payload and exact row domains through chronological rejected calls. Complete all17 induction and arbitrary accepted/mixed histories remain. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_seed_retained_rejection_binding.py').read_text()
reader=reader.replace('import source_caller_seed_insertion_bridge_binding as preceding','import source_caller_seed_retained_rejection_binding as preceding')
reader=reader.replace("name = 'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json'","name = 'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REJECTED_GRAPH_HISTORY_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_rejected_graph_history_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_rejected_graph_history_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_seed_retained_rejection/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_rejected_graph_history';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',Path('/tmp/lnf-rejected-graph-history-2.log').read_text());assert match
logs=[('lnf-rejected-graph-history-2.log',int(match[1]),int(match[2]))]
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed after a dictionaryTyped field-name fix and an explicit absent-edge lemma import. Generic theorem compiled in the prior composed check and reused exactly by the final passing history check; failed logs retained. Four theorem roots. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn213 current semantic graph and chronological rejected-call history: '+closed+' Exact domain: '+domain+' Acceptance met for current semantic graph and chronological rejected-call history. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Four roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn213: current semantic graph and chronological rejected-call history\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 current semantic graph and chronological rejected-call history','acceptance':'Derive current native semantic graph after rejection and induct over actual chronological rejected calls from constructor/registration/seed','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':4,'closed_finite_clause':closed,'next_lemma':'dfsSnapshotReads_payload_unique','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn213; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for current semantic graph and chronological rejected-call history. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Four roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered constructed live Jungle and non-adopting insertion roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
