import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRootRegistrationData','SourceCallerRootClockData','SourceCallerRootSnapshotReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==14
closed='Actual init_dfs_with_root now derives all six native snapshot fields and the zero-or-root key-domain/frontier invariant before caller graph dictionaries exist. Necessary exact Tree/default-DFS registration tree/clock payload lemmas now take graph-independent BackendStorageCore, and compose immediately into the actual root constructor.'
domain='StorageLive BEFORE memory, nonzero root and actual SourceCallerInitDfsRootRun suffice for existential native six-field reads and DfsRegistrationSnapshotInvariant data [root]. Allocation addresses and return tuple are actual source-run operands. Core payload support takes ordinary BEFORE ownership/data and actual operations. No graph input, dummy graph, SourceOuterMemory, desired AFTER state or per-step read certificate.'
residual='Next sourceRedSeqStateRun_registrationSnapshotState: frame the derived root reads through actual LNF initialization, successor/predecessor root-graph allocations and return tuple, using existing private-memory/core and tree/clock frames. Compose sourceCallerInsertionRegisterLoop_snapshotState to remove its initial read/invariant premises at the actual caller constructor. Then semantic hierarchy/all17 legal mixed-history entry production and whole R01/D3/snapshot review. D1/D2, accepted repair/caller/totality/physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_registration_snapshot_binding.py').read_text()
reader=reader.replace('import source_dfs_registration_snapshot_reads_binding as preceding','import source_caller_registration_snapshot_binding as preceding').replace("name = 'DFS_REGISTRATION_SNAPSHOT_READS_SOURCE_BINDING.json'","name = 'CALLER_REGISTRATION_SNAPSHOT_SOURCE_BINDING.json'").replace("path=FORMAL/'CALLER_REGISTRATION_SNAPSHOT_SOURCE_BINDING.json'","path=FORMAL/'CALLER_ROOT_SNAPSHOT_READS_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for constructor snapshot restore and actual guarded caller registration.','Versioned binding for graph-independent actual root constructor snapshot reads.')
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
template='def init_dfs_with_root(root):\n    d = dfs.init_dfs()\n    dfs.add_node_dfs(*d, root)\n    return d'
state='def _red_seq_state(root):\n    d = init_dfs_with_root(root)\n    l = init_with_root_lnf(root, init_lnf())\n    return {root:set()}, {root:set()}, d, l'
reader=reader.replace('    registrationTemplate = ast.parse', '    rootTemplate = ast.parse('+repr(template)+').body[0]\n    stateTemplate = ast.parse('+repr(state)+').body[0]\n    require(digest(callerFunctions[\'init_dfs_with_root\']) == digest(rootTemplate), \'Actual root constructor order differs\')\n    require(digest(callerFunctions[\'_red_seq_state\']) == digest(stateTemplate), \'Actual caller initialization order differs\')\n    registrationTemplate = ast.parse',1)
reader=reader.replace("        'domain':", "        'literal_root_constructor_ast_sha256': digest(rootTemplate),\n        'literal_caller_constructor_ast_sha256': digest(stateTemplate),\n        'domain':",1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_root_snapshot_reads_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_root_snapshot_reads_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_registration_snapshot/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_root_snapshot_reads';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[('lnf-root-registration-data-1.log',1,262),('lnf-root-clock-data-1.log',2,269),('lnf-root-snapshot-reads-1.log',1,279)]
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'All checks passed. The second check also recompiled the first module after exporting the native dictionary attributes helper needed by clock composition. The third check composed both into the actual root constructor. Two inherited unused-simp warnings are retained; no proof errors.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn197 actual graph-independent root constructor snapshot reads: '+closed+' Exact domain: '+domain+' Acceptance met for six-field reads and legal row/frontier state through actual init_dfs_with_root before graph allocation. Three focused builds passed under Lean4.35.0-rc3, all logs/SHA retained. Fourteen roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn197: actual root constructor native snapshot reads\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 actual root/caller constructor snapshot state','acceptance':'Derive initial six-field data and row/frontier invariant from actual caller construction before guarded endpoint registration','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':14,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqStateRun_registrationSnapshotState','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn197; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for six-field native reads and legal row/frontier invariant through actual root constructor before graph allocation. Lean4.35.0-rc3 passed: three focused builds, all logs/SHA and exact cache counts retained. Fourteen roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered fourteen actual root constructor snapshot roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
