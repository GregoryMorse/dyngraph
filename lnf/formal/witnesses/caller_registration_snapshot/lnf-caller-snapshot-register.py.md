import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceDfsConstructedSnapshotRestore','SourceCallerRegistrationSnapshot']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
closed='Actual constructor/distinct-nonzero registration, capture, subsequent registration and restore derive saved/native six-field data, exact restored zero-or-registered row domains and actual row references. Actual caller registration loops now derive fresh DFS keys from live graph guards, preserve six fields through graph/LNF operations, handle repeated labels, and derive exact final label membership.'
domain='Constructor/restore branch takes native graph input and actual operations with distinct nonzero initial registrations; restored rows may relocate. Caller-loop branch takes ordinary initial joint memory, six-field reads, registration invariant, graph/DFS key coverage, virtual-root zero, distinct graph dictionaries and nonzero processed labels; actual guards select fresh registrations, with no distinct endpoint-list premise. No SourceOuterMemory or AFTER certificate.'
residual='Next sourceCallerInitDfsRootRun_snapshotReads: derive the actual root constructor six-field representation before graph dictionaries exist. First prove graph-independent BackendStorageCore versions of necessary native registration data lemmas, reusing original core preservation and exact source payload lemmas; never introduce a dummy graph. This finite dependency removes caller-loop initial reads/invariant at actual _red_seq_state. Then semantic hierarchy/all17 legal mixed-history entry production and whole D3/snapshot review. D1/D2, repair/caller/totality/physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_dfs_registration_snapshot_reads_binding.py').read_text()
reader=reader.replace('import source_dfs_initial_snapshot_reads_binding as preceding','import source_dfs_registration_snapshot_reads_binding as preceding')
reader=reader.replace("name = 'DFS_INITIAL_SNAPSHOT_READS_SOURCE_BINDING.json'","name = 'DFS_REGISTRATION_SNAPSHOT_READS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'DFS_REGISTRATION_SNAPSHOT_READS_SOURCE_BINDING.json'","path=FORMAL/'CALLER_REGISTRATION_SNAPSHOT_SOURCE_BINDING.json'")
reader=reader.replace('Versioned binding for actual fresh default DFS registration snapshot histories.','Versioned binding for constructor snapshot restore and actual guarded caller registration.')
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
reader=reader.replace('Versioned binding for chronological actual non-tree deletion hierarchy, fields and graph contents.','Versioned binding for chronological non-tree deletion snapshot, next capture and registration/restore.')
reader=reader.replace('Non-tree deletion history binding changed','Non-tree deletion snapshot binding changed').replace('Caller non-tree deletion history source binding passed','Caller non-tree deletion snapshot source binding passed')
template = "for n in (a, b):\n    if not n in succ:\n        succ[n] = set(); pred[n] = set()\n        dfs.add_node_dfs(d[0], d[1], d[2], n)\n        add_node_lnf(n, l[1], l[2])"
reader=reader.replace("    removes = ast.parse", "    registrationTemplate = ast.parse("+repr(template)+").body[0]\n    require(digest(callerFunctions['_red_seq_add'].body[0]) == digest(registrationTemplate), 'Literal guarded caller registration loop differs')\n    removes = ast.parse",1)
reader=reader.replace("        'domain':", "        'literal_guarded_registration_ast_sha256': digest(registrationTemplate),\n        'domain':",1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_registration_snapshot_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_registration_snapshot_binding.py'),'--write'],check=True)
savedObserved=f/'witnesses/caller_registration_snapshot/CURRENT_CONTROLLER_RESULT.json'
observed=json.loads((savedObserved if savedObserved.exists() else Path('.lnf-grind/result.json')).read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/dfs_registration_snapshot_reads/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json'])
assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_registration_snapshot';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:
        json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
for name in ['lnf-constructed-snapshot-restore-1.log','lnf-caller-registration-snapshot-1.log']:
    raw=(Path('/tmp')/name).read_bytes()
    (a/(name+'.md')).write_bytes(raw)
    (a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for name,hits in [('lnf-constructed-snapshot-restore-1.log',309),('lnf-caller-registration-snapshot-1.log',436)]:
    assert f'Build: 1 compiled, {hits} exact cache hits.' in (a/(name+'.md')).read_text()
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'attempts_per_target':[1,1],'compiled_per_pass':[1,1],'exact_cache_hits_per_pass':[309,436],'prior_errors':None,'whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3')
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn196 constructed restore and guarded caller snapshot data: '+closed+' Exact domain: '+domain+' Acceptance met for constructed snapshot/restore and six-field reads through actual guarded caller registration. Lean4.35.0-rc3 focused passes: two changed modules, cache count retained in focused results; all attempt logs/SHA retained. Five roots and versioned binding registered for trusted capture/controller audit; no whole row promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn196: constructed restore/guarded caller snapshots\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 constructed snapshot restore and actual guarded caller registration','acceptance':'Bind actual capture/restore from constructed reads and derive live caller registration freshness from graph guards, preserving six fields and exact final label membership','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':5,'closed_finite_clause':closed,'next_lemma':'sourceCallerInitDfsRootRun_snapshotReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn196; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for constructed snapshot/restore and six-field reads through actual guarded caller registration. Lean4.35.0-rc3 passed: two changed modules, exact cache count in evidence. Two first-pass logs/SHA retained. Five roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered five constructed restore/caller snapshot roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
