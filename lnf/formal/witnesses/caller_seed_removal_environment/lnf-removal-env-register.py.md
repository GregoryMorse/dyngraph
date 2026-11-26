import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerSeedRemovalEnvironment']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='sourceCallerEdgeRun_outerCallEnvironment proves live tuple operands reevaluate to the same environment after actual graph edits. sourceRedSeqStateRegistration_seedRemoval_deletionEnvironment derives that binding at the removed heap, binds pred to actual caller.predecessors, and composes actual whole DFS deletion and LNF binder to prove joint caller memory, graph payload, owned tree and clock payload frames. No desired AFTER reads or SourceOuterMemory input.'
domain='Live original storage; actual root1 constructor, guarded registration including repeats, injective Option-V labels virtual0/root1, exact real-vertex coverage/scope, paired graph-add seed stages then actual paired edge removal; real endpoints. Main binder theorem V:Type. Registration star parent yields native non-tree guard. Whole deletion/binder executions required; startup controls and future addresses remain parameters. Cleanup/full caller excluded.'
residual='Whole D3 remains partial: insertion needs BEFORE Jungle parent/pre/post correspondence; decoded registration star is not a DFS Jungle for arbitrary seed edges. Full caller deletion cleanup can remove isolated nodes, so fixed-vertex scope needs retained endpoint incidence or the existing rooted Configuration argument. Next sourceRedSeqDeletionRun_retainedNonTree_fields should reuse the derived whole/binder frames, semantic graph edge-removal matching and actual cleanup guard to prove no cleanup from current graph endpoint incidence. Accepted mixed histories and semantic correctness remain. Snapshot_binding next; D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_seed_non_tree_fields_binding.py').read_text()
reader=reader.replace('import source_caller_seed_outer_reads_binding as preceding','import source_caller_seed_non_tree_fields_binding as preceding')
reader=reader.replace("name = 'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json'","name = 'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json'","path=FORMAL/'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_seed_removal_environment_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_seed_removal_environment_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_seed_non_tree_fields/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_seed_removal_environment';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[('lnf-seed-removal-env-1.log',1,452)]
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Changed target passed on first focused check: chronological live tuple/pred binding after graph removal, whole DFS deletion and LNF binder frames. Existing semantic/source/storage lemmas reused; no guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn205 chronological removed-heap environment and whole deletion/binder frames: '+closed+' Exact domain: '+domain+' Acceptance met for chronological tuple/pred binding and whole deletion/binder frames. One changed target passed under Lean4.35.0-rc3, all logs/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn205: chronological removed-heap environment and whole deletion/binder frames\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 chronological removed-heap environment and whole deletion/binder frames','acceptance':'Derive actual graph removal and native literal deletion field preservation','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqDeletionRun_retainedNonTree_fields','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn205; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for chronological tuple/pred binding and whole deletion/binder frames. Lean4.35.0-rc3 passed: one changed target, all logs/SHA and exact cache counts retained. Two roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered chronological deletion environment and whole/binder frame roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
