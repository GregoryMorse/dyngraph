import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfDryCallStorage']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
closed='Three roots prove scalar-write liveness and actual finite dry-run/dry-call storage preservation: live ownership, current DFS tree-field registry and every previously owned address retaining its role. Actual dispatch, singleton argument allocation, body/work set allocations, arbitrary native set mutations and path-compressing find are included; all OK/FOREIGN/ESCAPE outcomes are covered.'
domain='Prepared unapplied UF correction; original source and earlier bindings preserved. Finite normal logical native runs; fixed-vertex paper scope. Ordinary BEFORE StorageLive and TreeFieldRegistry, actual SourceUfDryRunExtendRun or SourceUfDryCallRun. No whole owner-map equality, desired AFTER, saved-content oracle or SourceOuterMemory premise. Fresh ownership additions and changed parent links are allowed.'
residual='R01/D3/snapshot_binding partial. Next sourceCallerInsertionDfsRun_oldOwners: derive old-owner retention through actual incremental DFS using SourceMaintainedHistory, including its restore constructor; reuse maintained primitive owner transport. Then sourceUfDryCall_restoreRows_sequence: compose current registry and row owners through registration/add/DFS/dry call/prefix, child restore, parent/root/optional-level interleave, interval restore and reverse restore. Existing separate subphase roots are not the sequential helper. Full lp receiver/helper, fallback/rebuild, candidate-edge/fresh-key cleanup and all rejection branches remain. UF-specific DFS entry/read/self/operand/semantic-node layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open.'
reader=(f/'source_uf_dry_call_restore_rows_binding.py').read_text()
reader=reader.replace('import source_uf_dry_call_restore_prefix_binding as preceding','import source_uf_dry_call_restore_rows_binding as preceding')
reader=reader.replace("name = 'UF_DRY_CALL_RESTORE_PREFIX_SOURCE_BINDING.json'","name = 'UF_DRY_CALL_RESTORE_ROWS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_CALL_RESTORE_ROWS_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_CALL_STORAGE_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_uf_dry_call_storage_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_call_storage_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_dry_call_restore_rows/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_dry_call_storage';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-dry-storage-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'One changed module passed with exact cache reuse. Three theorem roots. Actual dry-call dispatch and all finite dry-run effects composed; no complete caller or Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn228 actual UF dry-call owner and registry preservation: '+closed+' Exact domain: '+domain+' Acceptance met for actual dry-call retained owner roles and current tree registry, without whole-owner-map equality; source-ordered restoration remains open. One changed target passed under Lean4.35.0-rc3, all logs/SHA retained. Three roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn228: UF dry-call owner and registry preservation\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Derive retained old row roles and current tree registry through actual caller phases, then compose complete source-ordered restore subphases','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':3,'closed_finite_clause':closed,'next_lemma':'sourceCallerInsertionDfsRun_oldOwners','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn228; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for actual dry-call retained owner roles and current tree registry, without whole-owner-map equality; source-ordered restoration remains open. Lean4.35.0-rc3 passed: one changed module, all logs/SHA and exact cache counts retained. Three roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF dry-call live ownership, retained roles and tree registry; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
