import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfDryCallRestorePrefix']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
closed='Three roots derive native/outer saved contents and ownership through actual restore-prefix tuple unpacks and three original DFS-reference writes after source-selected dry call. The composed original capture/selected-registration/paired-add/DFS/dry-call theorem also derives exact restored dfs_tree, dfs_int and dfs_revint receiver bindings from the saved tuple, without assuming their AFTER values.'
domain='Prepared unapplied UF correction; unchanged original, plain-integer native containers, finite normal runs, fixed-vertex paper scope. Original BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and payload/item typing. Actual capture/registration/add/DFS/source-selected dry call/restore prefix. UF-specific DFS entry Jungle/graph/all17-read and complete self/operand/semantic-address domains remain explicit gaps. No desired AFTER, protection oracle or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryCall_restorePrefix_rowsDomain: derive old-row source references/content and native target typing after actual prefix using capture-derived row selection, payload copies and actual DFS frames; compose existing complete old-row restore results. Then compose interleaves and whole helper order including lp receiver, fallback/full-sweep/rebuild, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection. UF-specific DFS entry/read/self/operand layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Original kernel witness retained.'
reader=(f/'source_uf_dry_call_restore_binding.py').read_text()
reader=reader.replace('import source_uf_dry_run_extend_binding as preceding','import source_uf_dry_call_restore_binding as preceding')
reader=reader.replace("name = 'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'","name = 'UF_DRY_CALL_RESTORE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_CALL_RESTORE_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_CALL_RESTORE_PREFIX_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_uf_dry_call_restore_prefix_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_call_restore_prefix_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_dry_call_restore/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_dry_call_restore_prefix';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-dry-prefix-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'One changed module passed with exact cache reuse. Three theorem roots. Actual selected registration, paired edge insertion and complete incremental DFS composed; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn226 actual UF dry-call restore prefix: '+closed+' Exact domain: '+domain+' Acceptance met for derived saved inputs and original DFS receiver bindings after actual restore prefix; whole helper ordering remains open. One changed target passed under Lean4.35.0-rc3, all logs/SHA retained. Three roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn226: UF dry-call restore prefix\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Derive every saved native/outer content and ownership through finite actual dry-run outcomes and actual prefix; explicit adapter domain retained','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':3,'closed_finite_clause':closed,'next_lemma':'sourceUfDryCall_restorePrefix_rowsDomain','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn226; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for derived saved inputs and original DFS receiver bindings after actual restore prefix; whole helper ordering remains open. Lean4.35.0-rc3 passed: one changed module, all logs/SHA and exact cache counts retained. Three roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF restore-prefix saved inputs and original receiver bindings; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
