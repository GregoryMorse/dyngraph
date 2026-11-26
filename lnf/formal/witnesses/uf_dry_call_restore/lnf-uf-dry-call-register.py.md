import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfDryRunRestore','SourceUfDryCall']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==4
closed='Four roots derive forest/order and every original item parent/rank restoration through the actual capture, selected registration, paired edge insertion, DFS and finite dry-run prefix. Actual insert_edge back/cross dispatch and fresh singleton {x} argument allocation now bind the callee; saved native/outer contents and ownership are derived through that allocation and every finite normal dry-run outcome. Forest clear/update and saved-link value-loop restore allow changed probe parent/rank state.'
domain='Prepared unapplied UF correction; unchanged original, plain-integer containers, finite normal runs, fixed-vertex paper scope. Original BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and payload/item typing; complete original forest order for all-item conclusion. Actual capture/registration/add/DFS, source-selected dry call and forest/link restore subphase. UF-specific DFS entry Jungle/graph/all17-read and complete self/operand/semantic-address domains remain explicit gaps. No desired AFTER, protection oracle or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryCall_restorePrefix_savedInputs: use actual prefix scalar-write, owner and array/dictionary frame lemmas to carry derived saved inputs through outer/inner unpack and three original-reference assignments; derive actual receiver binding. Then compose old-row restoration, interleaves and whole helper order; bind fallback/full-sweep/rebuild, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection. UF-specific DFS entry/read/self/operand layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Original kernel witness retained.'
reader=(f/'source_uf_dry_run_extend_binding.py').read_text()
reader=reader.replace('import source_uf_registration_dfs_probe_binding as preceding','import source_uf_dry_run_extend_binding as preceding')
reader=reader.replace("name = 'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'","name = 'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_CALL_RESTORE_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
# Freeze the exact dispatch/call sequence and actual restore-helper source.
uf=Path('lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_text()
import ast
parsed=ast.parse(uf);cls=next(n for n in parsed.body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
insert=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='insert_edge')
dispatch=ast.unparse(ast.Module(body=insert.body[11:15],type_ignores=[]))
restore=ast.unparse(next(n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name=='_restore_uf_insertion'))
extra="    dispatchTemplate=ast.parse("+repr(dispatch)+").body\n    require([digest(n) for n in insertion.body[11:15]]==[digest(n) for n in dispatchTemplate], 'Exact dry-call dispatch or singleton argument changed')\n    restoreTemplate=ast.parse("+repr(restore)+").body[0]\n    restoreActual=next(n for n in ast.parse(ufSource).body if isinstance(n,ast.FunctionDef) and n.name=='_restore_uf_insertion')\n    require(digest(restoreActual)==digest(restoreTemplate),'Exact restore-helper order changed')\n"
reader=reader.replace('    dfsRaw=',extra+'    dfsRaw=',1)
dfs=ast.parse(Path('dfs.py').read_bytes());names=['do_isCrossEdge','do_isBackCrossEdge','do_isForwardCrossEdge']
helpers=[ast.unparse(next(n for n in dfs.body if isinstance(n,ast.FunctionDef) and n.name==name)) for name in names]
extra=''
for name,template in zip(names,helpers):
    extra+="    require(digest(functions["+repr(name)+"])==digest(ast.parse("+repr(template)+").body[0]), 'Exact cross helper changed: "+name+"')\n"
reader=reader.replace('    insertionNames=',extra+'    insertionNames=',1)
reader=reader.replace("'prepared_dry_run_ast_sha256':", "'dry_call_dispatch_ast_sha256': [digest(n) for n in dispatchTemplate], 'restore_helper_ast_sha256': digest(restoreActual), 'prepared_dry_run_ast_sha256':")
(f/'source_uf_dry_call_restore_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_call_restore_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_dry_run_extend/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_dry_call_restore';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-dry-restore-1.log','lnf-uf-dry-call-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed first checks with exact cache reuse. Four theorem roots. Actual selected registration, paired edge insertion and complete incremental DFS composed; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn225 actual UF dry-call and forest/link restore: '+closed+' Exact domain: '+domain+' Acceptance met for source-selected dry-call saved inputs and forest/link restore subphase after the actual prefix; whole helper ordering remains open. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Four roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn225: UF dry-call and forest/link restore\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Derive every saved native/outer content and ownership through finite actual dry-run outcomes and actual prefix; explicit adapter domain retained','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':4,'closed_finite_clause':closed,'next_lemma':'sourceUfDryCall_restorePrefix_savedInputs','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn225; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for source-selected dry-call saved inputs and forest/link restore subphase after the actual prefix; whole helper ordering remains open. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Four roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF dry dispatch, singleton argument, saved inputs and forest/link restore; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
