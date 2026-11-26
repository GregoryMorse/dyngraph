import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfDryRunExtend']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
closed='Actual _dry_run_extend source semantics cover fresh body/work sets, arbitrary present pop, potentially compressing lp.find, head/body skip, FOREIGN, ESCAPE, body add and exact self/back-edge predecessor scan. Five roots derive dictionary/array heap and owner frames, every native saved payload, saved memory/row registries, outer tuple/link-list/row ownership and contents; the final root composes the original capture/selected registration/paired add/actual DFS prefix with dry-run, for every finite normal outcome.'
domain='Prepared UF correction, unchanged original; logical plain-integer native containers and finite normal runs. Original ordinary BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and original payload/item typing. Actual capture/selected registration/paired add/DFS/dry-run. Existing DFS adapter entry Jungle/graph/all17 read domain is explicit and not yet derived for UF; dry-run head/seeds caller dispatch and full self/operand/address binding remain open. No desired AFTER, protection oracle or SourceOuterMemory premise. Fixed-vertex paper scope retained.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryRunExtend_restore_forest: compose original capture-derived forest/order/link coverage, complete prefix/dry-run saved inputs and existing clear/update plus saved-value loop to recover every original parent/rank without unchanged AFTER premises. Then bind exact insert_edge dry-run dispatch/head/seeds, fallback/full-sweep/rebuild probes, complete restore-helper order and candidate-edge/fresh-key cleanup/direct/fallback/exception rejection. UF-specific DFS entry Jungle/read/self/operand domain, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open; correction prepared/unapplied, original kernel witness retained.'
reader=(f/'source_uf_registration_dfs_probe_binding.py').read_text()
reader=reader.replace('import source_uf_registration_operations_restore_binding as preceding','import source_uf_registration_dfs_probe_binding as preceding')
reader=reader.replace("name = 'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json'","name = 'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
dryTemplate="def _dry_run_extend(self, head, seeds):\n    (body, worklist) = (set(), set(seeds))\n    while len(worklist) != 0:\n        v = worklist.pop()\n        rv = self.lp.find(v)\n        if rv == head or rv in body:\n            continue\n        if self.looptype.get(rv, NONHEADER) == REDUCIBLE:\n            return ('FOREIGN', None)\n        if not dfs.do_isAncestor(self.dfs_int, head, rv):\n            return ('ESCAPE', None)\n        body.add(rv)\n        for w in self.pred[rv]:\n            if w == rv or dfs.do_isBackEdge(self.dfs_tree, self.dfs_int, w, rv):\n                continue\n            worklist.add(w)\n    return ('OK', body)"
extra="    dryTemplate = ast.parse("+repr(dryTemplate)+").body[0]\n    dryActual = next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_dry_run_extend')\n    require(digest(dryActual)==digest(dryTemplate),'Exact UF dry-run source order or guard changed')\n    commonRaw=(REPO/'lnf/lnf_common.py').read_bytes()\n    require(hashlib.sha256(commonRaw).hexdigest()=="+repr(__import__('hashlib').sha256((Path('lnf/lnf_common.py')).read_bytes()).hexdigest())+",'Frozen common constants changed')\n    constants=ast.parse(commonRaw).body[1]\n    require(isinstance(constants,ast.Assign) and ast.literal_eval(constants.value)==(0,1,2,3),'NONHEADER/REDUCIBLE constants changed')\n"
reader=reader.replace('    dfsRaw=',extra+'    dfsRaw=',1)
reader=reader.replace("'prepared_candidate_dfs_statements_ast_sha256':", "'prepared_dry_run_ast_sha256': digest(dryActual), 'dry_run_return_binding': 'OK returns body; FOREIGN and ESCAPE return None; body index is the actual internal fresh set', 'common_constants_source_sha256': hashlib.sha256(commonRaw).hexdigest(), 'prepared_candidate_dfs_statements_ast_sha256':")
(f/'source_uf_dry_run_extend_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_run_extend_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_registration_dfs_probe/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_dry_run_extend';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-dry-run-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
raw=Path('/tmp/lnf-uf-dry-run-1.log').read_bytes();(a/'lnf-uf-dry-run-1.log.md').write_bytes(raw);(a/'lnf-uf-dry-run-1.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  lnf-uf-dry-run-1.log.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'One changed module passed with exact cache reuse. Five theorem roots. Actual selected registration, paired edge insertion and complete incremental DFS composed; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn224 actual UF dry-run saved-input protection: '+closed+' Exact domain: '+domain+' Acceptance met for derived complete saved inputs through all finite normal dry-run outcomes after the actual capture/registration/edge/DFS prefix. One changed target passed under Lean4.35.0-rc3, all logs/SHA retained. Five roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn224: UF dry-run saved-input protection\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Derive every saved native/outer content and ownership through finite actual dry-run outcomes and actual prefix; explicit adapter domain retained','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':5,'closed_finite_clause':closed,'next_lemma':'sourceUfDryRunExtend_restore_forest','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn224; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for derived complete saved inputs through all finite normal dry-run outcomes after the actual capture/registration/edge/DFS prefix. Lean4.35.0-rc3 passed: one changed module, all logs/SHA and exact cache counts retained. Five roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF endpoint selection and complete registration loop; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
