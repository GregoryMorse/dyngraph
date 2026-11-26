import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfDryCallRestoreReferences','SourceUfInsertionRestoreRun']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='Two roots derive final self DFS references through every actual restore phase and compose final DFS/container/forest/link/loop/scheduler restoration under a complete normal helper run. Both tuple unpacks bind actual locals; the child receiver is read after the child-row slices and proved original from capture and caller frames.'
domain='Prepared unapplied correction, fixed-vertex paper scope, finite normal native source runs. Original maintained successor/predecessor storage, admissible loop/self roles, lp native attributes/role71 distinct from self, forest role72, original payload/item typing; actual capture/registration/add/DFS/dry and complete helper runs; captured child/interval row selections and original child/interval/forest key-order coverage. Helper locals and receivers are derived, not supplied as phase premises. No desired AFTER, unchanged probe, content oracle or SourceOuterMemory premise. Existing original target aliases remain allowed.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryCall_restoreHelper_normalizedRows: relabel only unused ghost row.values, retaining actual keys/receivers/runs; choose annotations from protected captured payload, derive captured row selections, and apply sourceUfDryCall_restoreHelper_observations. Bind fallback/rebuild, candidate-edge/fresh-key cleanup and rejection branches next. Chronological DSU role71/entry and Jungle/graph/read/self/operand/semantic-node layout, D1/D2, repair/caller, totality, physical/cost/aliases and both papers remain open. Original witness/proofs retained; correction prepared/unapplied.'
reader=(f/'source_uf_dry_call_loop_fields_binding.py').read_text()
reader=reader.replace('import source_uf_dry_call_loop_state_binding as preceding','import source_uf_dry_call_loop_fields_binding as preceding')
reader=reader.replace("name = 'UF_DRY_CALL_LOOP_STATE_SOURCE_BINDING.json'","name = 'UF_DRY_CALL_LOOP_FIELDS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_CALL_LOOP_FIELDS_SOURCE_BINDING.json'","path=FORMAL/'UF_WHOLE_RESTORE_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_uf_whole_restore_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_whole_restore_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_dry_call_loop_fields/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_whole_restore';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-dry-references-2.log','lnf-uf-whole-restore-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed with exact cache reuse. Two theorem roots; complete normal helper observations with explicit captured row selections; rejection/caller remains partial. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn235 actual UF complete helper observations: '+closed+' Exact domain: '+domain+' Acceptance met for complete normal helper observations with derived unpack/receiver binding; captured row selections and rejection/caller binding remain open. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn235: UF complete helper observations\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Normalize unused row-value annotations from captured payload, derive actual row selections and compose whole-helper observations','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceUfDryCall_restoreHelper_normalizedRows','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn235; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for complete normal helper observations with derived unpack/receiver binding; captured row selections and rejection/caller binding remain open. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Two roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF complete helper observations; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
