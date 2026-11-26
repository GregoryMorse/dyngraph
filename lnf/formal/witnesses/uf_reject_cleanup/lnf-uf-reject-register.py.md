import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfRejectGraphCleanup','SourceUfRejectCallerInputs']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
closed='Five roots bind the independent conditional reject discards in source order and prove native non-set/owner frames, maintained storage and all seven saved-input clauses. Actual capture/registration/edge/DFS/dry-call composition derives cleanup output inputs without an AFTER graph registry or unchanged heap premise.'
domain='Prepared unapplied correction; fixed-vertex scope, empty newly_added cleanup; finite normal native runs. Recorded had_succ/had_pred booleans parameterize both skip/discard cases independently. The actual caller root retains original maintained graph/DFS storage, loop/self roles, lp attributes distinct from self, forest role72, original payload/item typing and actual capture/registration/add/DFS/dry-call/cleanup runs. No desired AFTER reads, unchanged probe, content oracle or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryReject_restoreHelper_observations: factor the normal-helper proof over an actual cleanup prefix, using derived saved inputs and transporting original receiver/row domains through the native non-set frame; do not synthesize an unchanged dry-call state. Bind recorded guards to original membership and fixed-vertex newly_added emptiness, then rejection counter/return behavior. Original forest coverage, chronological DSU role71/entry, Jungle/graph/read/self/operand/semantic-node layout, fallback/rebuild/all rejection branches, D1/D2, repair/caller, totality and physical/cost remain open. Witness/proofs retained; correction prepared/unapplied.'
reader=(f/'source_uf_normalized_restore_binding.py').read_text()
reader=reader.replace('import source_uf_whole_restore_binding as preceding','import source_uf_normalized_restore_binding as preceding')
reader=reader.replace("name = 'UF_WHOLE_RESTORE_SOURCE_BINDING.json'","name = 'UF_NORMALIZED_RESTORE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_NORMALIZED_RESTORE_SOURCE_BINDING.json'","path=FORMAL/'UF_REJECT_CLEANUP_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
reader=reader.replace('    reusedProofs=','    rejectTemplate = ast.parse(\'def reject():\\n    if not had_succ: self.succ[x].discard(y)\\n    if not had_pred: self.pred[y].discard(x)\\n    for n in reversed(newly_added):\\n        del self.succ[n]; del self.pred[n]\\n    _restore_uf_insertion(self, saved)\\n    self.rejected_ops += 1\\n    if not irreducible_is_error: return False\\n    raise ValueError("Irreducible")\').body[0]\n    rejectActual = next(n for n in insertion.body if isinstance(n,ast.FunctionDef) and n.name==\'reject\')\n    require(digest(rejectActual)==digest(rejectTemplate),\'Exact prepared reject discard/cleanup/restore/counter/return order changed\')\n    # Lean cleanup covers the first three statements with newly_added=[];\n    # counters/return/raise are guarded here but remain explicit proof gaps.\n    reusedProofs=',1)
(f/'source_uf_reject_cleanup_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_reject_cleanup_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_normalized_restore/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_reject_cleanup';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-reject-cleanup-1.log','lnf-uf-reject-caller-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed with exact cache reuse. Five theorem roots; saved-input protection through literal reject cleanup and actual caller composition; complete restoration/rejection remains partial. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn237 actual UF reject cleanup saved-input protection: '+closed+' Exact domain: '+domain+' Acceptance met for actual cleanup saved-input protection with both recorded guard cases; helper-after-cleanup and whole rejection remain open. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Five roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn237: UF reject cleanup saved-input protection\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Compose normal restoration after literal fixed-vertex reject cleanup using derived inputs and original receiver domains','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':5,'closed_finite_clause':closed,'next_lemma':'sourceUfDryReject_restoreHelper_observations','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn237; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for actual cleanup saved-input protection with both recorded guard cases; helper-after-cleanup and whole rejection remain open. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Five roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF reject cleanup saved-input protection; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
