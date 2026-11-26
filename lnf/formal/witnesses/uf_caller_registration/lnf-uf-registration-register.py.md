import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfRegistrationDomain','SourceUfCallerRegistration']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
closed='sourceUfAddNode_registrationMemory derives maintained DFS/successor storage, predecessor registry, unchanged lp object and all old owners through complete actual UF add_node. sourceUfNewlyAdded_membership/noDuplicates bind original endpoint absence and ordered deduplication. sourceUfRegisterNodesRun_frames composes actual registration loops by deriving current storage/owners after each head. sourceUfCaller_registrationProbeSavedMemory protects complete captured payload, outer tuple and saved link list/rows through the selected actual registration loop.'
domain='Prepared UF correction only, original source unchanged. Ordinary BEFORE maintained DFS/successor storage, predecessor registry, loop role ownership allowed by the maintained storage model and outside snapshot payload roles, self private token other than graph tokens, lp attributes/forest ownership and complete original payload/item typing. Actual capture and selected endpoint registration in source order. Default-mode DFS registration domain retained. No protected AFTER or SourceOuterMemory input.'
residual='R01/D3/snapshot_binding remain partial. Next sourceUfCaller_registrationOperations_savedForest: compose selected registration loop frames with actual UF find/union operations and existing native forest/link restore; derive exact original forest/order and old item parent/rank without intermediate saved-content assumptions. Then extend through actual DFS/sweep/rebuild and full restore helper order, candidate graph/fresh-key cleanup and direct/fallback/exception rejection flow. D1/D2, repair/caller correctness, totality, physical/cost/alias scope, sorted rebuild and both papers remain open. Correction prepared/unapplied; kernel rejection witness retained.'
reader=(f/'source_uf_capture_add_node_restore_binding.py').read_text()
reader=reader.replace('import source_caller_d3_current_outer_binding as preceding','import source_uf_capture_add_node_restore_binding as preceding')
reader=reader.replace("name = 'CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json'","name = 'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json'","path=FORMAL/'UF_CALLER_REGISTRATION_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
# Preserve all preceding literal/AST products; add exact prepared-source order binding.
extra = Path('/tmp/uf-registration-ast-body.txt').read_text()
reader=reader.replace('    dfsRaw=',extra+'    dfsRaw=',1)
reader=reader.replace("        'proof_roots': ROOTS,", "        'proof_roots': ROOTS, 'prepared_uf_source_sha256': hashlib.sha256(ufSource).hexdigest(), 'original_uf_source_sha256': hashlib.sha256(originalUf).hexdigest(), 'prepared_registration_statements_ast_sha256': [digest(n) for n in registrationStatements],")
(f/'source_uf_caller_registration_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_caller_registration_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_d3_current_outer/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_caller_registration';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-registration-domain-2.log','lnf-uf-caller-registration-3.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed with exact cache reuse. Five theorem roots. Actual endpoint selection and complete UF registration loop composed; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn221 actual UF capture/registration/forest restore: '+closed+' Exact domain: '+domain+' Acceptance met for exact endpoint selection and saved-content protection through actual complete registration loops. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Five roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn221: UF capture, complete registration and forest/link restore\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF registration/restore composition','acceptance':'Derive current representation and all captured snapshot data through actual selected endpoint registration, without AFTER premises','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':5,'closed_finite_clause':closed,'next_lemma':'sourceUfCaller_registrationOperations_savedForest','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn221; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for exact endpoint selection and saved-content protection through actual complete registration loops. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Five roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF endpoint selection and complete registration loop; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
