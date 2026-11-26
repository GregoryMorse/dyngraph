import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfRejectGuardBinding']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='Actual native preamble derives newly_added=[] and registered=captured from original endpoint presence through real snapshot capture. Recorded had_succ/had_pred equal original successor/predecessor memberships. Native add followed by the correctly conditional discard restores EVERY integer membership and native row uniqueness, allowing changed enumeration.'
domain='Prepared unapplied correction; fixed-vertex endpoints, explicit succ/pred receiver parameters. BEFORE dictionary typing, successor x/y reads, predecessor y read and native integer rows; actual capture, short-circuit native membership reads and complete registration run. No AFTER/storage/content oracle or SourceOuterMemory. Separate native row rollback assumes actual consecutive add/conditional-discard normal runs; it does not assert graph preservation across the intervening DFS/dry/helper path.'
residual='R01/D3/snapshot_binding partial. Next sourceUfReject_graphRows_afterDry: derive graph dictionary/row protection across actual incremental DFS and dry calls, then compose paired add/recorded-flag cleanup with sourceUfReject_nativeRowRollback for every graph row. Bind cleanup/helper/counter/return order and concrete reject dispatch, reusing complete helper observations. Self.succ/self.pred and original forest coverage/DSU role71 must be bound to legal history. Chronological Jungle/graph/read/self/operand/semantic-node layout, full rejection/fallback/rebuild, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Witness/prior proofs retained; correction prepared/unapplied.'
reader=(f/'source_uf_dry_reject_whole_helper_binding.py').read_text()
reader=reader.replace('import source_uf_dry_reject_sequence_binding as preceding','import source_uf_dry_reject_whole_helper_binding as preceding')
reader=reader.replace("name = 'UF_DRY_REJECT_SEQUENCE_SOURCE_BINDING.json'","name = 'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING.json'","path=FORMAL/'UF_REJECT_GUARDS_SOURCE_BINDING.json'")
reader=reader.replace('import source_uf_dry_reject_whole_helper_binding as preceding','import source_uf_dry_reject_sequence_binding\nimport source_uf_dry_reject_whole_helper_binding as preceding')
reader=reader.replace('import source_rebuild_existing_rows_binding','import source_rebuild_scan_tree_rows_binding\nimport source_rebuild_existing_rows_binding')
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_uf_reject_guards_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_reject_guards_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_dry_reject_whole_helper/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_reject_guards';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-reject-guards-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'One changed target passed after supplying native guard value parameters and using pinned core list/object injection lemmas; failed log retained. Two public roots; fixed-vertex preamble and native row rollback, chronological graph and whole rejection partial. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn241 fixed-vertex UF preamble and native row rollback: '+closed+' Exact domain: '+domain+' Acceptance met for native preamble/registration and extensional native row rollback; chronological graph rollback and concrete rejection remain open. One changed target passed under Lean4.35.0-rc3, all logs/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn241: fixed-vertex UF preamble and native row rollback\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Derive chronological graph protection then compose paired add/recorded-flag cleanup; bind helper/counter/return order','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceUfReject_graphRows_afterDry','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn241; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for native preamble/registration and extensional native row rollback; chronological graph rollback and concrete rejection remain open. Lean4.35.0-rc3 passed: one changed module, all logs/SHA and exact cache counts retained. Two roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered fixed-vertex UF preamble and native row rollback; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
