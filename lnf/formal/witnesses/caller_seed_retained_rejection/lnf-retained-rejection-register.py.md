import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerRetainedRejection','SourceCallerSeedRetainedRejection']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
closed='sourceCallerInsertionCleanupLoop_asRootDeletion identifies the actual root1 cleanup transition with the existing nonisolated cleanup proof. sourceRedSeqInsertionRun_retainedRejectedOriginalData derives full returned-false caller rollback, including actual endpoint registration/cleanup, from BEFORE presence, absent edge and root-or-incidence in either direction. sourceRedSeqStateRegistration_rejectedInsertion_retainedCleanup_snapshotReads derives every native premise from actual constructor/registration/paired seed semantics and proves shared before/after six-field payloads, original child/interval values, exact key domains, restored valid row references, tree/LNF frames and original graph memberships.'
domain='Fixed semantic vertices with injective virtual0/root1 labels, actual root1 construction, guarded registration and paired seed stages. The proposed pair is absent BEFORE; each endpoint is root or incident to an original semantic edge in either direction. Actual full SourceRedSeqInsertionRun returns false. No AFTER reads/frame/owner, cleanup-guard certificate or SourceOuterMemory premise. Saved row addresses may change; values and valid restored references are proved.'
residual='Whole D3/snapshot_binding partial. Next sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads: derive post-rejection semantic graph reads from current native registries, unchanged graph dictionary objects and restored original memberships, then compose chronological caller histories. Arbitrary accepted/mixed histories and complete all17 current-read induction remain. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_seed_insertion_bridge_binding.py').read_text()
reader=reader.replace('import source_caller_registration_jungle_binding as preceding','import source_caller_seed_insertion_bridge_binding as preceding')
reader=reader.replace("name = 'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json'","name = 'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json'","path=FORMAL/'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_seed_retained_rejection_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_seed_retained_rejection_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_seed_insertion_bridge/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_seed_retained_rejection';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[('lnf-retained-rejection-1.log',1,329),('lnf-seed-retained-rejection-2.log',1,461)]
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed; constructor row-witness equalities needed two rfl fixes, with failed log preserved. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn212 complete retained-endpoint rejected caller and snapshot rows: '+closed+' Exact domain: '+domain+' Acceptance met for complete retained-endpoint rejected caller and snapshot rows. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Three roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn212: complete retained-endpoint rejected caller and snapshot rows\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 complete retained-endpoint rejected caller and snapshot rows','acceptance':'Derive complete returned-false caller cleanup from BEFORE semantic incidence; prove native six-field snapshot recovery and exact constructed row domains/references','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':3,'closed_finite_clause':closed,'next_lemma':'sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn212; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for complete retained-endpoint rejected caller and snapshot rows. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Three roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered constructed live Jungle and non-adopting insertion roots; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
