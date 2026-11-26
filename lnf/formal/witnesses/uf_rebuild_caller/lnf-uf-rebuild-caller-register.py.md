import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfRebuildRegistrationRestore','SourceUfRebuildCallerRows']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
closed='sourceUfInsertionCapture_lpBeforeType derives pre-capture receiver attributes from actual forest read, BEFORE liveness/ownership and existing capture frames; sweepReceiverDistinct derives caller/DSU separation from actual allocation freshness. registrationOperations_restoreForest composes rebuild-produced full payload, auxiliary owners, complete enumeration and item typing with actual registration/DSU/shallow-forest/link restore, restoring every populated forest item parent/rank. dryRestorePrefix_rowsDomain and rejectCleanupRestorePrefix_rowsDomain derive child/interval saved-row protection through actual registration, edge insertion, DFS, dry run and restore prefix, including rejection graph cleanup.'
domain='Ordinary BEFORE caller graph storage, private receiver ownership/excluded role and DFS snapshot reads; SAME actual normal rebuild, prepared capture and explicitly stated caller phases. No full UF capture-boundary payload, auxiliary owner, receiver type/separation, desired AFTER read/contents/frame or SourceOuterMemory premise. Row original reads refer to rebuilt capture boundary; DFS payload is SAME pre-sweep data. Fixed-vertex edge updates.'
residual='R01/D3/snapshot_binding partial. Next sourceUfRebuild_rejectCleanupRestorePrefix_childrenNormalized: compose existing rejection normalization with the now-derived rebuild/capture inputs, then bind interval/reverse/forest/loop restore and saved links through actual caller restore chronology. General registration-plus-DSU phase is proved; full DFS/dry/reject caller rollback, unrestricted adopting/tree-deleting histories, DFS-produced reads, DSU semantic invariants, D1/D2 repair/caller, physical/library/cost/totality and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_rebuild_owners/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_rebuild_caller';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-rebuild-registration-restore-2.log','lnf-uf-rebuild-caller-rows-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two new modules passed under Lean4.35.0-rc3. Reused sourceUfForest_readField to resolve receiver read elaboration without a new sweep layer or statement weakening. Five roots discharge rebuild-derived registration/restore and DFS/dry/reject row-domain inputs. No source/checker/resource changes or whole row promotion; recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn279 actual UF rebuild registration restoration and caller row domains: '+closed+' Exact domain: '+domain+' Acceptance met for rebuild-derived registration/DSU forest restoration and actual DFS/dry/rejection saved-row domains; full caller restore and realization open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Both changed targets passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. Five Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn279: actual UF rebuild registration restoration and caller row domains\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Compose rejection child normalization and remaining actual caller restore phases','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':5,'closed_finite_clause':closed,'next_lemma':'sourceUfRebuild_rejectCleanupRestorePrefix_childrenNormalized','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn279; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for rebuild-derived registration/DSU forest restoration and actual DFS/dry/rejection saved-row domains; full caller restore and realization open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: two new modules, all logs/SHA and exact cache counts retained. Five Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered five focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
