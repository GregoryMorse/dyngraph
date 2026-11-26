import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfFallbackSavedInputs', 'SourceUfCallerFallbackInputs']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
closed='sourceUfFallbackFailure_savedInputs transports all seven native saved restore-input clauses through actual native DFS and false UF traversal, including optional level data, dictionary orders/referenced rows, DFS/outer tuples and every captured link tuple. sourceUfFallbackCounter_savedInputs handles the actual leading fallback_ops write. The existing sourceCallerInsertionDfsRun_oldOwners supplies owner preservation from actual incremental DFS history. sourceUfCaller_registrationDfsFallback_savedInputs composes actual capture, selected registration, paired candidate insertion, incremental DFS, counter write/cost read and failed rebuild from original BEFORE reads.'
domain='BEFORE maintained backend and both graph registries; parent/type/caller ownership and existing exclusions; native lp type/distinctness, forest owner, UfInsertionPayloadReads and forest referenced-item typing; actual capture/registration/edge/DFS runs, literal fallback counter read/write and cost read, and native-order failed rebuild. The generic failure theorem takes BEFORE saved memory/contents and links; the caller theorem derives all seven clauses from actual capture/prefix. No AFTER native restore-input or owner premise, SourceOuterMemory assumption, unchanged after-state or normal-return UF sweep. Branch dispatch/threshold selection and catch/rejection remain outside this clause; fixed-vertex edge-update paper scope retained.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_savedInputs: transport the derived native inputs through actual fallback catch and graph cleanup, then compose full prepared restore helper (including original UF item parent/rank) and reject return/counter observations. Bind dispatch/catch execution and original-target receivers separately; no claim that saved helper inputs alone imply whole rollback. Full caller histories/branch selection, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_fallback_saved_arrays/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_caller_fallback_inputs';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-caller-fallback-inputs-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two modules passed under Lean4.35.0-rc3. Three roots compose all seven native saved-input clauses from actual capture/prefix through literal fallback counter/cost operations and failed rebuild. Catch/rejection and whole caller remain open. No source/checker/resource changes or whole row promotion; recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn286 actual captured restore inputs through caller prefix and failed fallback: '+closed+' Exact domain: '+domain+' Acceptance met for all seven saved-input clauses from actual capture/prefix through counter write/cost read and failed rebuild; catch/rejection and dispatch remain open. Full restore/catch/caller composition remains open; recursive binding pending resource failure. Changed target passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. Three Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn286: actual captured restore inputs through caller prefix and failed fallback\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Compose derived captured helper inputs through actual catch graph cleanup and full restore, preserving original UF item parent/rank; derive reject return/counter observations','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':3,'closed_finite_clause':closed,'next_lemma':'sourceUfFallbackReject_savedInputs','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn286; manual pauses only; reducible first. D3/snapshot_binding partial; UF witness retained; correction prepared/unapplied.\n\nClosed: sourceUfFallbackFailure_savedInputs transports all seven saved helper-input clauses through actual native DFS and failed UF traversal. Includes optional depth dictionary, dictionary orders/referenced row arrays, DFS/outer tuples and captured link tuples. sourceUfFallbackCounter_savedInputs covers the executed fallback_ops write. The existing sourceCallerInsertionDfsRun_oldOwners supplies ownership from actual incremental DFS history. sourceUfCaller_registrationDfsFallback_savedInputs composes actual capture/registration/edge/DFS, fallback counter write/cost read and failed rebuild.\n\nExact domain: ordinary BEFORE maintained storage and both graph registries, parent/type/caller ownership/exclusions, lp type/distinctness, forest owner, native payload reads and forest-item typing; actual source runs. No desired AFTER reads/owners, SourceOuterMemory or unchanged-state premise. Caller theorem derives its seven saved-input clauses from capture. Dispatch/threshold/catch selection is not yet proved. Fixed-vertex edge-update paper scope retained.\n\nAcceptance met for captured native helper inputs through failed fallback. Three public roots registered; focused pinned Lean build/cache counts and all failed/passed logs retained in witnesses/uf_caller_fallback_inputs. Finite binder/evidence hashes checked; recursive ancestor remains pending preserved256MiB failure. No whole status promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger. Current batch awaits trusted capture/controller audit.\n\nNext exact lemma/tactic: sourceUfFallbackReject_savedInputs — compose the seven clauses through actual catch graph cleanup, then full prepared restore helper and reject return/counter observations; bind original-target receivers and original UF item parent/rank. Saved helper-input protection alone is not whole rollback.\n\nResidual: catch/dispatch/whole caller histories, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.\n'

assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered three focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
