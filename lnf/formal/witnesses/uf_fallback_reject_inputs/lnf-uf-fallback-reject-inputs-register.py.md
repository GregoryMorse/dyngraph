import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfFallbackRejectInputs']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='sourceUfFallbackReject_savedInputs preserves all seven native saved helper-input clauses through actual native DFS, interrupted UF traversal and independent conditional successor/predecessor cleanup. sourceUfCaller_registrationDfsFallbackReject_savedInputs derives these clauses from original BEFORE reads through actual capture, selected registration, paired insertion, incremental DFS, literal fallback counter/cost operations, failed rebuild and cleanup.'
domain='Generic theorem uses BEFORE native saved memory/contents, tuple/link reads, live storage and graph registry; caller theorem derives these from original maintained backend, both graph registries, parent/type/caller ownership/exclusions, lp type/distinctness, forest owner, payload reads and forest-item typing. Both take actual failed fallback and cleanup runs. Cleanup retains arbitrary hadSucc/hadPred booleans; their original chronological membership binding is residual. Fixed registered vertex edge updates, empty newly_added deletion loop. No desired AFTER reads/ownership, SourceOuterMemory, unchanged after-state or normal-return UF sweep premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreHelper_observations: extract a native seven-input restore lemma from the existing dry-path helper proof, derive original target receiver reads and row selections after fallback cleanup, and compose full helper including original UF item parent/rank and reject return/counter. Dispatch/catch selection and original hadSucc/hadPred binding remain open; saved-input protection is not whole rollback. Whole caller histories, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_caller_fallback_inputs/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_fallback_reject_inputs';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-fallback-reject-inputs-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'One module passed under Lean4.35.0-rc3. Two roots compose all seven native saved-input clauses through failed fallback and actual rejection graph cleanup. Full helper observations and dispatch/catch selection remain open. No source/checker/resource changes or whole row promotion; recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn287 saved helper inputs through failed fallback and actual rejection cleanup: '+closed+' Exact domain: '+domain+' Acceptance met for all seven saved-input clauses through actual failed fallback and rejection graph cleanup; full helper observations and dispatch/catch selection remain open. Full restore/catch/caller composition remains open; recursive binding pending resource failure. Changed target passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. Two Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn287: saved helper inputs through failed fallback and actual rejection cleanup\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Extract native seven-input restore-helper lemma and derive original target reads/row selections through failed fallback cleanup; compose original UF item parent/rank and reject return/counter','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceUfFallbackReject_restoreHelper_observations','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn287; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; UF witness retained.\n\nClosed: sourceUfFallbackReject_savedInputs transports all seven saved helper-input clauses through actual failed native DFS/UF rebuild followed by rejection graph cleanup. sourceUfCaller_registrationDfsFallbackReject_savedInputs derives them from original BEFORE reads through actual capture/registration/edge/incremental DFS, fallback counter write/cost read, failure and cleanup. Native saved data, missing keys/order, row arrays, optional depth, tuples, link parent/rank tuples and ownership survive.\n\nExact domain: generic BEFORE native saved inputs/live graph registry; caller BEFORE maintained backend/both graph registries, ownership/exclusions, lp type/distinctness, forest owner, payload reads/item typing; actual source runs. Independent conditional discards retain arbitrary hadSucc/hadPred; original chronological membership binding remains open. Fixed registered vertices and empty newly_added deletion loop. No desired AFTER premise, SourceOuterMemory or unchanged-state assumption.\n\nAcceptance met for all seven inputs after actual rejection cleanup. Two roots registered; focused pinned Lean result and cache counts retained in witnesses/uf_fallback_reject_inputs. Finite binder/evidence hashes checked; recursive ancestor remains pending preserved256MiB failure. Whole row statuses unchanged.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.\n\nNext exact lemma/tactic: sourceUfFallbackReject_restoreHelper_observations — extract a native seven-input lemma from existing dry helper proof; derive original target receiver reads and row selections after fallback cleanup; compose full helper including original UF item parent/rank, then reject return/counter.\n\nResidual: full helper/dispatch/catch selection, original membership flags, whole caller histories, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Saved inputs alone do not prove rollback. general_restoration_proved=false.\n'

assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered two focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
