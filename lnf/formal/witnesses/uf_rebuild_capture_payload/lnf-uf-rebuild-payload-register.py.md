import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfRebuildPayloadShapes','SourceUfRebuildCapturePayload']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
closed='sourceUfRebuild_sweepDictionaries carries produced parent/type/forest shapes through actual receiver writes. counterSuffixDictionaryFrame preserves arbitrary existing dictionaries; counterSuffixCounts derives the actual integer triple. sweepCounterPayloadReads constructs full non-link UF payload from actual sweep/suffix and SAME pre-sweep DFS data; sweepCounterCapturePayload derives actual saved contents without full UF capture-boundary read premises.'
domain='Ordinary BEFORE caller graph storage, private receiver ownership and DFS snapshot reads; SAME chronological actual sweep, Counter suffix and prepared capture at the bound targets. Shape helpers use BEFORE storage/registry or dictionary typing; counts uses actual suffix only. No desired intermediate/AFTER typing, contents, frames, ownership, full UF payload reads or SourceOuterMemory premise. Native Counter/library semantics only.'
residual='R01/D3/snapshot_binding partial. Next sourceUfSweep_outerForestFrame: preserve seed-produced forest entries through actual headers/unions using parent/type distinctness from constructor allocations; derive reference-item attribute typing through actual mutable DSU transitions. Then bind captured links and full restore caller. Actual DFS-produced reads, unrestricted adopting/tree-deleting histories, dictionary integer/domain and DSU semantic invariants, D1/D2 repair/caller, library/physical/cost/totality and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_sweep_dictionaries/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_rebuild_capture_payload';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-rebuild-payload-shapes-1.log','lnf-uf-rebuild-capture-payload-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Both changed targets passed under Lean4.35.0-rc3. Both changed targets passed first attempt. Five roots derive produced native UF non-link payload shapes and actual capture contents by existing frames and capture theorem; no full UF capture-boundary payload premise. No source/checker/resource changes or whole row promotion; recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn275 actual UF rebuild non-link payload and prepared capture composition: '+closed+' Exact domain: '+domain+' Acceptance met for actual native non-link UF payload and saved capture; link rows, full restore/caller and realization open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Two changed targets passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. Five Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn275: actual UF rebuild non-link payload and prepared capture composition\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Derive actual sweep forest references/item typing and full link capture/restore caller','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':5,'closed_finite_clause':closed,'next_lemma':'sourceUfSweep_outerForestFrame','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn275; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for actual native non-link UF payload and saved capture; link rows, full restore/caller and realization open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: two new modules, all logs/SHA and exact cache counts retained. Five Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered five focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
