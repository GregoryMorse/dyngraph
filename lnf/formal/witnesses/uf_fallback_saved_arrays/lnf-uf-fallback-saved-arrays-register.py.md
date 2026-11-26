import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceRebuildSavedArrayDescent', 'SourceRebuildSavedArrayPreparation', 'SourceRebuildSavedArrayLoop', 'SourceUfFallbackSavedArrays']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==10
closed='sourceRebuildWhile_savedArrayFrame protects BEFORE native arrays with private token distinct from stack 2 and native cursor 11 through actual finite native DFS. Pending-stack provenance establishes actual cursor/stack receiver ownership; tree target roles come from actual maintained field reads. sourceUfRebuild_dfsSavedArrayFrame composes setup/seed/loop/return and three caller assignments; sourceUfFallbackFailure_savedArrayFrame extends exact saved array contents and ownership through the actual false UF sweep.'
domain='BEFORE StorageLive, successor GraphCellRegistry, native array type and private owner token unequal to 2 and 11; actual native-order (none) DFS and, for fallback, caller private ownership plus SourceUfFallbackFailureRun. Loop lemma uses BEFORE maintained storage, pending-stack invariant and actual successor field; DFS wrapper derives them from actual setup/seed. Covers saved referenced rows when earlier capture/prefix provides original array type/private owner. No AFTER reads/frames/domains, unchanged-state premise, SourceOuterMemory or normal-return sweep.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackFailure_savedInputs: instantiate dictionary/array protection with actual capture and caller-prefix saved object/row owners and reads, transport all helper input relations, then compose failed fallback catch/rejection cleanup and full restore. General saved-input transport remains open. Full caller histories/branch selection, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_fallback_saved_dictionaries/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_fallback_saved_arrays';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-fallback-saved-arrays-5.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Four new modules passed under Lean4.35.0-rc3. Actual pending stack/cursor provenance and token separation derive saved-array protection through native DFS and interrupted sweep. Ten roots include primitive descent/preparation frames; whole saved-input relations and catch remain open. No source/checker/resource changes or whole row promotion; recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn285 actual saved array protection through native DFS and interrupted fallback: '+closed+' Exact domain: '+domain+' Acceptance met for saved private arrays through actual native DFS and failed sweep; capture/prefix instantiation, whole saved-input relations and catch/rejection remain open. Captured row-array owner/type instantiation and full caller history remain open; recursive binding pending resource failure. Changed target passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. Ten Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn285: actual saved array protection through native DFS and interrupted fallback\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Instantiate actual saved dictionary/array/row inputs using capture and caller-prefix owners/reads; compose all input relations through interrupted sweep and catch/rejection','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':10,'closed_finite_clause':closed,'next_lemma':'sourceUfFallbackFailure_savedInputs','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn285; manual pauses only; reducible first. D3/snapshot_binding partial; UF witness retained; correction prepared/unapplied.\n\nClosed: sourceRebuildWhile_savedArrayFrame protects exact array contents and ownership through actual native DFS. sourceUfRebuild_dfsSavedArrayFrame extends protection from BEFORE root-list/setup/seed through return and three caller assignments. sourceUfFallbackFailure_savedArrayFrame composes the actual false UF sweep. Seven descent/preparation roots supply the primitive steps.\n\nExact domain: BEFORE live storage, successor GraphCellRegistry, native array type and private owner token unequal to stack 2 and cursor 11; actual none-order DFS. Fallback additionally needs caller private ownership. The wrapper derives pending-stack and child-field invariants from setup/seed. Actual cursor provenance and maintained tree reads derive mutation-target separation. No desired AFTER premise, SourceOuterMemory or assumed unchanged state. Saved rows require their original type/owner from capture and caller prefix.\n\nAcceptance met for generic private arrays through native DFS and interrupted sweep. Lean4.35.0-rc3 passed: 2 compiled/559 exact cache hits; ten public roots registered. Failed elaboration logs and source/evidence hashes retained. Finite binder passed; recursive ancestor gate remains pending the preserved 256 MiB failure. No whole claim promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger; current batch awaits trusted capture/controller audit.\n\nNext exact lemma: sourceUfFallbackFailure_savedInputs. Instantiate saved dictionary/array/row protection using actual capture and pre-fallback caller-prefix owners and reads; transport each restore-helper input relation through actual DFS/false sweep, then compose catch/rejection cleanup and full restore.\n\nResidual: general saved-input transport, complete caller histories/branch selection, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers remain open. general_restoration_proved=false.\n'

assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered ten focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
