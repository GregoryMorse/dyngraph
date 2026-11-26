import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfTreeFallbackReject']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==1
closed='sourceUfFallbackReject_dispatchBinding binds the concrete prepared x!=y/tree-parent-equals-x fallback branch: actual caller dfs_tree and pred reads, fallback counter read/increment, last_size read, caught actual rebuild failure, recorded-flag graph cleanup, full saved.tuple restore and reject return. It composes full original graph/backend snapshot observations with original rejected_ops+1 and returnedFalse/raisedIrreducible completion.'
domain='Fixed registered-vertex edge updates; native original backend/both graph registries, payload reads, typed captured items, caller/auxiliary/loop-parent/forest ownership, original forest completeness, rejected_ops read and non-frame token; actual preamble, paired insertion, incremental DFS and SourceUfTreeFallbackRejectRun. Its chronological guard reads are execution premises, not desired output premises. Graph observation equality is integer membership, not enumeration order; snapshot observations are the explicit UfRollbackSnapshotObservations projection, not arbitrary physical heap equality. No desired AFTER reads/owners/contents/frames or SourceOuterMemory.'
residual='R01/D3/snapshot_binding partial. Next sourceUfForeignFallbackReject_savedInputs: transport original snapshot/native domains across an actual FOREIGN dry-run call before fallback, then reuse caught-rebuild/helper/tail results and bind the second dispatch path. Whole-D3 early guards remain distinct from adopting insertion followed by UF rejection. Native legal caller histories and BEFORE-domain derivations, other failure modes and execution totality remain open. DSU semantics, D1/D2 repair/caller, physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_fallback_complete_observations/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_tree_fallback_reject';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-tree-fallback-reject-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'One changed module and one general public root passed pinned Lean4.35.0-rc3: 1 compiled/601 exact cache hits. Concrete tree-edge dispatch/caught-rebuild rejection only; FOREIGN path and whole scopes remain open. Recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn299 concrete tree-edge fallback dispatch/catch: '+closed+' Exact domain: '+domain+' Acceptance: original graph/backend observations, original rejection counter increment and completion through the guarded caught exception path. Focused kernel pass; whole scopes partial. Whole-D3 review: paper non-adopting insertion/non-tree deletion are distinct from adopting insertion followed by UF rejection; this root closes one prepared UF caller branch, not whole D3 or arbitrary physical equality. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-render-stream.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn299: concrete tree-edge fallback dispatch/catch\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Bind FOREIGN dry-run fallback after protecting captured state and native domains across the actual call','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':1,'closed_finite_clause':closed,'next_lemma':'sourceUfForeignFallbackReject_savedInputs','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn299; reducible first; manual pauses only. Previous turn: verified progress. Correction prepared/unapplied; original witness preserved.\n\nClosed: sourceUfFallbackReject_dispatchBinding. New SourceUfTreeFallbackRejectRun binds x!=y, actual caller dfs_tree/pred reads selecting the tree-edge fallback, actual fallback counter/cost reads, failed native rebuild, caught ValueError path to conditional graph cleanup, saved.tuple full restore and rejection return. Composing existing roots yields full UfRollbackSnapshotObservations, original rejected_ops+1 and logical return/raise completion.\n\nExact domain: fixed registered vertices; original native backend/both graph registries, payload reads/typed items, auxiliary/caller/loop-parent/forest ownership, forest completeness and original counter read; actual preamble/paired insertion/incremental DFS then concrete branch. No desired AFTER reads/owners/frames/contents, SourceOuterMemory or unchanged-state premise. Observations concern named snapshot fields and integer graph membership, not arbitrary physical equality or set enumeration order.\n\nAcceptance met: one general root passed Lean4.35.0-rc3, 1 compiled/601 exact cache hits. Finite source/AST binding and evidence: witnesses/uf_tree_fallback_reject. Whole statuses remain partial; recursive binding gate pending preserved256MiB failure.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Current batch awaits trusted capture/controller audit.\n\nWhole-D3 review: paper non-adopting insertion/non-tree deletion guards are separate from adopting insertion followed by UF rejection. This closes the prepared tree-edge fallback branch, not all caller histories or whole D3. FOREIGN fallback, other failure modes and native BEFORE-domain derivations remain.\n\nNext exact lemma/tactic: sourceUfForeignFallbackReject_savedInputs — invert actual FOREIGN dry-call dispatch/allocation/loop; reuse sourceUfDryCall_savedInputs and native graph/caller frames; transport captured observations and original counter to fallback entry, then compose caught-rebuild/helper/tail results.\n\nResidual: whole R01/D3/snapshot_binding, chronological legal caller domains, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers. general_restoration_proved=false.\n'

assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered one successfully compiled Lean root; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
