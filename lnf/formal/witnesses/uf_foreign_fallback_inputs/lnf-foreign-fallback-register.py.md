import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfForeignFallbackInputs', 'SourceUfForeignFallbackCounter']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
closed='sourceUfDryCall_graphRegistry derives graph dictionary/row registry and dictionary equality through every actual dry-call outcome. sourceUfForeignFallbackReject_savedInputs derives saved native memory, outer owners, payload/tuple/list/link contents from original capture/registration/insertion/DFS through actual FOREIGN dry call, fallback increment/cost, failed rebuild and conditional cleanup. sourceUfForeignFallbackReject_originalCounterAndCompletion derives final original rejected_ops+1 and logical completion through that dry call, failed fallback, cleanup, full helper and reject tail.'
domain='Fixed registered-vertex edge-update scope. Saved-input root uses original native maintained-backend/both graph registries, parent/type/caller ownership and exclusions, native loop-parent type/distinctness, forest ownership, payload reads/typed items, actual capture/registration/paired insertion/DFS/FOREIGN dry call/fallback/cleanup. Counter root uses original native backend/graphs, caller owner/non-frame token, counter read, native endpoint rows, actual fixed-vertex preamble and chronological runs. Generic graph root allows every dry-call outcome with only native BEFORE graph registry. No desired AFTER reads, owners, memory, contents or frames, SourceOuterMemory or unchanged-state premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfForeignFallbackReject_restoreHelper_observations: bind original helper receivers and saved rows through actual FOREIGN dry call plus failed fallback, then compose full original graph/backend snapshot observations and concrete FOREIGN catch dispatch. Current saved-input root stops before the full helper; counter root proves only counter/completion. Native legal caller histories/BEFORE-domain derivations, other failures, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers remain open. Recursive gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_tree_fallback_reject/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_foreign_fallback_inputs';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-foreign-fallback-inputs-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules and three general roots passed pinned Lean4.35.0-rc3. Initial saved-row tuple projection failed, corrected without changing theorem domain or guards; failed log retained. Source/cache reuse preserved. Saved helper inputs and original counter/completion through FOREIGN fallback; complete snapshot/dispatch binding remains open.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn300 FOREIGN dry-call/fallback saved inputs and original counter: '+closed+' Exact domain: '+domain+' Acceptance: derive cleanup-exit saved helper inputs and original counter/completion from actual chronological runs without intermediate output certificates. Three focused-pass roots; whole scopes partial. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-render-stream.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn300: FOREIGN dry-call/fallback saved inputs and original counter\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Bind original helper receivers/rows and complete graph/backend observations through FOREIGN dry-call/fallback, then concrete catch dispatch','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':3,'closed_finite_clause':closed,'next_lemma':'sourceUfForeignFallbackReject_restoreHelper_observations','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn300; reducible first; manual pauses only. Previous turn: verified progress. Correction prepared/unapplied; original witness preserved.\n\nClosed: sourceUfDryCall_graphRegistry protects native graph dictionary/row registry and dictionary equality through every actual dry-call outcome. sourceUfForeignFallbackReject_savedInputs derives all saved helper memory/owners/payload/tuple/list/link contents from original capture/registration/insertion/DFS through actual FOREIGN dry call, fallback increment/cost, failing rebuild and conditional cleanup. sourceUfForeignFallbackReject_originalCounterAndCompletion transports original rejected_ops through that actual dry call and derives final original+1 and logical completion through failed fallback, cleanup, full helper and reject tail.\n\nExact domain: fixed registered vertices; original native backend/both graph registries, payload/typed-item reads, auxiliary/caller ownership/exclusions, loop-parent native type/distinctness and forest ownership; actual chronological source runs. Counter root separately uses native endpoint rows, actual fixed-vertex preamble, original counter read and non-frame token. Generic graph root takes native BEFORE graph registry. No desired AFTER reads/owners/memory/frames/contents, SourceOuterMemory or unchanged-state premise.\n\nAcceptance met: three general roots in two changed modules passed pinned Lean4.35.0-rc3, using exact cache. Initial invalid projection failed; corrected log/evidence retained. Finite source/AST binding: witnesses/uf_foreign_fallback_inputs. Whole statuses partial; recursive source gate pending preserved256MiB failure.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.\n\nNext exact lemma/tactic: sourceUfForeignFallbackReject_restoreHelper_observations — transport original receiver/row/type frames through actual dry-call allocation/loop, reuse failed-rebuild and actual full-helper lemmas with newly derived saved inputs, then compose original graph/backend snapshot observations and concrete FOREIGN catch dispatch.\n\nResidual: saved-input theorem stops at cleanup, counter theorem closes counter/completion only; FOREIGN full snapshot/dispatch remains open. Native legal caller histories/BEFORE-domain derivations; DSU semantics, D1/D2 repair/caller, other failures, totality/physical/library/cost and both papers. D3 early guards remain separate from UF adopting-insertion rejection; general_restoration_proved=false.\n'

assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered three successfully compiled Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
