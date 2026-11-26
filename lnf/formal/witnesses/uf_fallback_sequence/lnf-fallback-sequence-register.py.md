import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfFallbackRestoreSequence', 'SourceUfFallbackHelperSequence', 'SourceUfFallbackSequenceMemory']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==4
closed='sourceUfFallbackReject_restoreRows_sequence derives exact original reverse dictionary restoration and preservation of both original child/interval dictionaries and every referenced original array through native reverse restore. sourceUfFallbackReject_restoreHelper_sequence binds these restored observations to the actual full-helper tuple decoding and original receiver. sourceUfFallbackReject_restoreRows_entryMemory derives original tree registry, saved memory, all captured owners and private-storage frame at the reverse endpoint. sourceUfFallbackReject_restoreDfs_forestInputs composes that native frame with prior saved inputs to derive forest values, links list, every link row, outer tuple and outer saved-memory domain for the forest/link suffix.'
domain='Fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership and exclusions, lp native type/private71 ownership, forest72, native payload reads/item typing; actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/helper prefix, row/interleave and reverse blocks. No desired AFTER reads, frames, owners or contents; no SourceOuterMemory or unchanged after-state. Native selections and runtime dictionary type are derived. Endpoint follows reverse restoration and precedes forest/link/loop suffix.'
residual='R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreDfs_forestReceiver: derive original lp receiver at actual forest entry, compose native forest/link restoration and loop suffix, preserving original DFS observations and UF item parent/rank, then reject counter/return. Full helper final observations, dispatch/catch, chronological membership flags/caller histories, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers remain open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_fallback_interval_rows/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_fallback_sequence';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-fallback-sequence-1.log','lnf-fallback-helper-sequence-1.log','lnf-fallback-sequence-memory-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Three modules passed under Lean4.35.0-rc3. Four roots restore original reverse and preserve original child/interval dictionaries and arrays through actual full-helper reverse endpoint; derive native entry memory and forest inputs. Forest/link/loop suffix remains open. No source/checker/resource changes or whole row promotion; recursive source gate remains pending preserved256MiB failure.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn292 actual fallback reverse endpoint and forest inputs: '+closed+' Exact domain: '+domain+' Acceptance met for original reverse and preserved original child/interval dictionaries and arrays at actual full-helper reverse endpoint, with native forest-entry memory and saved inputs derived; forest/link/loop suffix remains open. Full restore/catch/caller composition remains open; recursive binding pending resource failure. Changed target passed; existing helper results reused under Lean4.35.0-rc3, all logs/SHA retained. Four Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']=row['remaining'].replace('SourceUfSweepSeedDsuPrivateMemoryRun','SourceUfSweepSeedDsuPrefixRun')+'\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn292: actual fallback reverse endpoint and forest inputs\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Derive actual original lp forest receiver and compose forest/link/loop suffix preserving restored DFS and original UF item links','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':4,'closed_finite_clause':closed,'next_lemma':'sourceUfFallbackReject_restoreDfs_forestReceiver','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-22\n\nGoal active/incomplete; R01 turn292; manual pauses only; reducible first. D3/snapshot_binding partial; correction prepared/unapplied; UF witness retained.\n\nClosed: sourceUfFallbackReject_restoreRows_sequence restores the exact original reverse dictionary and preserves both original child/interval dictionaries and every referenced original array through native reverse restoration. sourceUfFallbackReject_restoreHelper_sequence binds these observations to actual full-helper tuple/receiver evaluation. sourceUfFallbackReject_restoreRows_entryMemory derives tree registry, saved memory, all captured owners and private-storage frame at the reverse endpoint. sourceUfFallbackReject_restoreDfs_forestInputs derives forest values, links list, every saved link row, outer tuple and outer saved-memory domain for the subsequent forest/link suffix.\n\nExact domain: ordinary original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership, forest72, payload reads/item typing; actual caller/fallback/cleanup/helper prefix/row/interleave/reverse runs. Fixed registered vertices; arbitrary cleanup membership flags. No desired AFTER frame/read/owner/content, SourceOuterMemory or unchanged-state premise. Native row selections and runtime reverse dictionary type are derived. Endpoint remains intermediate.\n\nAcceptance met for exact reverse restoration, preserved child/interval rows and native forest-entry saved inputs. Four roots registered; focused pinned Lean logs/cache counts and finite binding retained in witnesses/uf_fallback_sequence. Recursive source gate pending preserved256MiB failure; whole statuses unchanged.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots; queue refreshed from matching audited ledger. Batch awaits trusted capture/controller audit.\n\nNext exact lemma/tactic: sourceUfFallbackReject_restoreDfs_forestReceiver — derive the original lp receiver from actual helper/captured tuple and native attribute frames; compose forest/link then loop suffix preserving restored DFS dictionaries/arrays and original UF item parent/rank, then counter/return.\n\nResidual: full helper final observations, dispatch/catch, chronological original membership flags/caller histories, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. general_restoration_proved=false.\n'

assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered four focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
