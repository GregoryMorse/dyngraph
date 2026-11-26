import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfRestoreGraphFrames']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==1
closed='sourceUfInsertionRestore_graphDictionaryFrame proves that a graph dictionary is unchanged through the COMPLETE actual prepared restore helper. Actual outer unpack binds the DFS/loop receivers; actual tree.succ and lp.djs_forest reads are bound through prefix, row, interleave and reverse writes. Native typing protects against arrays/attributes; entry ownership separates graph role5 from dictionary targets and forest72.'
domain='Normal SourceUfInsertionRestoreRun; BEFORE graph dictionary typing/role5, saved outer tuple, tree registry, succ and djs_forest reads, forest72 ownership, and non-graph ownership at children/intervals/reverse/parents/types. No desired AFTER read/content/storage/frame or SourceOuterMemory. Helper-entry premises still require original caller/history derivation. Fixed-vertex edge-update scope; correction prepared/unapplied.'
residual='R01/D3/snapshot_binding partial; recursive source binding pending preserved 256MiB failure. Next sourceUfReject_restoreHelper_graphFrame: derive helper-entry tuple, tree registry, succ/djs_forest reads and non-graph target ownership from original capture/registration/DFS/dry/cleanup; compose graphDictionaryFrame with setFrame/owners and pairedGraphRollback. Actual preamble flags/self.succ/self.pred, reject dispatch/cleanup/helper/counter/return chronology, original forest coverage/DSU role71 and chronological Jungle/graph/read/self/operand/semantic-node layout remain open. Full rejection/fallback/rebuild, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Prior proofs/witness retained; correction prepared/unapplied.'
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_restore_set_frames/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_restore_graph_frames';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-helper-graph-frames-3.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Pinned focused Lean build passed: one public root. Failed Lean attempt retained. Recursive source-binding validation remains pending the PRIOR unchanged 256MiB failures under witnesses/uf_reject_guards; not rerun this turn. No source/checker/guard/cap changed, no whole claim advanced.','whole_scopes_closed':False,'recursive_source_binding_validation':'pending_resource_failure'})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn245 complete restore-helper graph dictionary frame: '+closed+' Exact domain: '+domain+' Lean acceptance met for complete helper graph dictionary preservation. Recursive binding check pending resource failure; original-to-helper domain derivation and chronological caller/rejection composition remain open. One changed target passed under Lean4.35.0-rc3, all logs/SHA retained. One Lean root registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn245: complete restore-helper graph dictionary frame\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Derive helper-entry domain from original caller/capture phases; compose graph dictionary, set and owner frames with paired rollback','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_lean_pass_recursive_binding_pending_controller_capture','registered_new_roots':1,'closed_finite_clause':closed,'next_lemma':'sourceUfReject_restoreHelper_graphFrame','recursive_binding_validation':'pending_256MiB_resource_failure','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn245; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nLean acceptance met for complete helper graph dictionary preservation. Recursive binding check pending resource failure; original-to-helper domain derivation and chronological caller/rejection composition remain open. Lean4.35.0-rc3 passed: one changed module, all logs/SHA and exact cache counts retained. One Lean root registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered one focused-pass Lean roots; recursive binding pending resource failure. Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
