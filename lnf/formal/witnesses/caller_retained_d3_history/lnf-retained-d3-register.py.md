import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceCallerAcceptedNonAdoptingSnapshot','SourceCallerRetainedD3History']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==6
closed='sourceTreeParentRead_ownedTreeFrame transports actual native parent reads through tree frames. sourceCallerInsertionDfsRun_nonAdopting_existingObjects derives literal all-object preservation from the actual produced parent guard. sourceRedSeqInsertionProbeRun_nonAdopting_snapshotReads preserves original native snapshot through actual save/DFS/probe. sourceRedSeqInsertionRun_acceptedNonAdopting_snapshotReads composes fixed-vertex registration, graph insertion, actual probe and LNF apply. sourceRetainedD3Calls_snapshotGraphReads and sourceRetainedD3Calls_fromHierarchy induct through rejected insertions, accepted non-adopting insertions and retained non-tree deletions, deriving current graph/domain/snapshot/hierarchy.'
domain='General initially represented fixed semantic vertices/tree. Actual insertion non-adoption is the produced native parent read != source, not an unchanged-state premise. Full accepted insertion requires existing endpoint graph keys. Chronological accepted steps add the pair; rejection requires absent pair and retained incidence; deletion requires non-tree parent and surviving incidence. Ordinary BEFORE hierarchy and native snapshot/graph reads, injective labels and root1; fresh row addresses reconstructed. No desired AFTER reads or SourceOuterMemory input.'
residual='Whole R01/D3/snapshot_binding partial. Next sourceRetainedD3Calls_currentOuterReads: compose the general history with dfsSnapshotReads_restoredOuterMemory_graph, derive initial native storage from ordinary BEFORE caller/graph/all17 reads, and reconstruct all17 final reads at fresh row addresses with the current graph. Preserve initial Jungle correspondence; then review whole D3. Adopting/tree-deleting histories, D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.'
reader=(f/'source_caller_mixed_outer_binding.py').read_text()
reader=reader.replace('import source_caller_retained_mixed_history_binding as preceding','import source_caller_mixed_outer_binding as preceding')
reader=reader.replace("name = 'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json'","name = 'CALLER_MIXED_OUTER_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_MIXED_OUTER_SOURCE_BINDING.json'","path=FORMAL/'CALLER_RETAINED_D3_HISTORY_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_retained_d3_history_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_retained_d3_history_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_mixed_outer/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/caller_retained_d3_history';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-accepted-nonadopting-2.log','lnf-retained-d3-history-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed with exact cache reuse. Six theorem roots. Accepted non-adoption and chronological D3 history targets passed separately; no whole Configuration correctness asserted. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn218 accepted non-adopting insertion and chronological D3 histories: '+closed+' Exact domain: '+domain+' Acceptance met for actual accepted non-adopting insertion and chronological D3 histories. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Six roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn218: accepted non-adopting insertion and chronological D3 histories\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 accepted non-adopting insertions and chronological D3 histories','acceptance':'Derive original native snapshot and current graph/domain/hierarchy through actual rejected insertion, accepted non-adopting insertion and non-tree deletion histories','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':6,'closed_finite_clause':closed,'next_lemma':'sourceRetainedD3Calls_currentOuterReads','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn218; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for actual accepted non-adopting insertion and chronological D3 histories. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Six roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered accepted non-adopting insertion and chronological D3 histories; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
