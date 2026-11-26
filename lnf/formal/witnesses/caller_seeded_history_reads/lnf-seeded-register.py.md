import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,re,subprocess,hashlib,shutil
f=Path('lnf/formal')
modules=['SourceCallerSeededHistoryReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='Two roots derive key coverage and non-set heap frames through actual paired seed additions, then compose constructor/registration/seed graph reads with actual mixed semantic caller histories to derive chronological graph contents and current first-five field/row reads at the live caller layout.'
domain='Actual root1 constructor, registration covering fixed injective vertex labels, paired seed graph additions and actual finite mixed caller executions. Semantic BEFORE Configurations, edge/root correspondence and deletion parent guards remain explicit per call. No SourceOuterMemory or desired AFTER premise; seed graph stages do not establish live DFS Jungle correctness.'
residual='Next sourceRedSeqSeededHistory_semanticParentEntry: derive the deletion parent-field/key binding from current constructor/history row reads and an explicit live Configuration correspondence; identify the exact remaining semantic parent correspondence clause rather than assume AFTER reads. Remaining R01 requires producing common-label live Configuration/Jungle entry witnesses across legal mixed calls and all seventeen reads; offline rebuilt Jungle is not the live caller state. Whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native/physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both-paper gates remain open.'
reader=(f/'source_caller_rebuild_tuple_separation_binding.py').read_text()
reader=reader.replace('import source_caller_deletion_nontree_fields_binding as preceding','import source_caller_rebuild_tuple_separation_binding as preceding')
reader=reader.replace("name = 'CALLER_DELETION_NONTREE_FIELDS_SOURCE_BINDING.json'", "name = 'CALLER_REBUILD_TUPLE_SEPARATION_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_REBUILD_TUPLE_SEPARATION_SOURCE_BINDING.json'", "path=FORMAL/'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'")
reader=re.sub(r"    modules = .*\n", "    modules = "+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
reader=reader.replace('Versioned binding distinguishing the offline rebuilt DFS tuple from the live caller tuple.', 'Versioned source binding for seeded fixed-vertex caller graph and first-five row reads.')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
 reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_seeded_history_reads_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_seeded_history_reads_binding.py'),'--write'],check=True)
currentResult=json.loads(Path('.lnf-grind/result.json').read_text())
result=currentResult if currentResult.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_rebuild_tuple_separation/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=result['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
audited=json.loads(raw);rows={r['id']:[r['status'],len(r['proof_roots'])] for r in audited['claims']};del raw,audited
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3')
a=f/'witnesses/caller_seeded_history_reads';a.mkdir(parents=True,exist_ok=True)
for name,data in [('CONTROLLER_AUDIT_BOUNDARY.json',result),('CURRENT_CONTROLLER_RESULT.json',currentResult)]: (a/name).write_text(json.dumps(data,indent=2)+'\n')
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
for attempt in range(1,2):
 p=Path('/tmp')/f'lnf-seeded-history-{attempt}.log';raw=p.read_bytes();(a/(p.name+'.md')).write_bytes(raw);(a/(p.name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+p.name+'.md\n')
(a/'FOCUSED_RESULTS.json').write_text(json.dumps({'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.SourceCallerSeededHistoryReads'],'compiled_modules':modules,'attempts_per_target':[1],'compiled_per_pass':[1],'exact_cache_hits_per_pass':[404],'prior_errors':'First changed-target build passed; no premise weakening.','whole_scopes_closed':False},indent=2)+'\n')
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
 old=path.read_text().splitlines();new=[line for line in lines if line not in old]
 if new:
  with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='2026-10-17 seeded graph and mixed-history first-five reads: '+closed+' Exact domain: '+domain+' Acceptance met for derived seeded graph and first-five mixed-history reads without AFTER oracle. Focused Lean4.35.0-rc3 passed: one changed module/404 exact cache hits, on the first attempt; build log/SHA retained. Two roots/versioned binding registered WIP for trusted capture/controller audit; no whole-scope promotion. Residual: '+residual
row['remaining']+='\n\n'+review

def dump(path,data):
 with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for path in [f/'DFS_D3_REVIEW.md',f/'UF_D3_CLOSURE_PATH.md']:
 with path.open('a') as out:out.write('\n\n## R01 turn189: seeded graph and mixed-history first-five reads\n'+review+'\n')
with (f/'ROOT_LIST_LABELS_REVIEW.md').open('a') as out:
 out.write('\n\n## R01 turn189: seeded graph and mixed-history first-five reads\n'+review+'\nSemantic labels stay fixed from actual registration and seed graph stages through the mixed caller trace. This derives native graph reads and first-five row reads, while Configuration and deletion parent guards remain explicit inputs. No offline/live DFS equivalence is assumed. Whole D3 field-preservation roots now cover explicit represented entries; production of those entries through every in-scope legal history is still required.\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for field in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[field]=cp[field]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
 status,count=rows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 seeded graph and mixed caller row-read domain','acceptance':'Derive actual seeded graph reads and first-five live caller reads without AFTER premises','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':len(roots),'closed_finite_clause':closed,'next_lemma':'sourceRedSeqSeededHistory_semanticParentEntry','audited_rows_unchanged':True}
dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn189; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for seeded graph and mixed-history first-five reads without AFTER oracle. Focused Lean4.35.0-rc3 passed: one changed module/404 exact cache hits. One passing build log/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit; no whole-scope promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split())
(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered two seeded graph and mixed-history read roots; Goal remains active.')
print('Controller boundary', cp['commit'][:12], cp['sources'], cp['audited_roots'])
