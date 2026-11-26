import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,re,subprocess,hashlib,shutil
f=Path('lnf/formal')
modules=['SourceCallerHierarchyParentEntry','SourceCallerHierarchyNonTreeFields','SourceCallerHierarchyDeletionBinderFields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==6
closed='Six roots derive native deletion parent fields/integer reads/non-tree guards from ordinary BEFORE hierarchy correspondence, convert actual mixed hierarchy histories to source semantic domains, and compose seeded graph/first-five current reads. Actual non-tree preparation skips capture, and actual whole DFS deletion preserves every original object and all owned tree/clock payloads using only BEFORE hierarchy memory and liveness. Both actual binder outcomes also preserve all tree/clock payloads, deriving skipped snapshot restoration and composing the actual LNF callback region frame.'
domain='Fixed-vertex root1 constructor/registration/seed and actual mixed calls, with explicit per-deletion BEFORE HierarchyMemory and semantic parent correspondence. Early-return field preservation is generic in labels and needs only StorageLive plus HierarchyMemory/non-tree parent, not graph/clock memory or SourceOuterMemory. No desired AFTER premise. Production of live hierarchies and Configurations is unproved.'
residual='Next sourceRedSeqDeletionRun_hierarchyNonTree_fields: transport ordinary hierarchy through actual paired graph removal using the non-set frame, compose the new actual binder field frame with semantic surviving incidence to derive skipped cleanup, and conclude all tree/interval/reverse fields unchanged for the complete accepted non-tree deletion. Do not require SourceOuterMemory or AFTER cleanup/read premises. Remaining R01 needs producing common-label live Configuration/HierarchyMemory witnesses through legal mixed calls, not only conditional domain conversion. Whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native/physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both-paper gates remain open.'
reader=(f/'source_caller_seeded_history_reads_binding.py').read_text()
reader=reader.replace('import source_caller_rebuild_tuple_separation_binding as preceding','import source_caller_seeded_history_reads_binding as preceding')
reader=reader.replace("name = 'CALLER_REBUILD_TUPLE_SEPARATION_SOURCE_BINDING.json'", "name = 'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'", "path=FORMAL/'CALLER_HIERARCHY_PARENT_ENTRY_SOURCE_BINDING.json'")
reader=re.sub(r"    modules = .*\n", "    modules = "+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
reader=reader.replace('Versioned source binding for seeded fixed-vertex caller graph and first-five row reads.', 'Versioned binding for hierarchy-derived native deletion entry and non-tree fields.')
reader=reader.replace('Rebuild interval ancestry binding changed','Hierarchy parent entry binding changed').replace('Caller accepted next deletion source binding passed','Caller hierarchy parent entry source binding passed')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
 reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_hierarchy_parent_entry_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_hierarchy_parent_entry_binding.py'),'--write'],check=True)
currentResult=json.loads(Path('.lnf-grind/result.json').read_text())
result=currentResult if currentResult.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_seeded_history_reads/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=result['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
audited=json.loads(raw);rows={r['id']:[r['status'],len(r['proof_roots'])] for r in audited['claims']};del raw,audited
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3')
a=f/'witnesses/caller_hierarchy_parent_entry';a.mkdir(parents=True,exist_ok=True)
for name,data in [('CONTROLLER_AUDIT_BOUNDARY.json',result),('CURRENT_CONTROLLER_RESULT.json',currentResult)]: (a/name).write_text(json.dumps(data,indent=2)+'\n')
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
for logfile in ['lnf-hierarchy-entry-1.log','lnf-hierarchy-fields-1.log','lnf-hierarchy-binder-1.log']:
 p=Path('/tmp')/logfile;raw=p.read_bytes();(a/(p.name+'.md')).write_bytes(raw);(a/(p.name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+p.name+'.md\n')
(a/'FOCUSED_RESULTS.json').write_text(json.dumps({'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'compiled_modules':modules,'attempts_per_target':[1,1,1],'compiled_per_pass':[1,1,1],'exact_cache_hits_per_pass':[int(re.search(r'(\d+) exact cache hits',Path('/tmp',n).read_text()).group(1)) for n in ['lnf-hierarchy-entry-1.log','lnf-hierarchy-fields-1.log','lnf-hierarchy-binder-1.log']],'prior_errors':'First changed-target build passed; no premise weakening.','whole_scopes_closed':False},indent=2)+'\n')
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
 old=path.read_text().splitlines();new=[line for line in lines if line not in old]
 if new:
  with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='2026-10-17 hierarchy-derived deletion entry and non-tree fields: '+closed+' Exact domain: '+domain+' Acceptance met for hierarchy-derived native deletion entry and non-tree field preservation without AFTER oracle. Focused Lean4.35.0-rc3 passed: three changed modules; exact cache counts retained in focused results, on the first attempt; all three build logs/SHA retained. Six roots/versioned binding registered WIP for trusted capture/controller audit; no whole-scope promotion. Residual: '+residual
row['remaining']+='\n\n'+review

def dump(path,data):
 with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for path in [f/'DFS_D3_REVIEW.md',f/'UF_D3_CLOSURE_PATH.md']:
 with path.open('a') as out:out.write('\n\n## R01 turn190: hierarchy-derived deletion entry and non-tree fields\n'+review+'\n')
with (f/'ROOT_LIST_LABELS_REVIEW.md').open('a') as out:
 out.write('\n\n## R01 turn190: hierarchy-derived deletion entry and non-tree fields\n'+review+'\nNative deletion parent guards are derived from ordinary BEFORE HierarchyMemory and semantic parent correspondence at the fixed live layout; current graph/row reads follow through actual represented histories. Non-tree DFS field preservation needs no graph/clock representation. Producing these BEFORE semantic witnesses for every legal history remains separate; no offline/live DFS equivalence is assumed. Whole D3 field-preservation roots now cover explicit represented entries; production of those entries through every in-scope legal history is still required.\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for field in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[field]=cp[field]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
 status,count=rows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 hierarchy-derived deletion entry and whole non-tree DFS fields','acceptance':'Derive native parent guards, then actual non-tree preparation/DFS frames from BEFORE hierarchy representation without SourceOuterMemory or AFTER premises','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':len(roots),'closed_finite_clause':closed,'next_lemma':'sourceRedSeqDeletionRun_hierarchyNonTree_fields','audited_rows_unchanged':True}
dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn190; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for hierarchy-derived deletion entry and non-tree fields without AFTER oracle. Focused Lean4.35.0-rc3 passed: three changed modules; exact cache counts retained in focused results. Three passing build logs/SHA retained. Six roots/versioned binding registered for trusted capture/controller audit; no whole-scope promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split())
(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered six hierarchy-derived deletion entry/non-tree roots; Goal remains active.')
print('Controller boundary', cp['commit'][:12], cp['sources'], cp['audited_roots'])
