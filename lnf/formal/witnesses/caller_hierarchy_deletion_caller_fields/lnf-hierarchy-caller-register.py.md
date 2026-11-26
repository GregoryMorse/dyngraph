import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,re,subprocess,hashlib,shutil
f=Path('lnf/formal')
modules=['SourceCallerHierarchyDeletionCallerFields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
closed='Three roots transport ordinary hierarchy memory through owned tree frames, compose joint caller/graph/tree/clock frames through both actual non-tree binder outcomes, and prove complete accepted non-tree caller deletion preserves hierarchy plus every tree/interval/reverse attribute and old owned subscript. Updated graph reads and exact removed-edge membership are derived; surviving incidence forces actual cleanup to skip.'
domain='Fixed semantic vertices, BEFORE joint caller memory/graph domain, aligned layout, HierarchyMemory and GraphInputReads; Configuration parent correspondence, edge inclusion and rootedness, semantic non-tree edge, actual returned-true deletion execution. No SourceOuterMemory, clock representation, desired AFTER state/read or assumed cleanup outcome. Ordinary BEFORE semantic representation remains required, not produced for every legal history.'
residual='Next sourceRedSeqNonTreeDeletionHistory_hierarchyFields: induct actual non-tree deletion calls from ONE initial hierarchy, transporting its derived frame instead of requiring native hierarchy reads at every step; derive current graph reads/exact chronological edge removals. Pure per-step rooted Configurations and common parent correspondence remain explicit until D1/D2 validity is available. Review whole D3 against actual non-adoption and non-tree wording; snapshot_binding remains next. R01 initial/legal mixed-history witness production, D1/D2/accepted repair/caller/totality/native/physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both-paper gates remain open.'
reader=(f/'source_caller_hierarchy_parent_entry_binding.py').read_text()
reader=reader.replace('import source_caller_seeded_history_reads_binding as preceding','import source_caller_hierarchy_parent_entry_binding as preceding')
reader=reader.replace("name = 'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'", "name = 'CALLER_HIERARCHY_PARENT_ENTRY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_HIERARCHY_PARENT_ENTRY_SOURCE_BINDING.json'", "path=FORMAL/'CALLER_HIERARCHY_DELETION_CALLER_FIELDS_SOURCE_BINDING.json'")
reader=re.sub(r"    modules = .*\n", "    modules = "+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
reader=reader.replace('Versioned binding for hierarchy-derived native deletion entry and non-tree fields.', 'Versioned binding for complete actual non-tree deletion caller fields and graph reads.')
reader=reader.replace('Hierarchy parent entry binding changed','Hierarchy deletion caller fields binding changed').replace('Caller hierarchy parent entry source binding passed','Caller hierarchy deletion caller fields source binding passed')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
 reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_caller_hierarchy_deletion_caller_fields_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_hierarchy_deletion_caller_fields_binding.py'),'--write'],check=True)
currentResult=json.loads(Path('.lnf-grind/result.json').read_text())
result=currentResult if currentResult.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/caller_hierarchy_parent_entry/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=result['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
audited=json.loads(raw);rows={r['id']:[r['status'],len(r['proof_roots'])] for r in audited['claims']};del raw,audited
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:dfs_d3')
a=f/'witnesses/caller_hierarchy_deletion_caller_fields';a.mkdir(parents=True,exist_ok=True)
for name,data in [('CONTROLLER_AUDIT_BOUNDARY.json',result),('CURRENT_CONTROLLER_RESULT.json',currentResult)]: (a/name).write_text(json.dumps(data,indent=2)+'\n')
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
for attempt in range(1,4):
 p=Path('/tmp')/f'lnf-hierarchy-caller-{attempt}.log';raw=p.read_bytes();(a/(p.name+'.md')).write_bytes(raw);(a/(p.name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+p.name+'.md\n')
(a/'FOCUSED_RESULTS.json').write_text(json.dumps({'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.SourceCallerHierarchyDeletionCallerFields'],'compiled_modules':modules,'attempts_per_target':[3],'compiled_per_pass':[1],'exact_cache_hits_per_pass':[int(re.search(r'(\d+) exact cache hits',Path('/tmp/lnf-hierarchy-caller-3.log').read_text()).group(1))],'prior_errors':'Reserved identifier and state placeholder corrected, then explicit existing graph-frame import added; no premise weakening. All attempts retained.','whole_scopes_closed':False},indent=2)+'\n')
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
 old=path.read_text().splitlines();new=[line for line in lines if line not in old]
 if new:
  with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='2026-10-17 complete non-tree caller field preservation: '+closed+' Exact domain: '+domain+' Acceptance met for complete accepted non-tree caller field preservation and exact graph update without AFTER oracle. Focused Lean4.35.0-rc3 passed: one changed module; exact cache count retained in focused results, after elaboration/import corrections; all three attempt logs/SHA retained. Three roots/versioned binding registered WIP for trusted capture/controller audit; no whole-scope promotion. Residual: '+residual
row['remaining']+='\n\n'+review

def dump(path,data):
 with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for path in [f/'DFS_D3_REVIEW.md',f/'UF_D3_CLOSURE_PATH.md']:
 with path.open('a') as out:out.write('\n\n## R01 turn191: complete non-tree caller field preservation\n'+review+'\n')
with (f/'ROOT_LIST_LABELS_REVIEW.md').open('a') as out:
 out.write('\n\n## R01 turn191: complete non-tree caller field preservation\n'+review+'\nComplete actual non-tree deletion now preserves ordinary hierarchy and all original tree/clock fields at the same labels/layout; actual cleanup identity and new graph contents are derived. BEFORE hierarchy/Configuration production across all legal mixed histories remains separate. No offline/live DFS equivalence or unchanged AFTER state is assumed. Whole D3 field-preservation roots now cover explicit represented entries; production of those entries through every in-scope legal history is still required.\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for field in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[field]=cp[field]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
 status,count=rows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:dfs_d3','scope':'R01 complete non-tree deletion caller field and current graph scope','acceptance':'Derive complete accepted non-tree deletion field preservation, skipped cleanup and current graph reads from ordinary BEFORE hierarchy without SourceOuterMemory or AFTER premises','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:dfs_d3','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':len(roots),'closed_finite_clause':closed,'next_lemma':'sourceRedSeqNonTreeDeletionHistory_hierarchyFields','audited_rows_unchanged':True}
dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn191; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for complete non-tree caller field preservation without AFTER oracle. Focused Lean4.35.0-rc3 passed: one changed module; exact cache count retained in focused results. Three attempt logs/SHA retained. Three roots/versioned binding registered for trusted capture/controller audit; no whole-scope promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split())
(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered three complete non-tree caller field/graph roots; Goal remains active.')
print('Controller boundary', cp['commit'][:12], cp['sources'], cp['audited_roots'])
