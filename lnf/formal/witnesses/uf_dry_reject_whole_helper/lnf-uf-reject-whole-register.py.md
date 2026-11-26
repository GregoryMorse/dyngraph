import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfDryRejectWholeHelper']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==1
closed='One complete helper root now derives the three restored self DFS references, original loop parent/type/count dictionaries or array and scheduler values/references, all six DFS observations, original forest dictionary and lp reference, and every original forest item parent/rank at the FINAL helper state after actual rejection graph cleanup. Forest/link and loop suffix preservation is composed; tuple/child/lp/forest receivers and child/interval row selections/key coverage are derived.'
domain='Prepared unapplied correction; fixed-vertex scope with empty newly_added loop, finite normal native runs and independent recorded cleanup booleans. Ordinary original maintained graph/DFS storage, loop/self roles and exclusions, lp attributes/role71 distinct from self, forest role72, native payload/item typing and complete original forest keys. Actual capture, registration, paired graph add, incremental DFS, dry call, cleanup and complete helper run. No supplied row selection/key coverage, desired AFTER reads/storage/contents, unchanged dry state, or SourceOuterMemory. Normal helper restoration is proved; concrete reject dispatch/guards and execution totality are not.'
residual='R01/D3/snapshot_binding partial. Next sourceUfReject_fixedVertex_guardBinding: derive newly_added=[] and recorded had_succ/had_pred from the actual preamble under original fixed-vertex endpoint membership, and connect literal reject cleanup/helper/counter/return order without assuming restored graph values. Reuse sourceUfDryReject_restoreHelper_observations for the helper. Original forest key coverage must be bound to legal history; chronological DSU role71/entry and Jungle/graph/read/self/operand/semantic-node layout remain open. Full rejection/fallback/rebuild branches, graph-value rollback, counter/return/raise, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Witness/prior proofs retained; correction prepared/unapplied.'
reader=(f/'source_uf_dry_reject_sequence_binding.py').read_text()
reader=reader.replace('import source_uf_dry_reject_rows_binding as preceding','import source_uf_dry_reject_sequence_binding as preceding')
reader=reader.replace("name = 'UF_DRY_REJECT_ROWS_SOURCE_BINDING.json'","name = 'UF_DRY_REJECT_SEQUENCE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_REJECT_SEQUENCE_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_uf_dry_reject_whole_helper_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_reject_whole_helper_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_dry_reject_sequence/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_dry_reject_whole_helper';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-reject-whole-helper-2.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'One changed target passed after explicit cleanup attribute references were supplied; failed log retained. One complete normal helper root after actual cleanup; concrete reject caller/graph/guard and totality remain partial. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn240 complete UF helper observations after actual reject cleanup: '+closed+' Exact domain: '+domain+' Acceptance met for complete normal helper restoration after actual cleanup, including forest/link and loop suffixes; concrete rejection branch and whole claims remain open. One changed target passed under Lean4.35.0-rc3, all logs/SHA retained. One root/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn240: complete UF helper observations after actual reject cleanup\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Bind actual fixed-vertex preamble guards and rejection graph/helper/counter/return order','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':1,'closed_finite_clause':closed,'next_lemma':'sourceUfReject_fixedVertex_guardBinding','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn240; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for complete normal helper restoration after actual cleanup, including forest/link and loop suffixes; concrete rejection branch and whole claims remain open. Lean4.35.0-rc3 passed: one changed module, all logs/SHA and exact cache counts retained. One root/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered complete UF helper observations after actual reject cleanup; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
