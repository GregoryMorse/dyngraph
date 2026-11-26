import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,shutil,subprocess
f=Path('lnf/formal'); modules=['SourceUfDryRejectSequence','SourceUfDryRejectHelperSegment']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
closed='Two roots restore all six DFS observation clauses through actual reject cleanup, prefix, child block, pred/root/enabled-level interleave, interval and reverse restores, with row selections and key coverage derived. The complete actual helper now yields this DFS segment and its actual forest/loop suffix runs; tuple locals and the post-slice child receiver are derived from capture and actual history.'
domain='Prepared unapplied correction, fixed-vertex scope with empty newly_added loop, finite normal native runs and independent recorded guard booleans. Original maintained graph/DFS storage, loop/self roles and exclusions, lp attributes distinct from self, forest role72, native payload/item typing and actual capture/registration/edge/DFS/dry-call/cleanup. The interval root takes actual selected restore phases with original child receiver; the helper-segment root derives that receiver and tuple locals from the complete helper run and original lp role71. No supplied row selection/key coverage, AFTER storage/content certificate, desired reads, unchanged probe or SourceOuterMemory.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryReject_restoreForest_dfsFields: use the helper-segment actual forest run, derived row-state ownership and protected saved forest/link contents to carry six DFS fields through forest restoration; then compose loop suffix and sourceUfDryReject_restoreHelper_observations. Original forest key coverage, recorded guards/original membership, fixed-vertex newly_added emptiness and rejection counter/return remain open. Chronological DSU role71/entry, Jungle/graph/read/self/operand/semantic-node layout, fallback/rebuild/all rejection branches, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Witness/proofs retained; correction prepared/unapplied.'
reader=(f/'source_uf_dry_reject_rows_binding.py').read_text()
reader=reader.replace('import source_uf_reject_cleanup_binding as preceding','import source_uf_dry_reject_rows_binding as preceding')
reader=reader.replace("name = 'UF_REJECT_CLEANUP_SOURCE_BINDING.json'","name = 'UF_DRY_REJECT_ROWS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_REJECT_ROWS_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_REJECT_SEQUENCE_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\n','ROOTS = '+repr(roots)+'\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\n",'        '+repr(key)+': '+repr(value)+',\n',reader,count=1)
(f/'source_uf_dry_reject_sequence_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_reject_sequence_binding.py'),'--write'],check=True)
observed=json.loads(Path('.lnf-grind/result.json').read_text())
boundary=observed if observed.get('checkpoint',{}).get('verified') else json.loads((f/'witnesses/uf_dry_reject_rows/CONTROLLER_AUDIT_BOUNDARY.json').read_text())
cp=boundary['checkpoint'];assert cp['verified']
raw=subprocess.check_output(['git','show',cp['commit']+':lnf/formal/claims.json']);assert hashlib.sha256(raw).hexdigest()==cp['claims_sha256']
auditedRows={r['id']:(r['status'],len(r['proof_roots'])) for r in json.loads(raw)['claims']};del raw
a=f/'witnesses/uf_dry_reject_sequence';a.mkdir(parents=True,exist_ok=True)
def dump(path,data):
    with path.open('w') as out:json.dump(data,out,indent=2);out.write('\n')
dump(a/'CONTROLLER_AUDIT_BOUNDARY.json',boundary);dump(a/'CURRENT_CONTROLLER_RESULT.json',observed)
shutil.copyfile(f/'PROGRESS.md',a/'PROGRESS_PRIOR.md')
logs=[]
for name in ['lnf-uf-reject-sequence-1.log','lnf-uf-reject-helper-segment-1.log']:
    match=re.search(r'Build: (\d+) compiled, (\d+) exact cache hits\.',(Path('/tmp')/name).read_text());assert match,name
    logs.append((name,int(match[1]),int(match[2])))
for name,compiled,hits in logs:
    raw=(Path('/tmp')/name).read_bytes();assert f'Build: {compiled} compiled, {hits} exact cache hits.' in raw.decode()
    (a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
dump(a/'FOCUSED_RESULTS.json',{'toolchain':cp['toolchain'],'passed_targets':['LNF.Reducible.'+m for m in modules],'focused_builds':[{'log':n,'compiled':c,'exact_cache_hits':h} for n,c,h in logs],'notes':'Two changed modules passed once each with exact cache reuse. Two theorem roots; six DFS observations after interval/reverse restoration and literal helper tuple/child binding; forest/loop suffix and whole rejection remain partial. No guard/limit changes.','whole_scopes_closed':False})
for path,lines in [(f/'LNF.lean',['import LNF.Reducible.'+m for m in modules]),(f/'LNF/Audit.lean',['#print axioms '+r for r in roots])]:
    old=path.read_text().splitlines();new=[line for line in lines if line not in old]
    if new:
        with path.open('a') as out:out.write('\n'+'\n'.join(new)+'\n')
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
review='R01 turn239 actual UF interval/reverse restoration and literal helper segment after reject cleanup: '+closed+' Exact domain: '+domain+' Acceptance met for all six DFS observations at the reverse-state boundary and actual literal helper phase/receiver binding; forest/loop suffix and whole rejection remain open. Two changed targets passed under Lean4.35.0-rc3, all logs/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit, no whole claim promotion. Residual: '+residual
row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n## R01 turn239: UF interval/reverse restoration and literal helper segment after reject cleanup\n'+review+'\n')
queue=json.loads((f/'CLOSURE_QUEUE.json').read_text())
for key in ['checkpoint','commit','toolchain','counts','paper_fully_verified','claims_sha256']:queue[key]=cp[key]
queue['audited_at_utc']=cp['checked_at_utc'];queue['audited_sources']=cp['sources'];queue['audited_roots']=cp['audited_roots']
for r in queue['rows']:
    status,count=auditedRows[r['id']];r['status_at_generation']=status;r['complete_at_generation']=status=='verified';r['proof_root_count_at_generation']=count
queue['immediate_finite_target']={'claim_id':'red:inline:snapshot_binding','scope':'R01 UF dry-run/restore composition','acceptance':'Carry restored DFS fields and saved inputs through actual forest and loop suffixes; compose complete helper','residual':residual}
queue['wip_batch']={'claim_id':'red:inline:snapshot_binding','status':'focused_pass_controller_capture_audit_pending','registered_new_roots':2,'closed_finite_clause':closed,'next_lemma':'sourceUfDryReject_restoreForest_dfsFields','audited_rows_unchanged':True};dump(f/'CLOSURE_QUEUE.json',queue)
progress='# Current proof state — 2026-10-17\n\nGoal active/incomplete; R01 turn239; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.\n\nClosed: '+closed+'\n\nExact domain: '+domain+'\n\nAcceptance met for all six DFS observations at the reverse-state boundary and actual literal helper phase/receiver binding; forest/loop suffix and whole rejection remain open. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Two roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.\n\nController boundary '+cp['commit'][:12]+' verified '+str(cp['sources'])+' sources/'+str(cp['audited_roots'])+' roots. Queue refreshed from its hash-matching audited ledger.\n\nResidual and exact next lemma/tactic: '+residual+'\n'
assert len(progress.split())<400,len(progress.split());(f/'PROGRESS.md').write_text(progress)
subprocess.run(['python3',str(f/'server_grind/rounds.py'),'record','R01','--closed',closed,'--remaining',residual],check=True)
print('Registered actual UF interval/reverse restoration and literal helper segment after reject cleanup; Goal active.')
print('Controller boundary',cp['commit'][:12],cp['sources'],cp['audited_roots'])
