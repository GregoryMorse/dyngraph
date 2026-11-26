import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_caller_registration'
b=json.loads((f/'UF_CALLER_REGISTRATION_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert set(b['checked_predecessors_sha256'])=={'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}
prior=json.loads((f/'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json').read_text())
for k in prior:
 if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceUfRegistrationDomain','SourceUfCallerRegistration']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==5
assert len(b['prepared_registration_statements_ast_sha256'])==5
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn221: exact endpoint selection and actual UF registration loop

Exact claim and finite gap: prepared UF rejection capture occurs before endpoint registration. Both actual registrations must retain snapshot contents while changing native DFS rows, graphs, loops, forest and work. The prior single-registration forest restore result was progress; it did not yet compose a caller-selected registration loop.

sourceUfAddNode_registrationMemory now derives maintained DFS/successor storage, predecessor registry, lp object equality and every original owner through complete actual add_node. The make_set subproof handles actual membership branches, fresh item allocation and native value/parent/rank writes, then forest insertion. The DFS transition is reused for both successor and predecessor graph storage. Current storage, ownership and lp reads are derived after the actual first registration; they are not intermediate premises.

sourceUfNewlyAdded_membership and sourceUfNewlyAdded_noDuplicates bind original endpoint absence, x==y deduplication and endpoint order. SourceUfCallerRegistrationRun selects from the captured heap, matching the actual source order: capture; newly_added; had_succ; had_pred; for n in newly_added: add_node(n). Capture's existing-object frame protects the original graph reads. A versioned AST binding checks this exact five-statement subsequence and both original/prepared source hashes. Existing products are preserved. The had_succ/had_pred guard ASTs are bound here, but candidate edge withdrawal and graph cleanup are not yet proved.

sourceUfRegisterNodesRun_frames composes native complete add_node by list induction. Each head derives the next maintained storage/registry/owners and lp read, then applies the tail. It proves native snapshot payload and private-array frames, saved-memory preservation and original-owner preservation. sourceUfCaller_registrationProbeSavedMemory instantiates the actual selected loop after complete capture. It derives all captured payload values (native six DFS fields plus shallow row-reference maps, forest, parents, types, counts and DFS tuple), the exact 17-element outer tuple, the saved link list and each saved link row, and final maintained storage/registry. No desired AFTER or SourceOuterMemory input is used.

Acceptance met for this finite source composition. Exact Lean4.35.0-rc3: two changed targets pass with exact cache reuse. Domain target needed elaboration fixes only. Caller target first lacked aesop, then had Ne.symm in the equality branch of deduplication; explicit case splits resolve both. All failed/final logs and SHA, generators and exact checked source retained. Five roots/imports and source binding registered for trusted capture/controller audit. No full audit or whole-row promotion; resource/checker gates unchanged.

Exact domain/residual: ordinary BEFORE maintained DFS/successor storage and predecessor registry, loop roles admitted by MaintainedAuxiliaryRole and outside SnapshotPayloadRegion, self private token excluding graph roles, lp attribute typing/forest ownership, and complete original payload/item typing. Default-mode SourceAddNodeDfsRun retained. Fresh endpoint registration is an internal rejection-cleanup dependency; fixed-vertex edge-update paper scope is unchanged. This proves saved-data protection, not completion/termination of all calls, whole rejection rollback, external alias restoration or physical/cost correctness. UF original kernel rejection witness retained; correction prepared/unapplied. R01/D3/snapshot_binding remain partial. Actual DFS/sweep/rebuild probes, full helper order, candidate graph/fresh-key cleanup, direct/fallback/exception flow, D1/D2, repair/caller correctness and both papers remain open.

Next exact lemma/tactic: sourceUfCaller_registrationOperations_savedForest. Compose selected registration-loop payload/private-array/owner frames with actual UF operation dictionary/array frames, then existing shallow forest clear/update and saved-value restore. Derive exact original forest/order and every original item parent/rank, without intermediate saved-content assumptions; then extend the probe domain through actual DFS/sweep. Goal active; manual pauses only.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
 with (f/name).open('a') as out:out.write('\n\n'+review)
for src,dest in [('lnf-uf-registration-register.log','REGISTRATION.log.md'),('lnf-uf-registration-domain-1.log','FAILED_DOMAIN_ELABORATION.log.md'),('lnf-uf-caller-registration-1.log','FAILED_MEMBERSHIP_TACTIC.log.md'),('lnf-uf-caller-registration-2.log','FAILED_DEDUPLICATION_BRANCH.log.md')]:
 raw=(Path('/tmp')/src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-uf-registration-domain.py','fix-uf-registration-domain.py','make-uf-caller-registration.py','lnf-uf-registration-register.py','validate-uf-registration.py','uf-registration-ast-body.txt']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Five roots, exact endpoint selection/actual registration-loop protection, frozen source predecessors and evidence validated; whole scopes partial.')
