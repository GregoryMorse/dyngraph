import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_registration_operations_restore'
b=json.loads((f/'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert set(b['checked_predecessors_sha256'])=={'UF_CALLER_REGISTRATION_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}
prior=json.loads((f/'UF_CALLER_REGISTRATION_SOURCE_BINDING.json').read_text())
for k in prior:
 if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceUfCallerRegistrationRestore']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==2
assert len(b['prepared_registration_statements_ast_sha256'])==5
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn222: selected registration, actual UF operations and forest/link restoration

Previous turn was progress: five checked roots closed actual endpoint selection and registration-loop saved-content protection, with current storage/owners derived after every registration head. This turn completes the named composition gap sourceUfCaller_registrationOperations_savedForest.

Exact claim/acceptance: after original capture, the selected complete endpoint registration loop and actual finite UF find/ordered-union operations, actual forest clear/update and saved-value restore must recover the exact original forest dictionary with native key order, and original parent/rank of every originally referenced item. The proof derives protected saved forest/list/row contents from sourceUfCaller_registrationProbeSavedMemory, transports dictionary/array data through actual UF operations, derives source/target separation from capture freshness, applies actual native shallow dictionary restore and saved-value iteration, and uses complete original forest key enumeration to find each captured item. No desired AFTER state, intermediate saved-content assertion, or SourceOuterMemory is assumed. UF operations can change item parent/rank before restore.

sourceUfOperations_payloadContents additionally protects the complete captured native payload under actual UF operations: native six DFS fields, nested child/interval saved arrays and dictionary key order, optional level, DFS tuple, shallow row-reference maps, forest and loop parent/type copies, counts. Its private list-dictionary lemma uses existing dictionary and array frames on the real UF operation sequence. The optional level proof splits the captured disabled/enabled representation. This is a necessary finite input-protection bridge for the complete restore helper, not a new runtime/physical layer.

Acceptance met for this source subsequence. Exact Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4: changed SourceUfCallerRegistrationRestore passed on its first focused build, 1 compiled/308 exact cache hits. Two roots/imports registered with a versioned binding checking the immediate registration predecessor and prior UF registration source binding. It preserves all literal predecessor products, original/prepared UF hashes and the exact capture/guard/registration AST order. Logs/SHA, generator/registration/validator scripts and exact checked source retained. No unchanged rechecking, full model-turn audit, resource/checker change or whole-scope promotion.

Domain: ordinary BEFORE maintained DFS/successor storage, predecessor registry, loop roles allowed by MaintainedAuxiliaryRole and excluded from snapshot payload roles, self private non-graph role, lp attributes/forest ownership, original payload/item typing, and complete original forest key enumeration. Actual complete capture, actual source-selected registration, actual UF operations and actual restore statements. Default-mode registration domain remains explicit. Internal fresh endpoint cleanup does not widen fixed-vertex edge-update paper scope. The result is exact dictionary/order and parent/rank restoration, not entire UF item attribute equality, external alias restoration, complete helper/caller rollback or termination. Prepared correction remains unapplied and original kernel rejection witness unchanged.

Remaining finite path: sourceUfCaller_registrationDfsProbeSavedMemory. Bind candidate paired edge insertion, derive caller graph storage from actual registration and graph writes, then compose actual incremental DFS. Reuse the existing source insertion snapshot-frame theorem for native saved payload; derive outer tuple and saved link list/row array protection from actual receiver provenance, since generic maintained histories may mutate unrelated private arrays. Do not assume a desired AFTER frame. Current outer-read/source-domain premises for the actual DFS adapter must be derived or retained as explicit unresolved caller obligations, never hidden as a completed whole-caller theorem. Next extend through actual sweep/rebuild probes and complete restore-helper source order, candidate edge/fresh-key cleanup and direct/fallback/exception paths.

R01/D3/snapshot_binding partial. D1/D2 adopting/tree-deleting representation, repair/caller correctness, totality, physical/cost/alias scope, sorted rebuild and both papers remain open. No new allocator/ABI/GC/GIL/compiler layer. Goal active, manual pauses only.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
 with (f/name).open('a') as out:out.write('\n\n'+review)
raw=Path('/tmp/lnf-uf-registration-operations-register.log').read_bytes();(a/'REGISTRATION.log.md').write_bytes(raw);(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
for n in ['make-uf-registration-operations.py','prepare-uf-registration-operations-register.py','lnf-uf-registration-operations-register.py','prepare-validate-uf-registration-operations.py','validate-uf-registration-operations.py']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==1
print('Two roots, native payload protection and original forest/link restoration through selected registration/actual UF operations, frozen predecessors and evidence validated; whole scopes partial.')
