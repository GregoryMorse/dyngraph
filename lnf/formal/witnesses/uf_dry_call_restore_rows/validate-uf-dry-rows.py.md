import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_dry_call_restore_rows';modules=['SourceUfDryCallRestoreRows']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==4
binding=json.loads((f/'UF_DRY_CALL_RESTORE_ROWS_SOURCE_BINDING.json').read_text())
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:
 assert r in row['proof_roots']
 assert '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
review='''# R01 turn227 exact saved-row identities and restore-subphase review

Four universal roots close the exact saved-row domain dependency for the prepared UF correction after actual capture, selected endpoint registration, paired candidate add, incremental DFS, source-selected dry call and restore prefix. The original source, prior proofs and kernel rejection witness remain preserved. The correction remains prepared/unapplied. Fixed-vertex paper scope is unchanged.

Decoded list-valued payload alone does not imply saved row reference identity. sourceUfDryCall_restorePrefix_savedRowFrames therefore derives raw heap equality for both shallow original-row maps and both saved value dictionaries, and every selected saved source array. It extracts the actual registration frame from existing source-run lemmas with original BEFORE storage and ownership, composes paired edge and DFS snapshot frames, then uses actual singleton allocation/dry-run dictionary and array frames and actual restore-prefix frames. Existing capture-derived saved registries select each original source array and its role; no frame oracle is supplied.

This root also derives native live target dictionary types from actual DFS-result child and timestamp registries, then transports their types through the actual dry call and prefix. It does not assume the changed target dictionaries equal their originals. SourceUfDryCallRestoreRows does not use a SourceOuterMemory premise or a desired AFTER domain.

sourceUfDryCall_restorePrefix_rowsDomain reuses sourceUfCapture_savedRowsDomain for original row reads and freshness/separation, and uses the new exact source-array frames to derive current saved contents. The selection clauses are actual capture subscript reads plus original payload values. Original keys/order coverage is a BEFORE data condition for the complete restoration roots.

sourceUfDryCall_restorePrefix_childrenRestore and sourceUfDryCall_restorePrefix_intervalsRestore compose the existing complete old-row source loops and clear/update result. Each proves the entire original target dictionary/order, every selected original row and every original reference-address entry is restored. Arbitrarily changed probe values and fresh registration rows are allowed. These roots each start at the derived restore-prefix state: the interval root is a separate subphase theorem, not a proof that its inputs already survive preceding child/parent/root/level restoration. Source ordering remains a named gap.

Versioned UF_DRY_CALL_RESTORE_ROWS_SOURCE_BINDING preserves and executes its UF_DRY_CALL_RESTORE_PREFIX predecessor and all inherited frozen source/hash/literal AST guards, including actual caller dispatch and the complete restore-helper template. AST matching binds statements; finite replay is not used to prove the universal result.

Focused Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4 passed one changed module with 315 exact cache hits. First check exposed two unused private implicit states; second exposed the existing restoreTemporaryRole constant needing unfolding; third passed. All logs, exact checked source, generators/fixes, registration and validation scripts are retained with SHA. Four roots registered for trusted immutable capture/controller audit; no manual full audit or whole row promotion.

Acceptance met: exact raw saved identities, complete original/current row domains, current native target dictionary types and complete original child/interval restoration at the respective subphase entry. Explicit ordinary BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and original payload/item typing remain. UF-specific DFS entry Jungle/clock/graph/all17 reads and complete self/operand/semantic-node address layout are not yet derived. Logical finite normal runs do not establish exceptions, termination, external aliases, physical allocation or cost correctness.

Next sourceUfDryCall_restoreRows_sequence: derive current tree registry and retained old owners through actual dry-call allocation/set/find, then compose child restore, parent/root/optional-level interleave, interval restore and reverse restore using existing SourceUfTwoRows/RestoreInterleave lemmas. Fresh allocations mean whole-owner-map equality with capture must not be assumed. Full lp receiver/helper ordering, fallback/full-sweep/rebuild probes, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection remain. D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. R01/D3/snapshot_binding partial; Goal active, manual pauses only.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['lnf-uf-dry-rows-1.log','lnf-uf-dry-rows-2.log','lnf-uf-dry-rows-register.log']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for name in ['make-uf-dry-rows.py','fix-uf-dry-rows.py','fix-uf-dry-rows-role.py','prepare-uf-dry-rows-register.py','lnf-uf-dry-rows-register.py','validate-uf-dry-rows.py']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(r['compiled'],r['exact_cache_hits']) for r in results['focused_builds']]==[(1,315)]
assert len((f/'PROGRESS.md').read_text().split())<400
print('Validated four exact saved-row/restore roots, inherited source binding, focused pass and checked source/log evidence; whole scopes partial.')
