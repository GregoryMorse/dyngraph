import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_non_tree_deletion_snapshot'
raw=Path('/tmp/lnf-nontree-snapshot-register.log').read_bytes()
assert b'Registered four chronological snapshot/capture/restore roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_NON_TREE_DELETION_SNAPSHOT_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():
    assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():
    assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
modules=['SourceCallerNonTreeDeletionSnapshot','SourceCallerNonTreeSnapshotRestore']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==4 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:
    assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split()
    assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
for name,hits in [('lnf-nontree-snapshot-2.log.md',430),('lnf-nontree-snapshot-restore-1.log.md',463)]:
    assert f'Build: 1 compiled, {hits} exact cache hits.' in (a/name).read_text()
review='''# Turn193 exact chronological snapshot/capture/restore review

Four finite kernel roots now bind one original six-field snapshot payload through arbitrary actual non-tree deletion calls, the next literal capture, actual default registrations and the actual six-part restore. dfsSnapshotReads_treeClockFrames obtains owners of native parent/root/optional-level fields from TreeFieldRegistry, child dictionary/row owners from ChildCellRegistry and interval/reverse owners from TimestampStorage. Existing snapshotDictionaryLists_region and array registry lemmas transport the row payloads. The initial snapshot data and key uniqueness/completeness remain explicit ordinary BEFORE representation; no per-step or desired AFTER data is assumed.

sourceRedSeqNonTreeDeletionHistory_snapshotData uses the proved chronological tree/clock frames to preserve those six original fields. sourceRedSeqNonTreeDeletionHistory_nextCapture applies the actual capture contents/tuple lemmas, deriving all saved contents and the actual six-reference return tuple. sourceRedSeqNonTreeDeletionHistory_nextRegistrationRestore_rowDomain derives the current backend storage through the actual history, then reuses sourceDfsSnapshot_registrationRestore_rowDomain. Private saved protection is derived by that existing theorem from the actual registrations, not supplied by the caller. Final snapshot reads, exact child/interval key domains, actual row references, native arrays and their original data values follow. Rows may be newly allocated after restore; original row-address identity is not claimed.

Acceptance met for this finite pipeline. Its domain is fixed vertices/addresses and an ordinary initial represented hierarchy/graph/rooted Configuration, graph domain, distinct graph dictionaries, initial six-field snapshot representation, actual returned-true non-tree deletion executions and semantic non-tree guards. Capture, registrations and restore conclusions are conditional on those actual operations. The registration segment models a supported registration/restore path; it does not extend the paper's fixed-vertex edge-update claim to arbitrary vertex APIs. The final result does not establish synchronized whole-caller graph semantics after those registrations or a legal whole-paper caller. It does not prove capture/restore execution existence, live Jungle validity or all mixed-history entry witnesses.

Whole D3 remains partial. Its non-adopting insertion clause is already bound by audited sourceOuter_literalCall_adopts/sourceInsertionLiteral_nonAdopting_allFields under SourceOuterMemory; the resulting Jungle non-adoption condition is not replaced by an early guard. Native snapshot representation does not imply Jungle validity, and an offline rebuilt Jungle cannot be substituted for the live caller. Whole snapshot_binding, D1/D2, accepted repair/caller correctness, totality, native physical/cost claims, sorted rebuild semantics, prepared/unapplied UF correction and both papers remain open.

Two changed targets passed under exact Lean4.35.0-rc3: one compiled module per target, 430 and 463 exact cache hits. The first snapshot check inferred an equality region from rfl; supplying explicit existing tree and clock regions fixed elaboration with unchanged hypotheses and conclusions. All three build logs/hashes, original source/AST and predecessor binding guards are retained. Four roots are registered as supporting WIP under red:inline:dfs_d3 with snapshot_binding dependency; no whole row promotion. Full audit is controller-owned after trusted source capture.

Exact next lemma/tactic: sourceInitDfs_snapshotReads. Use actual sourceTreeConstructor payloads/pointer reads and sourceInitClock_payloads to construct an existential ordinary six-field DfsSnapshotReads and prove its key orders unique/complete. Then sourceDfsRegistrationHistory_snapshotReads must derive updated payloads from actual default registration, removing this batch's initial native read premise at constructed entries. Reuse current owner/field/row lemmas without constructing a fake semantic Jungle or assuming desired AFTER contents. Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-nontree-snapshot-register.py','/tmp/validate-nontree-snapshot.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated four snapshot/capture/restore roots, all module/predecessor hashes, import/axiom registration, log hashes and exact remaining domain; Goal active.')
