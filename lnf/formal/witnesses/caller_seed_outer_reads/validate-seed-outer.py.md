import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_seed_outer_reads'
raw=Path('/tmp/lnf-clock-register.log').read_bytes()
assert b'Registered twelve clock and constructed seed all17/outer-memory roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_REGISTRATION_CHILD_VALUES_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerRegistrationClockShape','SourceCallerSeedClockReads','SourceCallerSeedOuterReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==12 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for n,failed in [('lnf-registration-clock-shape-1.log',True),('lnf-seed-clock-reads-1.log',True),('lnf-seed-outer-reads-1.log',False)]:
    raw=(Path('/tmp')/n).read_bytes()
    assert (b'Lean compilation failed' in raw)==failed
    (a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [v['exact_cache_hits'] for v in results['focused_builds']]==[448,449,450]
review='''# Turn202: native clocks and actual constructed seed all17/outer memory

Exact finite claim: sourceRedSeqStateRegistration_clockShape derives SnapshotClockShape through actual constructor and guarded registration, preserving all six native snapshot reads, domains/frontier, native child/parent consistency, uniqueness, parent-root shape, child-value range, joint caller memory and exact membership/coverage. SnapshotClockShape means present interval rows contain two natural-number stamps and each present reverse entry is an integer virtual-root or registered-real label. This is a representation shape, not an interval-validity, laminarity or execution-totality assertion.

Native induction starts from [1,2] at virtual0 and initReverseEntries. Exact fresh registration obtains the current frontier ending from native root interval data, hence its nonnegativity; updates install [ending,ending+1] at the new real node and [1,ending+2] at root. Reverse writes install the new node at ending/ending+1 and root0 at ending+2. All other data are preserved. The exact source clock-data theorem and snapshot observation functionality align these computed contents with the previously derived live snapshot. Actual present branches retain data; fresh branches derive absence from the source guard and current coverage. Actual graph prefixes, DFS writes, LNF suffixes and constructor allocations use existing frames. No desired AFTER clock reads or memory occurs in the premises.

sourceRedSeqStateRegistration_seedClockReads uses exact real-vertex scope to decode present reverse values as Option-(Option V) nodes and actual interval rows as Nat pre/post functions, retaining row order and the SAME heap, semantic labels, graph layout, child rows, parents and caller storage. The reverse equality is proved at every Nat, including absent entries; it is not a finite replay or partial lookup certificate.

sourceRedSeqStateRegistration_seedOuterReads derives the complete 17-field SourceOuterReads interface and literal sourceDfsOuterCallEnvironment from actual caller tuple contents, constructor attributes, registration frames, paired seed graph stages and proved decoded rows. Layout labels, tree/child/interval/reverse/graph addresses, row cells and semantic graph adjacency agree on the SAME final heap. sourceRedSeqStateRegistration_seedOuterMemory then applies maintainedStorage_currentJoint and jointBackendStorage_outerMemory to actual caller storage and those derived observations. SourceOuterMemory, desired AFTER reads/owners/state or initial semantic correctness certificates are not inputs.

Exact domain: live original storage; nonzero constructor root/processed labels; actual constructor and guarded registration with repeats. Semantic branch fixes root1, injective Option-V labels, virtual0/root1, exact real-vertex coverage/scope and actual chronological PAIRED GRAPH ADD stages. These stages are not complete accepted DFS/LNF calls. The tree is the registration virtual-root star. Startup time/window values and future local addresses are explicit parameters: these current-read clauses observe clock.pre/post/reverse; they do not prove that supplied time/window controls equal any future source startup computation. Literal startup remains responsible for those values. The theorem is initialization support within the fixed-vertex edge-update scope, not a new arbitrary-vertex public API.

## Whole-D3 exact statement/domain review

The paper claims non-adopting insertion and non-tree deletion preserve jungle/tree, interval and reverse-interval fields. All17 current-read fields now follow for the actual constructed/registered/paired-seeded branch: child field/cells/ordered semantic values; parent field/semantic reads/typed dictionary; matching semantic consistency/unique rows; root-nil/depth typing; interval cells and decoded pre/post arrays; typed reverse dictionary and all-Nat decoded reverse reads; virtual-root read/only-root; actual six-operand bindings. Actual caller storage supplies their owners; no preserved AFTER state is assumed. This is a closure of this constructor-support gap, not the entire accepted mixed legal-history domain or whole D3/snapshot claim.

Review of sourceOuter_literalCall_adopts and sourceInsertionLiteral_nonAdopting_allFields confirms an additional explicit BEFORE Jungle parent/pre/post correspondence premise. Natural interval pairs and integer reverse range do NOT establish Jungle.interval_valid, injective pre/post, event distinctness, laminarity, spanning or ancestry intervals. The current registration star is not claimed a DFS-valid Configuration for arbitrary seed edges, nor is its decoded clock identified with an abstract Jungle. That missing correspondence cannot be silently supplied by an offline rebuild: the offline return is not assigned to the live caller. Accepted mixed legal-history preservation of these semantics remains. In contrast, sourceDeletionLiteral_nativeNonTree_allFields needs current outer memory and actual non-tree guard, and does not require an abstract Jungle. Its direct composition is the immediate finite target. Whole statement/domain review precedes further layers; snapshot_binding remains next, followed by D1/D2 and repair/caller correctness. Execution existence/totality, physical/cost and sorted rebuild obligations, unapplied UF correction and both papers remain distinct and incomplete.

Acceptance met for native clock shape, same-state semantic interval/reverse observations, all17 current reads and derived outer memory in the stated constructor/registration/paired-seed domain. Twelve roots/three modules registered with imports and axiom enumeration; no ledger status promoted. Focused pinned Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4 checks passed: 1 compiled each and 448/449/450 exact cache hits. Native/semantic initial tactic failures are retained. The all17 proof passed first check; adding the outer-memory composition passed the changed target once. Frozen source/AST and predecessor/product/module hashes, previous proofs/counterexamples and original guards remain. Trusted immutable capture/controller audit occurs outside the model turn. Goal remains active/incomplete.

Exact next lemma/tactic: sourceRedSeqStateRegistration_seedNonTree_allFields. Reuse the actual seed outer-memory existential, the existing graph-deletion frame if the literal caller graph-remove prefix is present, and sourceDeletionLiteral_nativeNonTree_allFields. For real source/target the registration-star parent is virtual none, so the non-tree condition is derived, not an unchanged-AF premise. Bind the actual literal deletion run and every stored field/subscript observation. Keep the explicit insertion Jungle-correspondence and accepted mixed-history residuals honest before considering any whole D3 promotion.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-clock-register.py','/tmp/validate-seed-outer.py','/tmp/make-clock-register.py','/tmp/make-clock-shape.py','/tmp/make-semantic-clock.py','/tmp/make-seed-outer.py','/tmp/add-constructed-memory.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated twelve clock/all17/outer-memory roots, exact whole-D3 residual review and unchanged guards; whole claims partial, Goal active.')
