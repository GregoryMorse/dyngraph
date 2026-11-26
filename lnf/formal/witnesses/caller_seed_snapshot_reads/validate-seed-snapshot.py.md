import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_seed_snapshot_reads'
raw=Path('/tmp/lnf-seed-snapshot-register.log').read_bytes()
assert b'Registered five caller constructor and semantic seed snapshot roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
for k in ['literal_root_constructor_ast_sha256','literal_caller_constructor_ast_sha256']:assert len(b[k])==64
assert len(b['literal_paired_seed_add_ast_sha256'])==2
assert all(len(h)==64 for h in b['literal_paired_seed_add_ast_sha256'])
modules=['SourceCallerConstructorSnapshot','SourceCallerSeedSnapshotReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [v['exact_cache_hits'] for v in results['focused_builds']]==[440,441]
review='''# Turn198 caller constructor and semantic seed snapshot scope review

Exact claim: sourceRedSeqStateRun_registrationSnapshotState derives existential native six-field DfsSnapshotReads, registration row/frontier invariant, current joint caller memory, registration graph/key coverage and virtual-root-zero attributes from live BEFORE storage, a nonzero root and the actual whole caller constructor. It composes the passed pre-graph root constructor with actual LNF initialization, both root graph allocations and outer tuple allocation. Existing-object frames transport reads without requiring graph dictionaries before their source allocation. No initial snapshot reads, desired AFTER state or SourceOuterMemory is assumed.

sourceRedSeqStateRun_registerLoop_snapshotState composes actual guarded registrations, including repeated nonzero keys. Freshness follows the actual negative graph-membership branch; existing keys preserve the state. Its membership conclusion is exactly initial root union processed keys. General support lemmas retain ordinary BEFORE representation hypotheses; this actual-constructor application discharges them.

sourceCallerSeedEdges_snapshotReads preserves the same native snapshot data through chronological paired successor/predecessor graph-add stages. dfsRegistrationSnapshot_semanticRows derives actual child/interval address functions and array contents from those reads, row domains and semantic label coverage. The combined sourceRedSeqStateRegistration_seedSnapshotGraphInputReads binds these to the SAME final heap, graph, labels and successor dictionary. Its exact registered-key scope is existential membership among real semantic vertices. Domain: fixed V, root1 caller construction, injective Option-V label with virtual zero and root one, all real vertices covered, every processed key a real semantic vertex, actual guarded registration and paired seed stages. Address functions choose actual existing row objects, not assumed AFTER references.

Acceptance met: five roots establish constructor/registration native snapshot state and same-state semantic seed graph/row-address binding. Paired seed graph stages are not complete DFS/LNF updates. No assertion says the registered virtual star is a valid DFS jungle for arbitrary seeded edges. Native data and exact key coverage do not prove semantic child/parent values, hierarchy consistency/uniqueness/root/depth or interval/reverse clock correspondence through accepted mixed histories. The existing first-five history-read and literal all17 results remain reusable within their stated domains. An offline rebuilt Jungle is never assigned to the live caller state by these results.

Validation: exact Lean4.35.0-rc3, original guards and limits. Constructor target passed first focused check: 1 compiled, 440 exact cache hits. Seed target passed second check: 1 compiled, 441 exact cache hits. Initial diagnostic retained; the correction replaces two equality witnesses by reflexivity after case reduction. All focused logs and hashes retained. Versioned reader preserves original source/predecessor guards and adds exact paired seed-add AST binding. Import, axiom and partial-ledger roots registered; no whole-row status promotion. Controller owns full audit after immutable capture. Goal active; original UF refutation and prepared/unapplied correction preserved.

Exact next lemma/tactic: sourceRedSeqStateRegistration_snapshotConsistency. Strengthen the derived native state with child/parent consistency and duplicate-free child rows using snapshotChildParentConsistency_freshNode and snapshotUniqueChildLists_freshNode on actual guarded registration. Transport through graph/LNF frames and derive semantic hierarchy on the same live layout. Whole R01/D3 legal mixed-history domain review remains. D1/D2, accepted repair/caller correctness, totality, physical/cost, sorted rebuild and both papers remain open.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-seed-snapshot-register.py','/tmp/validate-seed-snapshot.py','/tmp/make-seed-snapshot-register.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated five constructor/seed snapshot roots, source/predecessor hashes, registration and retained focused evidence; Goal active.')
