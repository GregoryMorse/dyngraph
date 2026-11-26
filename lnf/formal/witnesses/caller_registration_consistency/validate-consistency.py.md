import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_registration_consistency'
raw=Path('/tmp/lnf-consistency-register.log').read_bytes()
assert b'Registered eight guarded registration and seed consistency roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_SEED_SNAPSHOT_READS_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerRegistrationConsistency','SourceCallerSeedSnapshotConsistency']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==8 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [v['exact_cache_hits'] for v in results['focused_builds']]==[441,443]
review='''# Turn199 actual registration consistency and same-state seed scope review

Exact claim: sourceRedSeqStateRegistration_snapshotConsistency derives native child/parent consistency and duplicate-free child rows together with six-field DfsSnapshotReads, legal registration row/frontier invariant, current joint caller memory, graph/key coverage, virtual-root zero and exact processed-key membership from actual caller construction and guarded registrations. No initial snapshot reads, consistency, uniqueness or desired AFTER representation is assumed. Domain: live BEFORE storage, nonzero constructor root, actual whole constructor and actual registration loop whose processed keys are nonzero. Repeated keys are allowed; actual source graph-membership guards select present or fresh branches. This is initialization support within fixed-vertex edge-update scope, not correctness of arbitrary node APIs or an assertion of execution existence/termination.

Eight roots: initial payload consistency; core actual DFS add-node consistency; pre-graph actual init_dfs_with_root consistency; whole caller registration consistency; guarded loop consistency; whole caller constructor consistency; constructor-plus-loop consistency; same-state semantic seed composition. The native fresh-node lemmas derive consistency and unique root appends from ordinary BEFORE consistency, absent child/parent rows and the actual root row. Absence is discharged by native registration domains and actual negative graph guard; present keys preserve the same data. Literal graph prefixes and LNF tails transport native snapshot reads using existing owned-tree/clock frames. Actual LNF/root graph/return allocation frames transport the pre-graph constructor result. No new physical or allocator layer is introduced.

sourceRedSeqStateRegistration_seedSnapshotConsistency composes both properties with the SAME final heap, graph, injective semantic labels, actual native child/interval row addresses and arrays, graph edge relation and exact real-vertex key scope. Its domain additionally fixes root1, virtual label0/root label1, all real vertices covered, all processed keys real, and chronological paired graph-add stages. These are graph-add stages, not complete accepted DFS/LNF update calls. Native consistency/uniqueness alone does not establish that the registered virtual star is a valid DFS jungle for arbitrary seed edges, semantic parent encodings, root-nil/only-root, disabled-depth typing, or correct semantic interval/reverse clocks through mixed legal histories. An offline rebuilt Jungle is not assigned to the live caller state.

Acceptance met for the proposed sourceRedSeqStateRegistration_snapshotConsistency and its immediate same-state seed composition. All original bindings and prior proofs retained. Versioned reader checks predecessor product equality and all prior frozen source/AST guards, including literal constructor, guarded registration and paired seed graph operations. Native consistency supports SourceOuterReads consistency/uniqueness only after semantic parent/child encoding is bound; these two semantic fields are not marked universally closed here. Whole R01/D3/snapshot domains remain partial with no status promotion.

Focused validation: Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4, unchanged guards/caps. Registration consistency passed first attempt: 1 compiled, 441 exact cache hits; inherited unused-simp warnings retained. Seed composition passed after one explicit universe declaration: 1 compiled, 443 exact cache hits. Initial unknown-universe diagnostic retained with hash. All module/predecessor hashes, logs and import/axiom/partial-ledger registrations retained. Trusted Stop hook captures immutable sources; controller owns full audit. Goal active. Original UF counterexample and prepared/unapplied correction preserved.

Exact next lemma/tactic: sourceRedSeqStateRegistration_parentRootReads. Derive data.parents 0 = some Value.none and every registered nonzero parent = some (Value.integer 0) from actual initial/root/fresh registration payloads. Present branches and graph/LNF frames preserve them; derive native parent typing, root-nil/only-root and disabled-depth clauses, then bind semantic hierarchy/children on this same live layout. Child/parent semantic values and clock/reverse correspondence through actual accepted mixed histories remain for whole R01/D3 review. D1/D2, accepted repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-consistency-register.py','/tmp/validate-consistency.py','/tmp/make-consistency-register.py','/tmp/make-registration-consistency.py','/tmp/make-seed-consistency.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated eight actual registration/seed consistency roots, unchanged source guards, partial-ledger registration and retained focused evidence; Goal active.')
