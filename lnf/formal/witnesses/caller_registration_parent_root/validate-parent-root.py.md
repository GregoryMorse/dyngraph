import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_registration_parent_root'
raw=Path('/tmp/lnf-parent-root-register.log').read_bytes()
assert b'Registered twelve actual registration parent/root and semantic seed parent roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_REGISTRATION_PARENT_ROOT_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_REGISTRATION_CONSISTENCY_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerRegistrationParentRoot','SourceCallerSeedParentRootReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==12 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [v['exact_cache_hits'] for v in results['focused_builds']]==[444,445]
review='''# Turn200 actual registration parent/root reads and semantic seed parents

Exact claim: sourceRedSeqStateRegistration_parentRootReads derives six-field native snapshot reads, registration domains/frontier, current caller memory, coverage/root/membership facts, native consistency/unique child rows and SnapshotParentRootShape from actual constructor and guarded registration. SnapshotParentRootShape means data.parents 0 = some Value.none and every present nonzero parent entry equals some (Value.integer 0). Domain: live BEFORE storage, nonzero constructor root, actual SourceRedSeqStateRun and actual guarded registration loop with nonzero processed labels, including repeats. Initial or desired AFTER snapshot/parent correctness is not supplied. This is initialization support for the fixed-vertex edge-update paper scope, not a new arbitrary-node API or execution-existence/termination theorem.

The core step reuses sourceCallerAddNodeDfs_registrationSnapshotConsistency and the already-proved exact sourceCallerAddNodeDfs_parentObject. The new dfsSnapshotReads_parentEntries is dictionary observation functionality: same actual field address and typed dictionary force the snapshot's parent entries to equal that dictionary. The exact source update, nonzero node and BEFORE shape derive the new shape. Present branches preserve data; fresh branches derive absence/freshness from actual graph membership and proved key coverage. Existing graph/LNF/constructor allocation frames carry the same data in literal order. Prior source proofs and products are retained.

sourceRedSeqStateRegistration_seedParentRootReads additionally binds the SAME final native parent dictionary to registrationSourceParent on Option V: virtual none has no parent; every real vertex has virtual none as parent. It derives actual native parent-subscript values encoded through the same injective semantic labels, dictionary typing, semantic root-nil and only-root clauses. Semantic branch fixes root1, virtual label0/root label1, exact real-vertex coverage/scope and actual paired seed graph-add stages. Existing same-state graph reads, exact seed edge relation, child/interval addresses and native consistency/uniqueness are retained. sourceRedSeqStateRegistration_levelTyped derives absent level attribute and therefore LevelDictionaryTyped from literal constructor attributes, actual registration attribute frame and actual paired seed non-set frames. No desired AFTER level observation is supplied.

Acceptance met for exact native parent/root values, semantic parent reads, root-nil/only-root and depth typing on this actual constructed/registered/seeded layout. These parent semantics describe the registered virtual-root star. They do not prove that star is a valid DFS jungle for arbitrary seed edges; graph-add stages are not full accepted DFS/LNF updates. Native consistency and unique child rows do not alone identify ordered semantic child values. Clock/reverse semantic correspondence and preservation through actual accepted mixed legal histories remain. Offline rebuilt Jungle is never assigned to the live caller. No whole SourceOuterReads/Jungle/legal-history conclusion or whole D3/snapshot status promotion is made.

Twelve roots registered: initial parent shape, parent-entry functionality, core registration parent shape, pre-graph root initializer shape, whole registration shape, guarded-loop shape, whole constructor shape, constructor-plus-registration parent/root reads, semantic parent-read decoding, seed attribute-object frame, actual constructor/registration/seed level typing, and same-state seed parent/root composition. Focused Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4 checks passed first attempt: 1 compiled/444 exact cache hits and 1 compiled/445 exact cache hits. Original caps/guards unchanged. Source/predecessor hashes, inherited exact frozen AST guards, focused logs/SHA, imports and axiom/partial-ledger roots retained. Trusted capture/controller full audit remains outside model turn. Goal active; UF kernel refutation and prepared/unapplied correction preserved.

Exact next lemma/tactic: sourceRedSeqStateRegistration_childValues. Derive every native child-row member is an integer label of a registered real vertex by induction from initial empty rows and actual fresh-node root append. Decode ordered child rows through the same injective Option-V labels, then bind encoded child consistency/uniqueness to the proved semantic parent reads. Whole R01/D3/snapshot review still needs semantic clocks/reverse and actual accepted mixed histories. D1/D2, accepted repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-parent-root-register.py','/tmp/validate-parent-root.py','/tmp/make-parent-root-register.py','/tmp/make-parent-root.py','/tmp/make-semantic-parent.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated twelve actual parent/root and semantic seed parent roots, unchanged source guards, retained evidence and partial-ledger registration; Goal active.')
