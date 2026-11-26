import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_root_snapshot_reads'
raw=Path('/tmp/lnf-root-snapshot-register.log').read_bytes()
assert b'Registered fourteen actual root constructor snapshot roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw);(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_ROOT_SNAPSHOT_READS_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
for k in ['literal_root_constructor_ast_sha256','literal_caller_constructor_ast_sha256']:assert len(b[k])==64
modules=['SourceCallerRootRegistrationData','SourceCallerRootClockData','SourceCallerRootSnapshotReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==14 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
review='''# Turn197 actual graph-independent root constructor domain review

Exact claim: sourceCallerInitDfsRootRun_snapshotReads derives existential DfsSnapshotReads for all six native fields and DfsRegistrationSnapshotInvariant data [root] from StorageLive before, root != 0 and an actual SourceCallerInitDfsRootRun. The source sequence is actual default init_dfs, native return tuple allocation, current tuple operands and actual add_node_dfs(root). Both caller graph dictionaries are absent from this theorem's hypotheses and may not yet exist. Nonzero root separates the semantic root from the virtual root zero; no root-zero assertion is made. Source runs specify allocations and actual operations; no termination or execution-existence assertion is made.

Finite necessary dependency: old exact native Tree/DFS registration payload lemmas required MaintainedBackendStorage, which contains a graph registry unavailable at this source point. New core versions use only existing BackendStorageCore ownership, ordinary BEFORE payloads and the same actual source runs. No dummy graph, new allocator/physical layer or SourceOuterMemory was introduced. The core tree proof follows fresh child allocation, child/parent dictionary stores, virtual-root row append and virtual edge root-list append; clock proof follows interval allocation/store, sequential reverse writes, augmented root endpoint and final reverse write. Indexed owners and native types derive separation. Tree attributes, parent/root lists, child/interval rows and dictionary orders are exact computed outputs, not AFTER premises. Six-field core registration reads and key-order/domain/frontier state compose immediately into the named actual root constructor root in the same batch.

Fourteen roots: six native/core tree prerequisites, three clock prerequisites, five snapshot/core registration/constructor roots. ExistingObjectFrame transports all six native reads including enabled/disabled levels and actual field/row references through allocation. Initial tuple reads and virtual-root read derive from actual default constructor attributes. The final root constructor uses initialDfsSnapshot_registrationInvariant and the derived nonzero/fresh-root step. No per-step clock frontier or read certificate is assumed in that constructor theorem. General support lemmas expose ordinary BEFORE data conditions; their actual constructor application discharges them. This is initialization support for the fixed-vertex edge-update paper scope, not a paper claim about arbitrary node APIs.

Acceptance met: actual pre-graph init_dfs_with_root yields six native reads and legal row-domain/frontier state. Remaining finite gap is transport through actual init_with_root_lnf, successor root graph allocation, predecessor root graph allocation and outer return tuple. sourceRedSeqStateRun_registrationSnapshotState should reuse existing private-memory/core and tree/clock frames, then compose the passed guarded caller registration loop. Semantic node/address hierarchy, all17 entries through legal mixed histories and whole R01/D3/snapshot domain review remain. Offline rebuilt Jungle does not replace live caller state. Original UF refutation and prepared/unapplied correction preserved; D1/D2, accepted repair/caller, totality, physical/cost, sorted rebuild and both papers remain open.

Validation: three focused builds passed with exact Lean4.35.0-rc3 and original guards. First tree module build 1 compiled/262 cache hits; after exporting its needed attribute helper, clock check 2 compiled/269 cache hits; snapshot constructor composition 1 compiled/279 cache hits. No failed attempts. Two unused-simp warnings inherited by the core invariant proof are retained in the log. All log hashes, source/predecessor hashes, exact frozen root and caller constructor AST guards, import/axiom/ledger registration retained. Original source hashes/templates and predecessor products remain checked. Whole claim statuses unchanged, controller audit owns promotion after trusted immutable capture. Goal active.

Exact next lemma/tactic: sourceRedSeqStateRun_registrationSnapshotState. Cases actual constructor run; apply sourceCallerInitDfsRootRun_snapshotReads; transport reads through existing sourceLnfInitRootRun private-memory result and actual root graph/tuple allocation frames; derive the final graph/key coverage using passed sourceRedSeqStateRun_keyCoverage and ordinary representation. Compose the actual guarded endpoint registration loop without initial desired-read premises.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-root-snapshot-register.py','/tmp/validate-root-snapshot.py','/tmp/make-root-core.py','/tmp/make-root-clock.py','/tmp/make-root-snapshot.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated fourteen root constructor snapshot roots, source/predecessor hashes, actual root/caller constructor bindings, registration and evidence; Goal active.')
