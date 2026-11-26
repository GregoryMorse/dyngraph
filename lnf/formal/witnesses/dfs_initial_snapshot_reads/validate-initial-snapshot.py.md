import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/dfs_initial_snapshot_reads'
raw=Path('/tmp/lnf-initial-snapshot-register.log').read_bytes()
assert b'Registered two constructor snapshot/capture roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'DFS_INITIAL_SNAPSHOT_READS_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible/SourceDfsInitialSnapshotReads.lean').read_text(),re.M)]
assert len(roots)==2 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceDfsInitialSnapshotReads' in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert 'Build: 1 compiled, 260 exact cache hits.' in (a/'lnf-initial-snapshot-2.log.md').read_text()
review='''# Turn194 exact constructor snapshot scope review

sourceInitDfs_snapshotReads derives ordinary six-field DfsSnapshotReads solely from actual default SourceInitDfsRun. Native constructor payloads and pointer reads survive the actual clock allocations by ExistingObjectFrame. Initial child dictionary has zero mapped to a native empty array, parent dictionary zero mapped to Python None, roots empty, depth disabled, interval zero mapped to [1,2], reverse dictionary 1/2 mapped to zero. Child/interval key orders [0] are unique and complete; no initial or desired AFTER read/storage/semantic certificate is assumed. sourceInitDfs_nextSnapshot_contents binds the subsequent actual capture to these original six contents and exact native tuple. Arbitrary initial heap and legal actual allocations are permitted; no execution-existence or totality claim.

Acceptance met for initial native representation and next capture. These roots remove the initial-read premise at constructed entries only. They do not produce a valid semantic Jungle, unchanged data through registration, legal mixed edge histories, or all17 caller-entry witnesses. Default registration must update these native payloads by actual history induction before applying previous chronological non-tree capture/registration/restore roots. Constructor registration dependencies do not broaden fixed-vertex edge-update paper scope.

Whole D3 and snapshot_binding remain partial. Existing audited non-adoption connection stays valid under its original SourceOuterMemory domain. D1/D2, accepted repair/caller correctness, totality, physical/cost claims, sorted rebuild semantics, prepared/unapplied UF correction and both papers remain open. Prior proofs, original source/AST bindings and guards are preserved. One changed target passed Lean4.35.0-rc3 with one compiled module and 260 exact cache hits. Both attempts retained: first failed only because initialize is a reserved identifier in the capture corollary. Renamed to seed without changing statement or guards. Controller owns full audit after trusted immutable capture; no whole ledger status promotion.

Exact next lemma/tactic: sourceDfsRegistrationHistory_snapshotReads. Induct actual SourceDfsRegistrationHistory, derive the head SourceAddNodeDfsRun native dictionary/list updates and unique/complete key orders, apply induction hypothesis, compose sourceInitDfs_snapshotReads. No desired AFTER data or offline-to-live Jungle substitution. Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-initial-snapshot-register.py','/tmp/validate-initial-snapshot.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated two constructor snapshot roots, all hashes, import/axiom and evidence registration; Goal active.')
