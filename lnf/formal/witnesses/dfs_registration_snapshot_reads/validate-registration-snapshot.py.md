import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/dfs_registration_snapshot_reads'
raw=Path('/tmp/lnf-registration-snapshot-register.log').read_bytes()
assert b'Registered seven registration snapshot/history roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'DFS_REGISTRATION_SNAPSHOT_READS_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
modules=['SourceDfsRegistrationSnapshotStep','SourceDfsRegistrationSnapshotHistory']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==7 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
for name,hits in [('lnf-registration-snapshot-step-3.log.md',272),('lnf-registration-snapshot-history-3.log.md',276)]:
    assert f'Build: 1 compiled, {hits} exact cache hits.' in (a/name).read_text()
review='''# Turn195 exact actual registration snapshot-history review

Seven roots close the finite native representation gap through actual fresh, nonzero default registrations. snapshotRegistration_keyOrder proves that setting a fresh row and replacing an existing root row preserves unique, complete, sound key orders. sourceAddNodeDfs_snapshotReads composes existing exact treeData and clockData lemmas: children, parent dictionary, roots, disabled level, intervals and reverse dictionary all follow through the same actual SourceAddNodeDfsRun. General one-step inputs are ordinary BEFORE storage/data plus root values, absent registration keys, key-order soundness and reverse frontier holes. No AFTER state, reads or desired payload certificate occurs in premises.

DfsRegistrationSnapshotInvariant packages key-order soundness, exact child/parent/interval domains zero-or-registered, disabled depth and an actual-data reverse frontier (root interval [1,ending], reverse[ending]=zero, no reverse entries above ending). initialDfsSnapshot_registrationInvariant proves it for the actual constructor payload. sourceAddNodeDfs_registrationSnapshotState derives fresh absent rows from that domain, uses the one-step native result, proves updated domains, and advances the clock frontier by two. sourceDfsRegistrationHistory_vertexSuffix proves the final registration list extends each current list. sourceDfsRegistrationHistory_snapshotReads inducts actual history; distinct final labels excluding zero imply each head is fresh/nonzero. All intermediate snapshot reads, key orders, exact row domains and frontiers are derived. The general theorem takes ordinary initial storage/reads/invariant only. sourceInitDfs_registrationSnapshotReads removes these initial premises through the existing actual default constructor and native graph input binding. No semantic Jungle is invented.

Acceptance met for native six-field snapshot representation through actual distinct nonzero default registration histories. Distinctness/nonzero final labels remain explicit legal registration conditions; they are not yet derived from whole caller chronology. Capture and six-part restore remain covered by existing generic roots, and next composition must bind this constructor/history result to those actual operations. No claim is made that arbitrary duplicate/zero registrations satisfy this domain, nor that fresh native representation supplies semantic hierarchy, live Jungle validity or all17 entry clauses. Registration supports fixed-vertex edge-update entries and does not broaden paper scope to arbitrary node APIs.

Whole D3 and snapshot_binding remain partial; their exact whole-scope review and live caller obligations remain. Existing non-adoption connection, original UF rejection witness and prepared/unapplied correction stay preserved. D1/D2, accepted repair/caller correctness, totality, physical/cost claims, sorted rebuild semantics and both papers remain open. Two changed targets pass exact Lean4.35.0-rc3 with one compiled module each and 272/276 cache hits. All six attempt logs/SHA are retained: unavailable nodup-concat/by_contra, reserved prefix and explicit root/nonzero simplification were fixed without weakening statements/guards. Full audit remains controller-owned after immutable capture; no whole ledger status promotion.

Exact next lemma/tactic: sourceInitDfs_registration_nextSnapshotRestore_rowDomain. Obtain the native data/invariant from sourceInitDfs_registrationSnapshotReads; derive current storage via sourceAddNodeDfs_maintained/history induction; compose sourceDfsSnapshot_registrationRestore_rowDomain for actual next capture, subsequent registrations and restore. Then derive legal caller registration freshness/labels and semantic hierarchy/all17 legal-history entries. Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-registration-snapshot-register.py','/tmp/validate-registration-snapshot.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated seven registration snapshot/history roots, module/predecessor hashes, import/axiom registration, all log hashes and exact domain; Goal active.')
