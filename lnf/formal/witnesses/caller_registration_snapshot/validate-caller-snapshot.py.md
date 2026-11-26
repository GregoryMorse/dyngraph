import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_registration_snapshot'
raw=Path('/tmp/lnf-caller-snapshot-register.log').read_bytes()
assert b'Registered five constructed restore/caller snapshot roots; Goal active.' in raw
(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
b=json.loads((f/'CALLER_REGISTRATION_SNAPSHOT_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert len(b['literal_guarded_registration_ast_sha256'])==64
modules=['SourceDfsConstructedSnapshotRestore','SourceCallerRegistrationSnapshot']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5 and roots==b['proof_roots']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
for name,hits in [('lnf-constructed-snapshot-restore-1.log.md',309),('lnf-caller-registration-snapshot-1.log.md',436)]:
    assert f'Build: 1 compiled, {hits} exact cache hits.' in (a/name).read_text()
review='''# Turn196 exact constructed restore and guarded caller registration review

Five finite roots close two native snapshot dependencies. sourceDfsRegistrationHistory_maintained derives backend storage through actual registration history. sourceInitDfs_registration_nextSnapshotRestore_rowDomain composes actual default construction and distinct nonzero registrations with the next actual capture, subsequent actual registrations and six-part restore. It derives the pre-capture native data/invariant, saved contents and exact tuple, restored original six-field data, exact child/interval domains zero-or-original-registered and actual row references/arrays. Final row addresses may relocate. Initial native graph input precedes this default constructor branch. Subsequent registrations need no distinct/nonzero restriction for saved private-data protection, and their caller graph synchronization is not claimed. Execution existence/totality is separate.

sourceCallerInsertionRegisterRun_snapshotState binds actual graph-prefix stores, current DFS operands, complete default DFS registration and LNF suffix in source order. Existing tree/clock frames transport ordinary six-field input reads across graph and LNF operations; existing registration state theorem derives all changed contents. callerRegistrationSnapshot_graphMembership equates the actual graph-key guard with native registered-label membership at nonzero keys using current graph/DFS coverage and exact data domains. sourceCallerInsertionRegisterLoop_snapshotState inducts actual present/fresh branches: present nodes already belong to the data domain; the false graph guard proves each fresh key absent; each native registration then updates data/invariant and coverage. Repeated endpoint labels are allowed. Final membership is exactly initial labels union processed nodes. No distinct endpoint-list premise or per-step read/frontier/freshness certificate is supplied.

Exact caller-loop domain: ordinary initial joint caller memory, snapshot reads, registration invariant, graph/DFS key coverage, virtual-root zero, distinct successor/predecessor dictionaries and processed labels excluding zero. These are BEFORE entry conditions, not desired AFTER states. The source binding adds the exact frozen _red_seq_add registration-loop AST, including graph guard, paired fresh graph sets, DFS node call and LNF call. Earlier original source/AST/predecessor guards remain. The general finite loop supports the literal [a,b] call; registration support does not broaden the paper's fixed-vertex edge-update scope to arbitrary node APIs.

Acceptance met for these finite clauses. Whole D3 and snapshot_binding remain partial. Crucial constructor dependency: actual _red_seq_state invokes init_dfs_with_root before allocating graph dictionaries. The previous native-graph-first constructor corollary cannot be substituted for that actual order. Next sourceCallerInitDfsRootRun_snapshotReads must derive the six-field initial caller representation graph-independently; finite BackendStorageCore versions of the necessary native registration payload lemmas are justified solely by this exact source dependency. Do not invent a dummy graph or add SourceOuterMemory. Then transport through actual LNF/root-graph/tuple construction to remove the caller-loop initial read/invariant premises. Legal semantic labels, hierarchy/all17 mixed-history entries and whole-scope review remain. An offline rebuilt Jungle is not the live incremental caller.

Both changed targets passed first attempt under exact Lean4.35.0-rc3, one compiled module each with 309/436 exact cache hits. Two build logs/SHA, module/predecessor hashes, source binding, import/axiom registration and exact domain are retained. Full audit remains controller-owned after immutable capture; no ledger promotion. Original UF rejection witness and prepared/unapplied correction are preserved. D1/D2, accepted repair/caller correctness, totality, physical/cost claims, sorted rebuild semantics and both papers remain open. Goal active.

Exact next lemma/tactic: sourceCallerInitDfsRootRun_snapshotReads. Reuse sourceInitDfs_snapshotReads and original graph-independent core preservation; establish only necessary core registration payload lemmas for actual root registration before graph allocation, then frame the native return tuple. Follow with sourceRedSeqStateRun_registrationSnapshotState through actual LNF and root graph construction and the now-proved guarded loop.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
    with (f/name).open('a') as out:out.write('\n\n'+review)
for p in ['/tmp/lnf-caller-snapshot-register.py','/tmp/validate-caller-snapshot.py']:
    shutil.copyfile(p,a/(Path(p).name+'.md'))
print('Validated five constructed restore/caller snapshot roots, module/predecessor hashes, literal registration binding, import/axiom registration and evidence; Goal active.')
