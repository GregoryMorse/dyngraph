import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re
f=Path('lnf/formal');a=f/'witnesses/caller_retained_deletion_snapshot'
b=json.loads((f/'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
module='SourceCallerRetainedDeletionSnapshot'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{module}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==2
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
raw=Path('/tmp/lnf-retained-snapshot-register.log').read_bytes();(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
review='''# R01 turn207: actual retained caller snapshot/registration/restore

Exact claim/acceptance: sourceRedSeqStateRegistration_retainedDeletion_snapshotReads derives the SAME original six-part payload after full returned-true caller deletion. Native snapshot fields come from actual constructor/guarded registration/paired seed stages on the same caller heap. The full retained non-tree deletion theorem supplies the owned tree/clock frames and current joint memory; dfsSnapshotReads_treeClockFrames derives the actual six AFTER reads without requiring them as premises.

sourceRedSeqStateRegistration_retainedDeletion_snapshotRestore_rowDomain then composes the next actual DFS snapshot, native registration probe/history and six-part restore, using maintained storage from the current actual caller. Existing sourceDfsSnapshot_registrationRestore_rowDomain derives protected saved memory/contents through actual registrations and the restored domains/references. The theorem exposes original current reads, saved six-part contents, exact literal snapshot tuple, restored six-part reads, key presence iff virtual0 or original registered vertices, and valid referenced child/interval arrays containing the original rows. Array addresses after restore are derived, not assumed equal to pre-capture addresses. Neither saved-content certificates, desired AFTER reads/frames nor SourceOuterMemory are inputs.

Exact domain: actual root1 construction, guarded registration including repeats, injective Option-V labels virtual0/root1 with exact real-vertex scope/coverage, chronological paired graph seed stages, actual full caller deletion returned true with surviving semantic endpoint incidence. Later SourceDfsRegistrationHistory is the actual native Int registration probe followed by restore, not a claimed extra semantic-vertex API or full accepted caller. This finite composition retains the original payload across deletion/capture/probe/restore on the live caller tuple addresses. It does not substitute an offline rebuilt tuple for live d.

Whole statement/domain review: paper D3 deletion/non-adoption remains partial as a whole. The registered star has a decoded parent/clock representation; the missing insertion dependency is structural Jungle parent/pre/post correspondence on the live layout. Next sourceCallerInsertionRegisterLoop_registrationIntervalOrder strengthens native interval invariants with strict real-row disjointness, virtual-root bounds and distinct events, using exact registration clock data/frontier and induction through actual guards. That would support the missing Jungle rather than presume it. DFS Configuration validity for arbitrary seeded graph and accepted mixed histories remain separate; graph-only seed stages are not full accepted insertions. Whole snapshot_binding additionally requires shared rejection/rollback caller binding and graph rollback; this theorem does not claim them. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild and prepared/unapplied UF correction remain open. Original sources/proofs/witnesses/guards preserved; no whole ledger status promoted and Goal active.

Verification: Lean4.35.0-rc3 passed first focused check, one changed module compiled and 487 exact cache hits. Trusted Stop captures immutable sources; full audits remain controller-owned outside this turn.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for n in ['make-retained-snapshot.py','prepare-retained-snapshot-register.py','lnf-retained-snapshot-register.py','validate-retained-snapshot.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert results['focused_builds']==[{'log':'lnf-retained-snapshot-1.log','compiled':1,'exact_cache_hits':487}]
print('Two roots, actual caller snapshot domain, source/predecessor/module bindings and focused evidence validated; whole scopes partial.')
