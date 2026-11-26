import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re
f=Path('lnf/formal');a=f/'witnesses/caller_registration_interval_order'
b=json.loads((f/'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_RETAINED_DELETION_SNAPSHOT_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
module='SourceCallerRegistrationIntervalOrder'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{module}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==10
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
raw=Path('/tmp/lnf-interval-register.log').read_bytes();(a/'REGISTRATION.log.md').write_bytes(raw)
(a/'REGISTRATION.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  REGISTRATION.log.md\n')
review='''# R01 turn209: native registration interval order

Exact claim and acceptance: sourceCallerInsertionRegisterLoop_registrationIntervalOrder strengthens the existing six-read/domain, consistency, unique-child, parent-root, child-value and natural-clock invariants with SnapshotIntervalOrder. The virtual row is [1,ending], with ending>1. Every present nonvirtual integer interval [low,high] satisfies 1<low<high<ending. Distinct nonvirtual rows are strictly disjoint. Natural row types inherited from SnapshotClockShape make this a property of every actual interval row, not merely a conditional property of well-typed rows.

Pure registration updates place the new row at [ending,ending+1] and extend the virtual row to [1,ending+2]. Earlier rows remain strictly below ending. The actual-step theorem derives these exact updates from sourceCallerAddNodeDfs_clockData and native snapshot read functionality. Graph registration and LNF writes transport actual six-read payloads using existing owned-tree and clock frames. Induction handles the real fresh/present guards, including repeated labels. sourceRedSeqStateRegistration_registrationIntervalOrder derives the strengthened result from the actual root constructor and guarded loop, with no AFTER payload or SourceOuterMemory premise. All original proofs are preserved.

Exact domain: nonzero native root and nonzero registration labels. Fresh guards derive label absence; present guards derive existing membership. The constructor theorem derives its starting payload rather than requiring a desired interval ordering. This finite initialization support supplies a future representation for fixed-vertex edge updates; it does not prove accepted mixed edge histories or Configuration DFS-validity for arbitrary graph seeds.

Whole statement/domain review: D3 and snapshot_binding stay partial. Next sourceRegistrationIntervals_jungle must combine these disjoint natural intervals with the derived registration-star parents and exact semantic label scope to construct Jungle and prove live parent/pre/post correspondence. Only then compose the existing actual literal non-adopting insertion field-preservation result. No offline rebuild tuple may replace live caller d. Shared rejection caller/graph rollback, accepted mixed histories, D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild and prepared/unapplied UF correction remain open. Both papers and Goal remain incomplete. No whole ledger status advances on this finite clause.

Verification: first focused check passed under Lean4.35.0-rc3, one changed module compiled with 449 exact cache hits. Ten roots are registered for trusted source capture and controller-owned audit outside the model turn. No full audit was manually run and no checker/resource guard changed.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for n in ['make-interval-order.py','prepare-interval-register.py','lnf-interval-register.py','validate-interval-order.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert results['focused_builds']==[{'log':'lnf-interval-order-1.log','compiled':1,'exact_cache_hits':449}]
print('Ten roots, unchanged native source bindings, interval scope and focused evidence validated; whole scopes partial.')
