import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re
f=Path('lnf/formal');a=f/'witnesses/caller_registration_jungle'
b=json.loads((f/'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_REGISTRATION_INTERVAL_ORDER_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceRegistrationJungle','SourceCallerSeedOuterJungle','SourceCallerSeedNonAdoptingFields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==6
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for src,dest in [('/tmp/lnf-jungle-register.log','REGISTRATION.log.md'),('/tmp/lnf-registration-jungle-1.log','FAILED_SYNTAX.log.md')]:
    raw=Path(src).read_bytes();(a/dest).write_bytes(raw)
    (a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
review='''# R01 turn210: live registered Jungle and literal non-adoption

Exact claim and acceptance: registrationStar_reach characterizes all walks in the star parent relation, and registrationStar_jungle proves every Jungle law from valid natural intervals, strict virtual enclosure and strict sibling disjointness. This includes all injectivity/event-distinctness/laminarity, parent descent, spanning and ancestry-interval equivalence laws; no Jungle law is assumed as a certificate. sourceRegistrationIntervals_jungle derives these interval premises from SnapshotOrderedClockShape and actual registered domains, with injective exact semantic labels. Native reverse readings remain bound.

sourceRedSeqStateRegistration_jungle derives the native six-field payload/invariant, exact semantic scope and Jungle parent/pre/post/reverse readings from the actual constructor/guarded registration. The native parent dictionary is decoded using the existing root-shape theorem; no semantic parent mapping or AFTER reads are assumed.

sourceRedSeqStateRegistration_seedOuterJungle transports actual six reads through paired seed stages and reuses the previous all17/current-memory bridge. Native interval cell functionality proves that the live caller clocks equal the derived Jungle clocks; the real native parent dictionary agrees with jungleSourceParent. Tuple addresses, semantic labels, graph and exact seeded edges remain aligned. The derived SourceOuterMemory is an output, never a premise.

sourceRedSeqStateRegistration_seedNonAdopting_allFields composes the existing literal insertion theorem on this actual heap/environment/layout. Under the exact produced native non-adoption inequality, every original object is unchanged; consequently every treeFields attribute and every typed original object's subscript observation is unchanged, including all native child/parent/interval/reverse contents. No unchanged AFTER payload, frame or source memory is a premise. This is a general kernel proof over the specified actual histories, not replay evidence.

Whole D3 statement/domain review: finite support has closed constructed retained non-tree deletion and literal non-adopting insertion all-field preservation. Native registration describes the structural virtual-root star. It is not a proof that arbitrary seed graph edges satisfy Configuration DFS-validity. Paired seed stages are chronological graph mutations, not asserted accepted complete caller insertions. Next sourceRedSeqStateRegistration_seedInsertion_callerEnvironment must bind the caller paired-add prefix and literal call environment using existing graph-mutation/outer-memory and environment lemmas. Arbitrary accepted mixed histories, complete caller rejection/graph rollback and exact whole-D3 domain remain unclosed. Whole snapshot_binding also needs shared rejection/caller snapshot rollback. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild and prepared/unapplied UF correction are separate residuals. No ledger whole-status promotion or Goal completion.

Verification: Lean4.35.0-rc3, three changed targets passed with one compile each and 451/453/454 exact cache hits. The first Jungle attempt had a structure-literal syntax error; its failed log and source generator/fix are preserved. No admission/source/resource check changed. Six roots registered for trusted immutable capture and controller-owned full audit outside the turn.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for n in ['make-registration-jungle.py','extend-registration-jungle.py','make-seed-jungle.py','make-seed-nonadopting.py','prepare-jungle-register.py','lnf-jungle-register.py','validate-registration-jungle.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert len(results['focused_builds'])==3
print('Six roots, live Jungle correspondence, non-adoption scope and unchanged source bindings validated; whole scopes partial.')
