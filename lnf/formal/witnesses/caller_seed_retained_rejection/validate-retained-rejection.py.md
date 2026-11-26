import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/caller_seed_retained_rejection'
b=json.loads((f/'CALLER_SEED_RETAINED_REJECTION_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerRetainedRejection','SourceCallerSeedRetainedRejection']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==3
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn212: complete retained-endpoint rejected caller

Exact finite claim and acceptance: full actual returned-false insertion caller on fixed existing semantic vertices, with BEFORE edge absence and root-or-original-incidence at each endpoint, restores all six native saved payloads through actual registration, paired add, failed probe, six-part restore, crosscheck, paired withdrawal and endpoint cleanup. Native cleanup decisions are derived, not assumed. Both incoming and outgoing BEFORE incidence are allowed; the generic theorem also handles self pairs and repeated endpoint occurrences.

sourceCallerInsertionCleanupLoop_asRootDeletion is an induction on the actual insertion cleanup loop. Its guards and source body are definitionally identical to deletion cleanup with literal root1. This reuses the existing nonisolated cleanup theorem without constructing a separate outgoing-incidence guard calculus.

sourceRedSeqInsertionRun_retainedRejectedOriginalData takes meaningful BEFORE memory, presence, absence and incidence. Existing key presence makes actual registration an identity. The proved rollback restores dictionary objects and native memberships; owned native incident cells therefore still witness nonisolation after withdrawal. Actual cleanup must skip, so the final returned-false heap has the same six payloads as the actual original heap, the tree object/LNF frame, both graph dictionaries and every originally owned graph set membership. No assumed unchanged AFTER state or supplied guard/frame certificate appears.

sourceRedSeqStateRegistration_rejectedInsertion_retainedCleanup_snapshotReads derives those native premises from actual root1 construction, guarded registration, injective virtual0/root1 labels, exact semantic vertex coverage and paired seed stages. Original semantic incidence is converted to native incident cells using the existing reciprocal graph domain; original semantic edge absence derives both native absence tests. Two snapshot views of the same BEFORE heap have equal child and interval functions, proved with the existing data-uniqueness lemma. Thus the full returned-false caller also restores exact child/interval domains (key0 or original vertices) and valid row references with original row values. No row-address identity is asserted. The six saved payloads are jointly witnessed by native reads both BEFORE and AFTER; this is universal kernel reasoning, not finite replay.

Whole D3 statement/domain review: the paper D3 at reducibleloopnestingforest.tex:1165 requires all jungle/timestamps unchanged for non-tree deletion and resulting non-adoption insertion. Existing literal proofs cover those native guards/outcomes, and the previous constructed bridge binds all17 reads to the registered-star structural Jungle. This batch closes a complete rejected caller in the stated fixed-vertex incidence domain, supporting snapshot_binding; it does not turn arbitrary paired seeds into accepted caller histories or prove Configuration validity for an arbitrary seed graph. Post-rejection semantic graph input readings must next be derived from current registries/dictionary identity/restored memberships before composing chronological caller histories. Arbitrary accepted/mixed histories, full all17 induction and whole-D3 domain closure remain open. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, prepared/unapplied UF correction and both papers remain separate open scopes. No whole status promotion; Goal active.

Verification: Lean4.35.0-rc3 exact commit470d5ce1400764999581fd26d5d72b00d990b0f4. Generic retained rejection passed first check (1 compiled/329 exact cache hits). Constructor composition passed after two final equality witnesses became rfl (1 compiled/461 hits); failed log retained. Three roots/imports and versioned frozen-source binding registered for trusted immutable capture; controller owns full audit outside the turn. All original guards/resources preserved.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for src,dest in [('/tmp/lnf-retained-rejection-register.log','REGISTRATION.log.md'),('/tmp/lnf-seed-retained-rejection-1.log','FAILED_ROW_EQUALITIES.log.md')]:
    raw=Path(src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-retained-rejection.py','make-seed-retained-rejection.py','fix-seed-retained-rejection.py','prepare-retained-rejection-register.py','lnf-retained-rejection-register.py','validate-retained-rejection.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Three roots, full retained-endpoint rejection scope, frozen-source chain and focused evidence validated; whole scopes remain partial.')
