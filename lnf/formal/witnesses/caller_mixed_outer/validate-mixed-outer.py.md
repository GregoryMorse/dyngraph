import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/caller_mixed_outer'
b=json.loads((f/'CALLER_MIXED_OUTER_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
assert set(b['checked_predecessors_sha256'])=={'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json'}
prior=json.loads((f/'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json').read_text())
for k in prior:
 if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerMixedOuterReads','SourceCallerMixedOuterJungle']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==3
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn217: mixed-history constructor bridge and whole-domain review

Exact finite claim/acceptance: actual root1 constructor, guarded registration, paired seeding, and chronological mixed retained caller runs derive all17 current hierarchy/interval/reverse/environment reads, native storage, final graph membership and structural Jungle correspondence. No AFTER reads, unchanged-state premise or SourceOuterMemory input is supplied. The constructor bridge derives its initial semantic child/parent payload from actual registration, and uses the general mixed-history theorem to preserve those payload contents while reconstructing fresh current native rows. Native storage is an output. Jungle correspondence follows original registered parent and interval shapes and functionality of current native arrays.

Exact domain: fixed semantic vertices with injective labels, virtual0/root1, registration coverage and converse exact scope. SourceRetainedMixedCalls currently permits actual rejected insertions (absent pair and root/current-incidence endpoint guards) and actual accepted non-tree deletions (surviving-incidence endpoint guards). Final graph edges follow chronological deletion filtering. Arbitrary seeds are permitted; structural Jungle correspondence does not assert seeded-graph valid Configuration. The registered tree remains registrationSourceParent. The previous general represented-tree mixed history theorem is preserved and has no constructor-star restriction.

Whole-D3 statement review: paper lines1165-1166 require every non-tree deletion and every insertion that the resulting Jungle does not adopt to preserve Jungle and all timestamps. Existing sourceInsertionLiteral_nonAdopting_allFields uses the actual resulting native parent read != source, proves active execution would adopt, and derives early-return preservation of every pre-existing object, tree attribute and subscript. This is stronger than merely assuming the source early guard; it has ordinary BEFORE representation and actual literal execution premises. Native non-tree deletion and complete retained non-tree caller deletion preservation are already proved. Their legal-history availability must not be confused with full constructor/caller-domain coverage.

Whole R01/snapshot review: these three roots close the current mixed-history constructor/native-read bridge only. The inductive history excludes accepted insertions, including non-adopting ones, and tree deletions. Existing generic literal and insertion callback adapters supply useful local transport but do not make this restricted history exhaustive. Thus no whole R01/D3/snapshot ledger status advances. Next exact lemma sourceRedSeqInsertionRun_acceptedNonAdopting_snapshotReads should compose actual accepted probe literal D3 with LNF apply frames and native snapshot preservation, using ordinary initial representation and the actual produced parent predicate; no desired AFTER snapshot may be an input. Then extend actual chronological history. General adopting/tree-deleting representation, D1/D2 valid Configuration/repair, caller verdict correctness, totality, physical/cost, sorted rebuild and unapplied UF correction remain distinct open clauses. Seeded-graph Configuration validity is not a prerequisite silently claimed by the structural Jungle theorem.

Verification: Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4. Both changed targets passed separately: all17 reads/native storage 1 compiled/470 exact cache hits; Jungle 1 compiled/471 exact cache hits. Three roots/imports and versioned frozen-source binding registered for trusted capture/controller audit. Existing proofs, counterexamples and originals retained; no full audit or resource/checker changes. Goal remains active/incomplete.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
 with (f/name).open('a') as out:out.write('\n\n'+review)
for src,dest in [('/tmp/lnf-mixed-outer-register.log','REGISTRATION.log.md'),('/tmp/lnf-mixed-outer-chain.log','VERSIONED_BINDING.log.md')]:
 raw=Path(src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-mixed-outer-reads.py','make-mixed-outer-jungle.py','prepare-mixed-outer-register.py','lnf-mixed-outer-register.py','fix-mixed-outer-chain.py','validate-mixed-outer.py']:
 raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Three roots, mixed-history all17/Jungle, retained-mixed frozen predecessor, focused evidence and exact whole-domain review validated. Whole scopes partial.')
