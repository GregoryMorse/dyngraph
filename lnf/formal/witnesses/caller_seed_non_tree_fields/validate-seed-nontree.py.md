import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_seed_non_tree_fields'
b=json.loads((f/'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_SEED_OUTER_READS_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
roots=['LNF.Reducible.DfsD3.sourceRedSeqStateRegistration_seedNonTree_allFields']
assert b['proof_roots']==roots
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceCallerSeedNonTreeFields' in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for n in ['lnf-seed-nontree-1.log','lnf-nontree-register.log']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
review='''# R01 turn204: live seed graph removal and native non-tree deletion

Claim/acceptance: sourceRedSeqStateRegistration_seedNonTree_allFields composes actual root1 construction, guarded registration, exact semantic coverage and paired graph-add stages with a subsequent actual paired graph removal and literal DFS deletion. It derives the same layout/parent/tree/clock and actual seed caller environment, current graph adjacency precisely equal to the seeded edge list minus the removed pair, and SourceOuterMemory after the removal. Executing the literal deletion then preserves the semantic tree, every tree attribute and all subscript observations of every previously existing typed object. Existing interval and reverse-interval objects are included. The actual literal run is required, with arbitrary suffix excluded by the native guard; no unchanged AFTER premise or AFTER memory/reads certificate is input.

The native non-tree fact is derived, not supplied: actual registration gives every real vertex virtual-root parent, while both edge endpoints are real. The representation and graph bridge is the live caller tuple d, not the offline rebuild result. Existing sourceCallerEdgeRun_outerMemory and sourceDeletionLiteral_nativeNonTree_outerMemory/allFields are composed without altering their hypotheses or original checker/resource gates. One enum-branch simp correction was needed; both focused logs are retained.

Whole D3/domain review: This is a constructor/registration/paired-seed/removal branch, not a proof that paired graph-add stages are full accepted caller insertions. The registration star is not asserted to be a valid DFS Jungle for arbitrary seed edges. Insertion non-adoption still needs BEFORE Jungle parent/pre/post correspondence. Full returned-true caller deletion needs the LNF callback and root-protected cleanup; accepted mixed histories and semantic correctness remain open. The current theorem binds literal deletion to the environment derived before graph removal and proves its current observations; explicitly reevaluating the tuple and binding pred at the removed heap is the next chronological caller lemma. Startup controls and future local addresses remain parameters. Snapshot binding, D1/D2, repair/caller correctness, totality, physical/cost and sorted rebuild are separate residual scopes; original UF counterexample and prepared/unapplied correction retained. No paper ledger status promoted; Goal active.

Verification: Lean 4.35.0-rc3, one changed module compiled, 451 exact cache hits. Trusted Stop captures immutable sources; controller owns the full audit outside this turn.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for n in ['make-seed-nontree.py','prepare-nontree-register.py','lnf-nontree-register.py','validate-seed-nontree.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
print('Binding/module/predecessor/log/root/scope validation passed; whole scopes partial; Goal active.')
