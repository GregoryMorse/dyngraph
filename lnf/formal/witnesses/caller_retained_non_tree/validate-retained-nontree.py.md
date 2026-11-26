import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,re
f=Path('lnf/formal');a=f/'witnesses/caller_retained_non_tree'
b=json.loads((f/'CALLER_RETAINED_NON_TREE_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerRetainedNonTreeFields','SourceCallerSeedRetainedDeletion']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==5
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for n in ['lnf-retained-nontree-1.log','lnf-retained-register.log']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
review='''# R01 turn206: full retained non-tree caller and constructed binding

Exact claim and acceptance: general sourceRedSeqDeletionRun_retainedNonTree_fields proves complete returned-true caller tree and clock preservation and exact semantic graph edge removal. Cleanup is derived to skip both endpoints from BEFORE surviving native incidence, actual paired removal and binder graph frames. No Configuration, unchanged AFTER state/owners/reads or SourceOuterMemory premise. General inputs are ordinary BEFORE joint caller memory, graph domain/reads, decoded hierarchy and native non-tree inequality. The full actual SourceRedSeqDeletionRun is required.

SurvivingSemanticIncidence means that each endpoint is the protected caller root or is incident to an actual BEFORE edge other than the removed ordered pair. sourceCallerGraphInputReads_survivingIncidence derives native incidence from that semantic condition: outgoing edges use encoded successor sets; incoming edges derive actual predecessor membership by reciprocal graph-domain binding. Injective labels transport pair inequality. sourceCallerEdgeRun_clockPayloadFrame and sourceGraphPayloadFrame_retainedIncidence expose the finite frames needed to compose removal/binder/cleanup without the old Configuration premise; their proofs reuse the existing native-edit, ownership and graph frame lemmas. Original private helper proofs and all prior results remain unchanged.

sourceRedSeqStateRegistration_seedRetainedDeletion_fields supplies BEFORE live caller memory, graph domain/reads and decoded hierarchy from actual root1 constructor, guarded registration including repeats and chronological paired graph seed stages, deriving the non-tree inequality from the actual virtual-root star parent. Under semantic surviving incidence it composes the full returned-true caller result, exact remaining seeded edges, represented hierarchy, every tree attribute and all subscripts in owned tree/clock payload regions. No desired AFTER observations or initial semantic correctness certificate.

Whole D3/domain review: paper reducibleloopnestingforest.tex1165-1166 states that non-tree deletion and insertion the jungle does not adopt leave jungle/timestamps unchanged. This batch closes caller cleanup under explicit fixed-vertex surviving incidence; it does not pretend cleanup is inert when a real endpoint becomes isolated. That separate node-removal API can alter fields. Registration star is not asserted to be a DFS Jungle for arbitrary seeded graphs; paired seed graph stages are not full accepted DFS/LNF insertions. Insertion non-adoption still needs BEFORE Jungle parent/pre/post correspondence, and accepted mixed histories/semantic correctness remain open. Thus whole D3 and snapshot_binding remain partial, not promoted. Snapshot binding is next, composing six derived saved reads through these full caller frames and actual capture/registration/restore. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild and prepared/unapplied UF correction remain separate. Original UF witness/source editions/proofs/guards retained; Goal active.

Verification: Lean4.35.0-rc3 passed, two changed modules compiled, 453 exact cache hits. One local equality-substitution tactic fix; both logs retained. Trusted Stop captures immutable sources and controller owns the full audit outside this model turn.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for n in ['make-retained-nontree.py','prepare-retained-register.py','lnf-retained-register.py','validate-retained-nontree.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert results['focused_builds']==[{'log':'lnf-retained-nontree-2.log','compiled':2,'exact_cache_hits':453}]
print('Five roots, native/semantic scope, module/predecessor/source bindings and focused evidence validated; whole rows partial.')
