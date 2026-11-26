import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_sweep_outer';source=f/'LNF/Reducible/SourceUfSweepOuter.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_outer_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_SWEEP_OUTER_SOURCE_BINDING.json').read_bytes()
names=['sourceUfSweep_outerRunMemory','sourceUfSweep_traversalMemory'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfSweepOuter' in (f/'LNF.lean').read_text()
review='''# R01 turn266: actual UF outer traversal, parent writes and ordered unions

Exact claim: sourceUfSweep_outerRunMemory derives private-memory closure through
actual reverse-index traversal, current-heap head read/skip, exact UF header,
actual body enumeration and native loopParent[z]=w followed by ordered lp.union.
Includes normal completion and ValueError escape. sourceUfSweep_traversalMemory
immediately composes SAME actual seed/DSU prefix, deriving original-state freshness
of parents/types/lp/forest from ordinary BEFORE StorageLive.

Domain: general outer root uses BEFORE SourceOfflinePrivateMemory and original
parents/types/lp freshness. Traversal root has ordinary BEFORE StorageLive and
actual chronological run only. Native reverse dictionary key order is reversed;
head and skip guards read current heap at each step; body enumeration follows
successful header; parent write precedes ordered union on the same heap/owners.
Induction on actual union rows and outer run reuses native dictionary-write,
ordered-union and exact UF-header private-closure lemmas. Rejection exits directly
from header, without executing remaining union rows or traversal. False models
raise ValueError, never a boolean source return. No AFTER state/frame/content/
ownership/domain equality assumption, SourceOuterMemory or semantic oracle.

Acceptance: first focused Lean4.35.0-rc3 build passed: 1 compiled/530 exact cache
hits. Two roots registered for trusted checkpoint/controller audit. Finite binding
reuses unchanged exact UF header leaf, checks original/prepared actual reverse
for-loop target/iterator, head/skip statements, exact union-body AST including True,
actual graph.py union template, hashes before/after and unmodeled return AST.
General induction, not finite replay. No source/checker/resource change and no
whole ledger row advance. Recursive source gate remains pending preserved256MiB
failures; finite leaf cannot discharge it. Originals and UF witness preserved.

Next sourceUfSweep_returnMemory binds the actual normal-path return tuple and
caller storage preservation, then rebuild receiver result fields/counters.
Chronological fixed-vertex callers/initializer histories, other rejection paths,
current jungle/tree/interval/reverse and semantic-node correspondence, semantic
loop correctness remain. D3/R01/snapshot_binding partial. D1/D2, repair/caller,
totality, physical/cost and both papers incomplete. Correction prepared/unapplied;
general_restoration_proved=false. Goal active; all existing proof gates retained.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_sweep_outer_binding.py',f/'UF_SWEEP_OUTER_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-outer-registration.py','lnf-uf-outer-register.py','lnf-uf-outer-register.log','validate-uf-outer.py']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,530)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual UF outer traversal/parent writes/ordered unions and chronological prefix composition; two roots registered, finite binding/evidence hashes checked. Return/rebuild, recursive gate and whole D3 remain open. Goal active.')
