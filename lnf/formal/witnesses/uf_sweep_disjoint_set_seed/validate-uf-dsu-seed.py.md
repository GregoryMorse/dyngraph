import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_sweep_disjoint_set_seed';source=f/'LNF/Reducible/SourceUfSweepDisjointSetSeed.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_dsu_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_SWEEP_DSU_SOURCE_BINDING.json').read_bytes()
names=['sourceUfSweep_disjointSetSeed','sourceUfSweep_disjointSetSeed_rows'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfSweepDisjointSetSeed' in (f/'LNF.lean').read_text()
review='''# R01 turn261: actual UF sweep DSU constructor

Exact claim: actual graph.DisjointSet(pred.keys()) produces a fresh lp receiver
and forest, retains its native djs_forest reference, and preserves all prior
objects, predecessor registry/dictionary and maintained backend storage.
The row corollary preserves both previously seeded parent/type dictionaries.

Domain: ordinary BEFORE maintained storage and predecessor registry plus actual
SourceUfSweepDsuCallRun. The call reads current predecessor dictionary keys and
executes existing SourceOfflineDsuConstructorRun, which allocates self and
forest, assigns the field, and executes actual item initialization/writes.
The row corollary additionally uses ordinary BEFORE dictionary reads. No AFTER
contents, storage, unchanged frame, key equality or SourceOuterMemory premise.
The actual constructor uses its ordinary non-None iterable path. Logical private
roles are those of the existing constructor; no old object is retagged.

Proof: induction over actual item initialization retains the receiver forest
field through existing item and native dictionary-write attribute frames.
Existing constructor memory derives prior object/owner preservation. Existing
caller-storage transport derives backend and predecessor registry after the
call. Existing receiver-owner theorem derives lp ownership; closure plus actual
field read derives forest freshness. Prior row reads transport along the derived
object frame. Actual call-state predecessor dictionary and constructor key list
are retained together, without assuming a desired result key domain.

Acceptance: changed target passed Lean4.35.0-rc3, 1 compiled/525 exact cache hits.
First attempt exposed an unresolved intermediate heap placeholder; the repair
names actual transition states. Failed source/log retained. Two roots registered
for trusted controller capture/audit. Finite leaf checks original/prepared actual
call AST and graph.py constructor/item constructor ASTs; whole source hashes
match before/after. Reuses prior seed binding unchanged; records unmodeled sweep
suffix. It does not discharge the preserved recursive256MiB source gate.

Residual: sourceUfSweep_disjointSetRows must derive per-key forest entries and
item value/key, parent/self and rank/zero from actual initialization induction.
Current theorem reads actual call-state keys; equality to earlier seed-state keys
requires chronological prefix composition. No full DSU correctness or sweep loop
result is claimed. Then sweep loop/results, rebuild counters, chronological
initializer/caller histories, scratch/layout and other rejection paths remain.
Whole D3 still needs all jungle/tree, interval and reverse fields plus current
semantic-node correspondence. D1/D2, accepted repair/caller, totality and physical/
cost separate; both papers partial. Correction prepared/unapplied, general
restoration false; Goal active. No runtime/checker/guard/cap change or row promotion.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_sweep_dsu_binding.py',f/'UF_SWEEP_DSU_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-dsu-seed.py','prepare-uf-dsu-registration.py','lnf-uf-dsu-seed-register.py','lnf-uf-dsu-seed-register.log','validate-uf-dsu-seed.py','SourceUfSweepDisjointSetSeed.failed1.lean','lnf-uf-sweep-disjoint-set-seed-1.log']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,525)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual DSU constructor receiver/forest and retained prior rows; two roots registered; finite source scope and evidence hashes checked. Per-key DSU rows, chronological composition, recursive binding and whole D3 remain open. Goal active.')
