import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_sweep_disjoint_set_rows';source=f/'LNF/Reducible/SourceUfSweepDisjointSetRows.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_dsu_rows_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_SWEEP_DSU_ROWS_SOURCE_BINDING.json').read_bytes()
names=['sourceUfSweep_disjointSetRows'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfSweepDisjointSetRows' in (f/'LNF.lean').read_text()
review='''# R01 turn262: actual UF sweep DSU initial rows

Exact claim: sourceUfSweep_disjointSetRows derives the initial forest content
domain from actual pred.keys()/DisjointSet initialization: entries are absent
exactly for keys absent from that actual finite key list. Every present value
is an item reference whose native value is the dictionary key, parent is itself,
and rank is zero. Repeated input keys allowed; no uniqueness assumption.

Domain: only actual SourceUfSweepDsuCallRun. Generic loop lemma takes ordinary
BEFORE forest dictionary typing, receiver field and previously valid entries;
all are derived from actual empty allocation and field assignment in constructor.
No desired AFTER contents/frame/domain/ownership or SourceOuterMemory premise.
The domain is the actual call-state predecessor key iteration list, not an
assumed semantic vertex universe. Exact final key iteration order is existential.
Key-list completeness and chronological equality with seed-state keys remain.

Proof: sourceOfflineDsuItemRun native value/parent/rank writes derive all three
reads. Existing-object frames transport prior valid item attributes through new
item allocation. Actual dictionary write transports all item attributes and
updates the single forest entry. Induction over actual InitItemsRun composes
pointwise absence and item predicates, including repeated keys and overwrite.
The constructor starts with an empty typed forest and no valid-entry obligation;
actual field assignment frames the dictionary and derives receiver forest read.
At public boundary the pred dictionary read supplies the exact actual key list.
This is a general kernel proof, not a finite replay or new run-result oracle.

Acceptance: focused Lean4.35.0-rc3 target passed, 1 compiled/526 exact cache hits.
First attempt had decide free-variable restriction and unresolved heap placeholder;
second uses simplification and explicit actual states. Failed source/log retained.
One root registered for trusted capture/controller audit. Finite leaf reuses the
unchanged DSU call/constructor AST binding and prior seed binding; hashes check
before/after through that reused chain. Recursive prefix gate remains pending the
preserved256MiB failures. No runtime/checker/guard/cap change or row promotion.

Next sourceUfSweep_seedDsuPrefix derives predecessor dictionary equality through
both fresh constant comprehensions and zero writes, composes the actual DSU call
with that seed, and preserves seeded rows while identifying SAME original keys.
Then sweep loop/results/rebuild counters, chronological initializer/caller
histories, scratch/layout and other rejection paths remain. Whole D3 still needs
all jungle/tree, interval and reverse fields/current semantic-node correspondence.
R01/snapshot_binding partial; D1/D2, repair/caller, totality, physical/cost separate.
Both papers incomplete; correction prepared/unapplied, general restoration false;
Goal active. Prior proofs, original/prepared sources and witness preserved.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_sweep_dsu_rows_binding.py',f/'UF_SWEEP_DSU_ROWS_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-dsu-rows-registration.py','lnf-uf-dsu-rows-register.py','lnf-uf-dsu-rows-register.log','validate-uf-dsu-rows.py','SourceUfSweepDisjointSetRows.failed1.lean','lnf-uf-sweep-disjoint-set-rows-1.log']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,526)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: general DSU initialization content domain and value/self-parent/rank-zero invariant; root registered; finite binding/evidence hashes checked. Chronological composition, recursive gate and whole D3 remain open. Goal active.')
