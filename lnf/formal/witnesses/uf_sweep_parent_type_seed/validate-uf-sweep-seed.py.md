import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_sweep_parent_type_seed';source=f/'LNF/Reducible/SourceUfSweepParentTypeSeed.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_seed_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_SWEEP_SEED_SOURCE_BINDING.json').read_bytes()
names=['sourceUfSweep_parentTypeSeed'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfSweepParentTypeSeed' in (f/'LNF.lean').read_text()
review='''# R01 turn260: actual UF sweep parent/type seed

Exact claim: sourceUfSweep_parentTypeSeed derives both initial dictionaries
with exactly zero-valued rows on predecessor iteration keys union {0}, absent
elsewhere, through actual two comprehensions followed by both zero overrides.
It preserves MaintainedBackendStorage and predecessor GraphCellRegistry.

Domain: ordinary BEFORE maintained backend storage and predecessor registry,
plus actual SourceUfSweepParentTypeSeedRun. Each comprehension independently
reads the actual current predecessor dictionary and obtains its key order;
allocates a fresh empty dictionary, then executes native ordered writes.
The second read's key domain is NOT assumed equal to the first. No AFTER
contents, unchanged graph/domain/storage frame or SourceOuterMemory premise.
NONHEADER=0 is bound to lnf_common.py. Logical role privateStorage0 is assigned
on fresh allocation; existing owners are never retagged. Same logical role
on both dictionaries does not imply aliasing; actual freshness derives separation.

Proof: induction on constant-row native write loop derives exact entries
from arbitrary starting dictionary, without unique-key assumptions. A second
induction embeds actual writes into existing maintained backend history;
actual target typing/ownership are derived at each write. Native freshness
and dictionary address frames preserve all previously owned objects other
than the newly allocated target. This frames predecessor dictionary through
first comprehension, deriving second key order from SAME actual predecessor
object. Fresh type allocation frames completed parent dictionary and derives
parent/type separation. Actual zero writes yield union-with-zero pointwise
contents, including zero already present and repeated iteration keys. Full
actual history reuses maintained storage and other-graph registry transport.

Scope limits: contents domain is actual predecessor iteration key list, not
an assumed semantic vertex universe. Key list completeness/uniqueness, exact
result iteration order and concrete physical iteration binding remain separate
caller/source gates. No restriction on represented key list is imposed here.
No DSU allocation, find/union, sweep loop or result correctness is assumed.
This is necessary initialization support for the original full UF caller path,
not the D3 early-guard conclusion or a universal rollback theorem.

Acceptance: pinned Lean4.35.0-rc3 focused target passed, 1 compiled/524 exact
cache hits. First attempt had an unused unconstrained declaration and unknown
convert tactic; second uses direct owner transport and explicit function
equalities; third supplies final history backend parameters, fourth
names final dictionary key-order witnesses; fifth qualifies Value.integer
in function equalities. All failed sources/logs preserved. One root registered for controller
audit. Finite binding checks original/prepared first three sweep statements
and native NONHEADER definition, retains source hashes before/after, and reuses
unchanged prior call binding. It records all unmodeled sweep suffix AST hashes.
Recursive source gate pending preserved256MiB failures; finite leaf cannot clear
it. No runtime correction, full audit, checker/resource change or row promotion.

Next sourceUfSweep_disjointSetSeed binds actual graph.DisjointSet(pred.keys())
and derives lp/forest from preserved predecessor keys using existing SourceOfflineDsuConstructorRun and
sourceOfflineDsuConstructorRun_memory, plus forest lemmas. Sweep loop/results, rebuild counters, initializer ownership, chronological
fixed-vertex histories, scratch/DSU layout and other rejection paths remain.
Whole D3 still needs every jungle/tree, interval and reverse field plus current
semantic-node correspondence. R01/snapshot_binding partial. D1/D2, accepted
repair/caller, totality, physical/cost and both papers incomplete. Goal active;
correction prepared_unapplied/general_restoration_proved=false; prior roots,
witnesses and frozen original/prepared sources/guards preserved.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for p in [source,f/'source_uf_sweep_seed_binding.py',f/'UF_SWEEP_SEED_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['fix-uf-sweep-seed.py','prepare-uf-sweep-seed-registration.py','lnf-uf-sweep-seed-register.py','lnf-uf-sweep-seed-register.log','validate-uf-sweep-seed.py','SourceUfSweepParentTypeSeed-attempt1.lean','lnf-uf-sweep-parent-type-seed-1.log','SourceUfSweepParentTypeSeed-attempt2.lean','lnf-uf-sweep-parent-type-seed-2.log','SourceUfSweepParentTypeSeed-attempt3.lean','lnf-uf-sweep-parent-type-seed-3.log','SourceUfSweepParentTypeSeed-attempt4.lean','lnf-uf-sweep-parent-type-seed-4.log']]:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,524)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual UF parent/type seed, registered Lean root, exact domains/evidence hashes and finite prefix binding. DSU/sweep execution, whole D3 and recursive binding remain open; Goal active.')
