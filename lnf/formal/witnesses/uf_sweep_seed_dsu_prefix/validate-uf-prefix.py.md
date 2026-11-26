import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_sweep_seed_dsu_prefix';source=f/'LNF/Reducible/SourceUfSweepSeedDsuPrefix.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_prefix_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_SWEEP_PREFIX_SOURCE_BINDING.json').read_bytes()
names=['sourceUfSweep_seedDsuPrefix'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfSweepSeedDsuPrefix' in (f/'LNF.lean').read_text()
review='''# R01 turn263: chronological UF sweep seed/DSU prefix

Exact claim: sourceUfSweep_seedDsuPrefix derives the first-four-statement endpoint
from one chronological actual run: maintained backend storage and predecessor
registry, native lp forest reference, SAME original predecessor dictionary,
parent/type zero-valued contents on original keys union {0}, exact initial DSU
forest domain on original keys and all initial item value/self-parent/rank-zero.

Domain: ordinary BEFORE maintained backend storage and predecessor registry,
plus actual SourceUfSweepSeedDsuPrefixRun (seed then constructor at its endpoint).
No desired AFTER reads/frame/domain equality, unchanged predecessor assumption,
SourceOuterMemory or result oracle. Repeated key lists allowed. The content domain
is actual predecessor iteration list; semantic vertex completeness and exact final
iteration order/physical iterator behavior remain separate caller/source gates.

Proof: induction on actual constant native-row writes frames any other address.
Freshness of each actual empty-dictionary allocation proves every prior object
address differs from its target. Thus predecessor object survives each constant
comprehension. Both zero-write target separations also follow actual freshness;
composed native-write address frames derive unchanged predecessor dictionary.
Existing seed theorem yields endpoint storage/registry and both row contents.
Existing DSU constructor theorem frames these prior dictionaries; existing item
loop theorem derives DSU domain/fields. Equality of actual dictionary objects
identifies constructor keys with SAME original keys, never an input equality.

Acceptance: focused Lean4.35.0-rc3 passed, 1 compiled/527 exact cache hits. First
attempt used reserved prefix keyword as case name; second exposed eliminated
witness names after substitution; third uses surviving witnesses. Both failed
sources/logs preserved. One root registered for trusted capture/controller audit.
Finite source leaf reuses unchanged seed/constructor/row bindings and checks the
first four original/prepared sweep AST statements, source hashes before/after,
and remaining suffix hashes. Recursive gate pending preserved256MiB failures;
finite leaf does not clear it. No runtime/checker/guard/cap change or row promotion.

Next sourceUfSweep_seedDsuPrivateMemory derives private closure and original-state
freshness of parent/type/lp/forest through SAME prefix. This is necessary before
including UF parent/type mutations in whole caller frame. Existing offline outer
model omits UF parent/type writes; it cannot certify the whole actual UF sweep.
Then bind full sweep/results/rebuild counters, chronological initializer/caller
histories, scratch/DSU layout and other rejection paths. D3 still needs every
jungle/tree, interval/reverse field and current semantic-node correspondence.
R01/snapshot_binding partial; D1/D2, repair/caller, totality and physical/cost
separate; both papers incomplete. Correction prepared/unapplied, general
restoration false; Goal active. Prior proofs, frozen sources and witness retained.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_sweep_prefix_binding.py',f/'UF_SWEEP_PREFIX_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-prefix-registration.py','lnf-uf-prefix-register.py','lnf-uf-prefix-register.log','validate-uf-prefix.py','SourceUfSweepSeedDsuPrefix.failed1.lean','lnf-uf-sweep-seed-dsu-prefix-1.log','SourceUfSweepSeedDsuPrefix.failed2.lean','lnf-uf-sweep-seed-dsu-prefix-2.log']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,527)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: chronological UF seed/constructor original-key domain composition and retained rows/DSU fields; root registered; finite source binding/evidence hashes checked. Actual UF sweep, private-origin closure, recursive gate and whole D3 remain open. Goal active.')
