import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_sweep_prefix_private_memory';source=f/'LNF/Reducible/SourceUfSweepSeedDsuPrivateMemory.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_prefix_memory_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_SWEEP_PREFIX_MEMORY_SOURCE_BINDING.json').read_bytes()
names=['sourceUfSweep_seedDsuPrivateMemory'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfSweepSeedDsuPrivateMemory' in (f/'LNF.lean').read_text()
review='''# R01 turn264: UF prefix original-state private closure

Exact claim: sourceUfSweep_seedDsuPrivateMemory derives SourceOfflinePrivateMemory
relative to the original chronological prefix state, plus original-state freshness
of parent dictionary, type dictionary, lp receiver and forest addresses. Existing
objects/owners survive, state remains storage-live and all new attribute/dictionary
reference values point to original-state fresh addresses.

Domain: ordinary BEFORE StorageLive plus actual SourceUfSweepSeedDsuPrefixRun.
No AFTER private-memory/frame/content/owner/closure input, no freshness premise
at the public boundary and no SourceOuterMemory or oracle. Generic helper uses
BEFORE memory and native value freshness; empty allocations and integer zero
derive these at the actual seed. Arbitrary finite/repeated predecessor key lists;
no semantic vertex-domain completeness, exact iteration order or physical claim.

Proof: induction over actual UfConstantRowsRun composes native dictionary writes
on an origin-fresh target. Native empty allocation derives private closure and
origin freshness. Two actual constant comprehensions and zero overrides compose
from the SAME original state. Existing DSU constructor memory extends this memory,
without restarting origin at the seeded state, and derives lp freshness. Actual
self/forest allocations derive forest original-state freshness. No heap retagging,
AFTER observation premise or finite replay stands in for this general induction.

Acceptance: focused Lean4.35.0-rc3 passed, 1 compiled/528 exact cache hits. First
attempt exposed over-eager OwnedHeap inference for the second zero write; second
names actual intermediate states and the post-parent-zero heap. Failed source/log
retained. One root registered for trusted capture/controller audit. Finite binding
reuses unchanged chronological prefix/seed/constructor leaves with original/prepared
source hashes before/after; it cannot clear recursive prefix gate pending preserved
256MiB failures. No runtime/checker/guard/cap change or whole-row promotion.

Next sourceUfSweep_headerRunMemory binds actual worklist comprehension, SELF
removal and type write, nonempty REDUCIBLE type write and actual work loop. Reuse
existing find/seed/work-loop memory from BEFORE private memory and prefix-derived
fresh lp/types; actual allocations derive body/work scratch freshness. Existing
offline HeaderRun omits UF type writes, so is not full UF sweep proof. Then bind
actual loopParent writes/ordered union, outer traversal/results/rebuild counters,
chronological initializer/fixed-vertex caller histories and other rejection paths.
Whole D3 still needs all jungle/tree/interval/reverse fields and current semantic
node correspondence. R01/snapshot_binding partial; D1/D2, accepted repair/caller,
totality and physical/cost separate. Both papers incomplete. Correction remains
prepared/unapplied, general restoration false; Goal active. Prior proofs, frozen
sources and audited witness preserved.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_sweep_prefix_memory_binding.py',f/'UF_SWEEP_PREFIX_MEMORY_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-prefix-memory-registration.py','lnf-uf-prefix-memory-register.py','lnf-uf-prefix-memory-register.log','validate-uf-prefix-memory.py','SourceUfSweepSeedDsuPrivateMemory.failed1.lean','lnf-uf-sweep-prefix-private-memory-1.log']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,528)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: chronological UF prefix original-state private closure and four fresh addresses; root registered; finite source binding/evidence hashes checked. Actual UF header/outer writes, recursive gate and whole D3 remain open. Goal active.')
