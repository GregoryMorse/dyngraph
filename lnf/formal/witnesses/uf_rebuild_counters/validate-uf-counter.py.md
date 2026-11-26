import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_rebuild_counters';source=f/'LNF/Reducible/SourceUfRebuildCounters.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_rebuild_counters_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_REBUILD_COUNTERS_SOURCE_BINDING.json').read_bytes()
names=['sourceUfRebuild_counterSuffixStorage','sourceUfRebuild_counterSuffixFieldFrame'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfRebuildCounters' in (f/'LNF.lean').read_text()
review='# R01 turn269: actual rebuild counter suffix at native logical semantics\n\nExact claim: sourceUfRebuild_counterSuffixStorage derives caller DFS/graph storage\nand private caller-owner preservation through actual suffix transition. The\nsourceUfRebuild_counterSuffixFieldFrame derives equality of every receiver field\noutside loopcounts/work/last_size/rebuilds. General proofs, no finite replay.\n\nDomain: storage root takes ordinary BEFORE CallerGraphStorage and private caller\nowner; field-frame root takes BEFORE StorageLive. Actual suffix reads looptype\nand dictionary values, allocates native integer-frequency Counter dictionary,\ngets SELF=3/REDUCIBLE=1/IRREDUCIBLE=2 with default0, allocates three-int list,\nwrites loopcounts and work=0, reads current succ dictionary key count and set\nlengths for max1(size+sum), writes last_size, reads/increments/writes rebuilds.\nNo desired AFTER state/contents/frame/ownership/domain/SourceOuterMemory.\nCounter dict references are integers; private closure through both allocations\nand native role/type assignment frames derive storage and old field protection.\n\nNative contract boundary: integer Counter frequencies/get0 are modeled by a\nfinite value-frequency dictionary with first-occurrence key order. This does not\nprove the collections implementation or import/name resolution. Valid native\ndictionary histories require consistent unique key order and typed values; full\nhistory completeness is still open. The source AST leaf is not a proof of those\nlibrary/native realization clauses. No further CPython/allocator/ABI/GC/GIL/compiler\nlayer was introduced. Physical implementation/iteration/cost remain explicit;\nthese lemmas prove the stated abstract native trace property only.\n\nAcceptance: first focused Lean4.35.0-rc3 build passed, 1 compiled/533 exact cache\nhits. Existing if_pos deprecation warning preserved; no unchanged recheck.\nTwo roots/import/axiom registrations in partial snapshot_binding. Finite binding\nchecks entire actual original/prepared suffix AST, constants, whole sources\nbefore/after, prior sweep leaf and exact module/root hashes. Recursive source\ngate remains pending preserved256MiB failure; finite leaf cannot discharge it.\nNo source/checker/guard/resource change, correction application or row promotion.\n\nNext sourceUfRebuild_normalStorage composes SAME actual chronological DFS/sweep/\nsuffix and derives retention of six result refs; then initializer/rebuild callers.\nOther rejection paths, chronological fixed-vertex histories/current semantic-node\nlayout and semantic loop correctness remain. D3/R01/snapshot partial; D1/D2,\nrepair/caller, totality, physical/cost and both papers incomplete. Correction\nprepared/unapplied; general restoration false. Goal active, prior proofs,\noriginal/prepared sources and immutable UF witness retained.\n'
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_rebuild_counters_binding.py',f/'UF_REBUILD_COUNTERS_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-counter-registration.py','lnf-uf-counter-register.py','lnf-uf-counter-register.log','validate-uf-counter.py']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,533)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual native UF counter suffix storage/field frames; two roots registered, finite binding/evidence hashes checked. Full normal composition, library realization, recursive gate and whole D3 remain open. Goal active.')
