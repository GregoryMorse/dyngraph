import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_rebuild_dfs_storage';source=f/'LNF/Reducible/SourceUfRebuildDfsStorage.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_rebuild_dfs_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_REBUILD_DFS_SOURCE_BINDING.json').read_bytes()
root='LNF.Reducible.DfsD3.sourceUfRebuild_dfsStorage'
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==['sourceUfRebuild_dfsStorage']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified' and root in row['proof_roots']
assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfRebuildDfsStorage' in (f/'LNF.lean').read_text()
review='''# R01 turn257: actual DFS result backend storage

Exact claim: sourceUfRebuild_dfsStorage derives MaintainedBackendStorage after
the actual first UF _rebuild statement, and retains self private ownership.
This includes StorageLive, TreeFieldRegistry, ChildCellRegistry, TimestampStorage
and the actual DFS successor GraphCellRegistry. The existing result-field and
input-field theorems refer to the SAME actual SourceUfRebuildDfsRun.

Domain: only ordinary BEFORE StorageLive, actual successor graph registry,
self private ownership and actual SourceUfRebuildDfsRun. All private tokens
allowed, including zero and graph tags 5/6. No desired AFTER backend/storage,
ownership/read/frame, heap retagging or SourceOuterMemory premise. The graph
registry conclusion is the successor registry, not yet predecessor registry.

Proof: actual root-list allocation preserves original caller ownership/graph
registry. Actual setup and seed derive maintained backend storage, and actual
while history plus return tuple allocation preserve it. Existing whole rebuild
observer frame derives caller ownership at return. Each actual caller result
attribute write preserves backend storage: native write yields private role
frame; tree attribute role differs from any private token; child dictionary/
lists and interval dictionary roles differ likewise. Existing field/child/
timestamp transport lemmas supply their registries and native assignment
supplies liveness. Graph dictionary and set objects cannot alias the attribute
receiver by native type, so they survive without graph-token exclusions.
Assignment owners are unchanged; all three native result writes are composed.
The small private role/type transport helpers add no source runtime action.

Acceptance met: Lean4.35.0-rc3 focused build, 1 compiled/521 exact cache hits.
First attempt required explicitly unfolding StorageLive for owner-function
transport; second adds that reduction. Failed source/log retained. One public
root registered for controller audit. Existing original/prepared _rebuild AST
and frozen source binding remains exactly unchanged. New focused manifest
hashes this additional proof. Finite leaf does not clear recursive source-prefix
gate; unchanged 256MiB failures remain preserved. No full audit, resource/checker
change, runtime source edit or correction application.

Next exact root sourceUfRebuild_predecessorRegistry must transport an ordinary
BEFORE predecessor registry across the actual first statement, using existing
owned/native graph mutation frames for setup/seed/while/return and result writes.
Then bind all actual _full_uf_sweep argument reads/storage/results. Initializer
ownership composition, rebuild counters, chronological fixed-vertex histories,
scratch/forest/DSU layout and other rejection paths remain open. Actual D3
NON-ADOPTING insertion/NON-TREE deletion must preserve every tree/jungle,
interval and reverse-interval field, including current semantic-node layout.
R01/D3/snapshot_binding partial. D1/D2, accepted repair/caller, totality,
physical/cost and both papers incomplete. Goal active; correction remains
prepared_unapplied/general_restoration_proved=false. Earlier proofs, witness,
source bindings and original baseline retained.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':[root],'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest()},'reused_finite_rebuild_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_unchanged_original_prepared_rebuild_AST_and_source_hashes','new_runtime_constructors':False,'whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','before_domain':['StorageLive','actual successor GraphCellRegistry','self private ownership, any token','actual SourceUfRebuildDfsRun'],'acceptance':'maintained backend/successor storage and self owner through first UF rebuild statement','remaining_predecessor_registry':True}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in [source]+[Path('/tmp')/n for n in ['prepare-uf-rebuild-storage-registration.py','lnf-uf-rebuild-storage-register.py','lnf-uf-rebuild-storage-register.log','validate-uf-rebuild-dfs-storage.py','SourceUfRebuildDfsStorage-attempt1.lean','lnf-uf-rebuild-dfs-storage-1.log']]:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,521)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual DFS caller backend storage root, unchanged rebuild finite binding, exact scope and evidence hashes. Predecessor registry, UF sweep/history, whole D3 and recursive gate remain open.')
