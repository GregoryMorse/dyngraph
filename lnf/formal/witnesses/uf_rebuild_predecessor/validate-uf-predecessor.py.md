import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_rebuild_predecessor';source=f/'LNF/Reducible/SourceUfRebuildPredecessor.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_rebuild_dfs_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_REBUILD_DFS_SOURCE_BINDING.json').read_bytes()
names=['maintainedHistory_otherGraphRegistry','sourceUfRebuild_predecessorRegistry']
roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfRebuildPredecessor' in (f/'LNF.lean').read_text()
review='''# R01 turn258: actual DFS predecessor registry transport

Exact claim: maintainedHistory_otherGraphRegistry preserves an arbitrary graph
registry through actual maintained backend history. sourceUfRebuild_predecessorRegistry
applies it to the actual DFS first statement in UF _rebuild, deriving the
predecessor registry after all three actual caller result writes.

Domain: ordinary BEFORE StorageLive, successor and predecessor GraphCellRegistry,
and actual SourceUfRebuildDfsRun. No self owner, disjoint graph dictionaries,
disjoint set cells, desired AFTER storage/read/ownership/frame, unchanged heap,
retagging or SourceOuterMemory premise. History helper requires ordinary BEFORE
MaintainedBackendStorage and registry plus actual primitive history. Set contents
may change; conclusion asserts native registry shape and roles, not snapshot rollback.
Fixed-vertex edge-update paper scope remains unchanged.

Proof: induction on actual MaintainedBackendHistory covers all twelve constructors.
Allocation uses freshness; child/interval array stores use owned dictionary role
separation and native allocation; array/set mutations use native type separation.
Graph stores permit shared targets/cells using existing other-registry store lemma;
all deletes use actual dictionary deletion, including aliasing. Other writes use
actual target role and allowed auxiliary-role separation. Actual root-list and
five setup allocations preserve predecessor registry; actual seed private frame,
actual loop history and actual return allocation compose. Native attribute result
writes preserve dictionary/set registry by object type. No new runtime action.

Acceptance met: Lean4.35.0-rc3 focused target passed first attempt, 1 compiled and
522 exact cache hits. Two public roots registered for controller audit. Existing
original/prepared whole _rebuild AST and frozen source leaf are unchanged, verified
under 256MiB. Focused manifest hashes this new proof module separately. Finite
leaf does not clear recursive source binding: preserved 256MiB failures remain.
No full audit, runtime correction application, checker or resource-limit change.

Next sourceUfRebuild_sweepInputs composes passed exact result/input reads, backend
storage and predecessor registry for the SAME actual run, then binds actual
_full_uf_sweep reads/results. Initializer ownership, chronological fixed-vertex
history, scratch/forest/DSU layout, counters and other rejection paths remain.
Actual D3 non-adopting insertion/non-tree deletion still requires every jungle/tree,
interval/reverse field and current semantic-node correspondence. R01/D3/snapshot
binding partial; D1/D2, accepted repair/caller, totality, physical/cost and both
papers incomplete. Goal active; correction prepared_unapplied and
general_restoration_proved=false. Prior proofs, witnesses and guards preserved.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':roots,'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest()},'reused_finite_rebuild_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_unchanged_original_prepared_rebuild_AST_and_source_hashes','new_runtime_constructors':False,'whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','before_domain':['StorageLive','actual successor GraphCellRegistry','predecessor GraphCellRegistry','actual SourceUfRebuildDfsRun'],'acceptance':'arbitrary graph registry through maintained history and predecessor registry through actual first rebuild statement','remaining_uf_sweep':True}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in [source]+[Path('/tmp')/n for n in ['write-uf-predecessor.py','prepare-uf-predecessor-registration.py','lnf-uf-predecessor-register.py','lnf-uf-predecessor-register.log','validate-uf-predecessor.py']]:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,522)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: two focused-pass roots registered, exact domains and evidence hashes, unchanged finite rebuild binding. UF sweep/whole D3 and recursive binding remain open; Goal active.')
