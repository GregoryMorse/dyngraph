import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_init_rebuild_inputs';source=f/'LNF/Reducible/SourceUfInitRebuildInputs.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_init_graph_prefix_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_INIT_GRAPH_PREFIX_SOURCE_BINDING.json').read_bytes()
names=['sourceUfInitGraphPrefix_rebuildInputs','sourceUfInitGraphPrefix_dfsObserver']
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
roots=['LNF.Reducible.DfsD3.'+n for n in names]
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfInitRebuildInputs' in (f/'LNF.lean').read_text()
review='''# R01 turn255: initializer rebuild inputs and DFS observer

Exact claims: sourceUfInitGraphPrefix_rebuildInputs derives StorageLive,
both exact initialized graph memories and their GraphCellRegistry objects,
self.root/self.succ/self.pred and rejected_ops=0 through actual initializer
prefix. sourceUfInitGraphPrefix_dfsObserver composes native singleton root-list
allocation and actual whole DFS rebuild to preserve the existing self object,
owner and root/succ/pred field reads from the initialized endpoint.

Domains: first root needs only BEFORE StorageLive and actual prefix run. Second
root additionally needs BEFORE private ownership of self, actual allocation of
[root] and actual SourceWholeRebuildRun on that list and the initialized successor
graph. No initialized ownership premise: private init_oldOwner derives it by
actual native writes, liveness and graph allocation frames. All private tokens,
including zero, allowed. No original desired root/graph fields, desired AFTER
reads/frame/content/storage, heap retagging or SourceOuterMemory premise.
Native root-list allocation and do_dfs run are the existing normal execution
relations, not desired object observations. No new runtime constructor.

Proof: literal root assignment establishes root read; factor write, successor
allocation/write, predecessor allocation/write and four counter writes preserve
it by native attribute frames and object allocation freshness. Existing exact
initialized graph memory root supplies registries. Private ownership survives
attribute writes and actual graph allocations using ordinary BEFORE liveness.
The root-list allocation preserves self and graph registry, then the previous
whole rebuild observer root preserves self and owner through actual DFS.

Acceptance met: Lean4.35.0-rc3 focused target, one compiled module and 519 exact
cache hits. Attempt1 failed on reserved binder name prefix; renamed initRun,
and additionally eliminated the initialized ownership premise. Failed source
and log retained. Two public roots registered for controller audit. Unchanged
finite initializer AST/frozen sources binding matches; focused proof hashes
retained. Recursive source-prefix validation remains pending the preserved
256MiB failures; no retry or limit/checker change. Original/prepared sources,
audited witness and earlier proofs retained; no full audit run in this turn.

Exact endpoint: the initializer prefix still ends BEFORE _rebuild(). The second
root reaches AFTER the called do_dfs return and BEFORE assigning its returned
triple to self DFS fields. It does not model complete _rebuild, _full_uf_sweep,
counters, constructor or legal-history semantics. No graph-value preservation
claim is made from self-field preservation alone.

Next sourceUfRebuild_dfsResultFields must bind actual returned tuple witness,
SourceUfTupleUnpackRun and three literal DFS result attribute writes; reuse
ufAttributeAssign_read/namedFieldFrame for result fields and preserved inputs.
Then actual UF sweep, counters, chronological fixed-vertex histories, scratch/
forest/DSU layouts and other rejection paths remain. Whole D3 requires actual
NON-ADOPTING insertion/NON-TREE deletion preserving all jungle/tree, interval
and reverse-interval fields, including current semantic-node correspondence.
R01/D3/snapshot_binding remain partial. D1/D2, accepted repair/caller, totality,
physical/cost and both papers incomplete. Goal active; correction remains
prepared_unapplied/general_restoration_proved=false.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':roots,'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest()},'reused_exact_initializer_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_unchanged_initializer_AST_and_frozen_sources','new_runtime_constructors':False,'whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','before_domain':['StorageLive','actual initializer prefix','BEFORE self private ownership for DFS composition','actual singleton root-list allocation','actual whole DFS rebuild run'],'acceptance':'initializer root/graph inputs derived and observer preserved through literal root-list allocation and DFS'}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
paths=[source]+[Path('/tmp')/n for n in ['prepare-uf-init-inputs-registration.py','lnf-uf-init-inputs-register.py','lnf-uf-init-inputs-register.log','validate-uf-init-rebuild-inputs.py','SourceUfInitRebuildInputs-attempt1.lean','lnf-uf-init-rebuild-inputs-1.log']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,519)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: two initializer/DFS input roots, unchanged initializer finite binding, evidence hashes and exact domain review; whole scopes and recursive binding remain partial.')
