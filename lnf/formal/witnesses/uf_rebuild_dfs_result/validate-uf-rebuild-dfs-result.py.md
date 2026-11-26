import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_rebuild_dfs_result';source=f/'LNF/Reducible/SourceUfRebuildDfsResult.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_rebuild_dfs_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_REBUILD_DFS_SOURCE_BINDING.json').read_bytes()
names=['sourceUfRebuild_dfsResultFields','sourceUfRebuild_dfsInputFields'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfRebuildDfsResult' in (f/'LNF.lean').read_text()
review='''# R01 turn256: actual DFS return and caller result fields

Exact claims: sourceUfRebuild_dfsResultFields derives self.dfs_tree/int/revint
reads with exact layout.tree/intervals/reverse pointers, from actual first UF
_rebuild statement. sourceUfRebuild_dfsInputFields preserves self.root/succ/pred
reads through that same run. Acceptance includes literal root read, singleton
list allocation, later succ evaluation, actual DFS setup/seed/while/return
allocation, native arity-three unpack and left-to-right attribute assignments.

SourceUfRebuildDfsRun refines existing SourceWholeRebuildRun to retain its
actual returned tuple allocation address. It cannot select an arbitrary array
from the AFTER heap: the unpack tuple is precisely the allocation witness in
the same constructor. The proof derives tuple contents from allocateOwned_new_role,
compares native unpack read, derives locals from actual indices and establishes
fields from writes. No preselected correct local or endpoint observation.
Input frames reuse the same setup/seed/loop/return to construct the existing
whole DFS run; they frame self through root-list allocation and DFS, then use
native named-field frames for the three result writes.

Domains: result root needs only actual SourceUfRebuildDfsRun. Input frame adds
BEFORE StorageLive, graph registry and private ownership of self, any token.
Actual argument reads are actions in run, not desired AFTER observations. No
AFTER storage/read/frame, retagged heap or SourceOuterMemory premise. This is
finite normal execution, not termination/totality or complete constructor.

Lean4.35.0-rc3 focused target passed: 1 compiled/520 exact cache hits. First
attempt exposed inaccessible implicit constructor variables and an untyped heap
hole; second names actual states/values explicitly. Failed source/log retained.
Two public roots registered for controller audit. New finite leaf checks exact
whole _rebuild AST in original/prepared sources, both frozen source hashes
before/after, prior initializer binding unchanged, current proof hash and roots.
It marks only the first statement modeled and every sweep/counter suffix
statement unmodeled. This finite check does not clear the recursive prefix
binding gate, whose unchanged 256MiB failures remain preserved. No cap/checker
change, full audit or correction application.

Next sourceUfRebuild_dfsStorage derives maintained backend and graph registries
through these result writes from native type/ownership separation. Then bind
actual _full_uf_sweep input/results, complete initializer ownership composition,
rebuild counters and chronological fixed-vertex histories. Scratch/forest/DSU
layout, other rejection paths and Jungle/clock/current node correspondence
remain. Actual NON-ADOPTING insertion/NON-TREE deletion must preserve all tree,
jungle, interval and reverse-interval fields for whole D3. R01/snapshot_binding
partial; D1/D2, accepted repair/caller, totality, physical/cost and both papers
incomplete. Goal active. Correction prepared_unapplied and
general_restoration_proved=false; original sources/witness/prior proofs retained.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':roots,'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest()},'finite_rebuild_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_original_prepared_rebuild_AST_and_source_hashes','new_runtime_constructors':['SourceUfRebuildDfsRun: actual first statement only; exact return allocation witness'],'whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','before_domain':['actual first-statement execution','StorageLive/graph registry/private self ownership for input frames'],'acceptance':'derive DFS result fields from return witness and preserve caller input reads'}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
paths=[source,f/'source_uf_rebuild_dfs_binding.py',f/'UF_REBUILD_DFS_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-rebuild-result-registration.py','lnf-uf-rebuild-result-register.py','lnf-uf-rebuild-result-register.log','validate-uf-rebuild-dfs-result.py','SourceUfRebuildDfsResult-attempt1.lean','lnf-uf-rebuild-dfs-result-1.log']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,520)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: exact DFS result/input field roots, original/prepared rebuild finite binding, evidence and exact scope review. Whole D3/caller and recursive binding remain open.')
