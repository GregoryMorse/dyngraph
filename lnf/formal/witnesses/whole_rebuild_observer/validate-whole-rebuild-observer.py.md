import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/whole_rebuild_observer';source=f/'LNF/Reducible/SourceWholeRebuildObserver.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_init_graph_prefix_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_INIT_GRAPH_PREFIX_SOURCE_BINDING.json').read_bytes()
root='LNF.Reducible.DfsD3.sourceWholeRebuild_observerAttributeFrame'
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==['sourceWholeRebuild_observerAttributeFrame']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified' and root in row['proof_roots']
assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceWholeRebuildObserver' in (f/'LNF.lean').read_text()
review='''# R01 turn254: whole rebuild observer frame

Exact claim: sourceWholeRebuild_observerAttributeFrame preserves the entire
existing native caller attribute object AND its owner through actual
SourceWholeRebuildRun. Acceptance includes setup, fresh tree/clock construction,
actual traversal while history and returned tuple allocation, rather than just
the traversal loop. This finite dependency is needed to bind UF initialization
and rebuild inputs to subsequent caller histories.

Domain: ordinary BEFORE StorageLive, GraphCellRegistry, observer attribute
object typing and privateStorage token ownership, plus actual whole rebuild
run. No restriction on token (zero allowed). No desired AFTER frame/content/
read/storage, assumed unchanged after-state, taggedNativeGraph retagging or
SourceOuterMemory input. The run is existing modeled dfs.do_dfs source control;
this theorem is a frame property, not totality, DFS semantic correctness or a
proof of UF _full_uf_sweep. No new runtime constructor or source action.

Proof: five actual setup allocations preserve old private storage by liveness.
Existing sourceBackendSeed_privateFrame protects it through fresh backend seed.
sourceRebuildSetupSeed_maintained supplies traversal storage; actual loop yields
sourceRebuildWhile_history. Existing maintainedHistory_observerAttributeFrame
preserves attributes by native type separation, and maintainedHistory_oldOwners
preserves ownership. Allocation liveness protects both through final tuple.

Acceptance met: focused Lean4.35.0-rc3 build passed first attempt, one module
compiled, 518 exact cache hits. One public root registered for controller audit.
Unchanged finite initializer AST/frozen source binding still matches; focused
proof hash retained. This does not clear the recursive source-binding gate,
whose original 256MiB failures remain preserved. No full audit or checker/cap
change. Original/prepared runtime sources and prior witness/proofs unchanged.

Next exact lemma sourceUfInitGraphPrefix_rebuildInputs derives self.root read
alongside exact graph memories/registries and liveness from initializer prefix,
using actual root assignment, native attribute frames and allocation frames.
Then bind actual root-list argument allocation, DFS result assignments, UF
sweep, counters and chronological fixed-vertex histories. Scratch/forest/DSU
layout, other rejection paths and semantic node correspondence remain open.
Whole D3 still requires all jungle/tree, interval and reverse-interval fields
through actual NON-ADOPTING insertion and NON-TREE deletion in dfs.py. No whole
D3/caller closure from this auxiliary frame. D1/D2, accepted repair/caller,
totality and physical/cost remain separate. Both papers incomplete; Goal active;
correction prepared_unapplied/general_restoration_proved=false.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':[root],'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest()},'reused_exact_initializer_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_unchanged_initializer_AST_and_frozen_sources','new_runtime_constructors':False,'whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','before_domain':['StorageLive','GraphCellRegistry','native observer attribute typing','privateStorage ownership, any token','actual SourceWholeRebuildRun'],'acceptance':'complete observer object and owner preserved through actual whole DFS rebuild'}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in [source]+[Path('/tmp')/n for n in ['prepare-whole-rebuild-registration.py','lnf-whole-rebuild-register.py','lnf-whole-rebuild-register.log','validate-whole-rebuild-observer.py']]:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,518)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: whole rebuild observer object/owner frame, unchanged finite initializer binding, root registration, evidence hashes and exact domain review; whole D3/caller and recursive gate remain open.')
