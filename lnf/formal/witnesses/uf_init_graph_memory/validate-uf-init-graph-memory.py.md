import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_init_graph_memory';source=f/'LNF/Reducible/SourceUfInitGraphMemory.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_init_graph_prefix_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_INIT_GRAPH_PREFIX_SOURCE_BINDING.json').read_bytes()
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfInitGraphPrefix_graphMemory']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
assert roots[0] in row['proof_roots'] and '#print axioms '+roots[0] in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfInitGraphMemory' in (f/'LNF.lean').read_text()
review='''# R01 turn253: exact initialized graph memories

Exact claim: sourceUfInitGraphPrefix_graphMemory derives StorageLive after,
both SourceCallerRootGraphMemory objects and self.succ/self.pred/rejected_ops
reads at the actual UF initializer prefix endpoint. Each graph memory includes
its dictionary role, cell role, exact singleton dictionary contents/order and
empty native set contents. These imply the ordinary graph registries through
the already-proved sourceCallerRootGraphMemory_registry. Roles are the existing
graphDictionaryRole and graphSuccessorRole (including for predecessor rows),
not fresh ABI/runtime assumptions.

Domain: only ordinary BEFORE StorageLive plus actual SourceUfInitGraphPrefixRun.
No original receiver read, graph object, target ownership, AFTER frame/content/
read/storage, taggedNativeGraph retagging or SourceOuterMemory input. Native
integer root and ordinary native attributes remain the existing source domain.
The root ends BEFORE __init__ invokes _rebuild(). It does not assert that the
complete constructor or legal caller history already has these outputs.

Proof: root/factor writes preserve liveness. Actual successor set/dictionary
allocation establishes exact first graph memory. Attribute assignment to self
preserves native dictionaries/sets because attributes cannot alias those object
types. Existing allocation liveness/freshness preserves the first graph through
actual predecessor set/dictionary allocation, which establishes the second
memory. Subsequent pred and counter writes retain both memories and ownership.
The previous initializer-prefix root supplies graph fields and rejected_ops=0.
Private native set/frame and memory transport lemmas are internal proof tools;
no runtime constructor, source action or desired observation premise is added.

Acceptance: pinned Lean4.35.0-rc3 focused target passed on first attempt,
1 compiled/428 exact cache hits. One public root registered. Existing initializer
finite leaf products still match exactly: unchanged original/prepared constructor
AST, frozen sources, initializer prefix proof/source hashes and explicit unmodeled
trailing rebuild call. A focused manifest hashes this new proof module. Neither
finite check clears the recursive prefix binding gate with its preserved
256MiB failure. No full audit, source/checker/resource change or correction
application performed. Prior proofs, witness and baseline retained.

Next exact lemma: sourceWholeRebuild_observerAttributeFrame, through actual
SourceWholeRebuildRun setup allocations, fresh backend seed and sourceRebuildWhile
history. Use existing maintainedHistory_observerAttributeFrame for the loop;
derive seed/fresh attribute separation and preservation of the original observer
from actual native actions. The BEFORE graph registry and typed observer are
ordinary domains; do not retag the whole heap or supply an AFTER frame. Then
compose actual UF rebuild DFS/sweep/result/counter/size steps and legal fixed-
vertex history. Scratch/forest/DSU role origins and other rejection paths remain.

Whole D3 remains actual dfs.py NON-ADOPTING insertion and NON-TREE deletion
preserving every jungle/tree, interval and reverse-interval field. Constructor/
legal-history current reads and Jungle/clock/current semantic-node correspondence
are still partial. This necessary UF initializer domain support does not close
whole D3 or the caller. D1/D2, accepted repair/caller correctness, totality and
physical/cost are separate open tasks. Both papers incomplete, Goal active;
correction prepared_unapplied/general_restoration_proved=false.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':roots,'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest()},'reused_exact_initializer_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_unchanged_initializer_AST_and_frozen_sources','new_runtime_constructors':False,'whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','before_domain':['StorageLive before','actual initializer prefix run'],'acceptance':'both exact initial graph memories/roles, liveness and graph/counter reads BEFORE _rebuild'}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
paths=[source]+[Path('/tmp')/n for n in ['prepare-uf-init-memory-registration.py','lnf-uf-init-memory-register.py','lnf-uf-init-memory-register.log','validate-uf-init-graph-memory.py']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,428)]
assert r['recursive_source_binding_validation']=='pending_resource_failure' and not r['whole_scopes_closed']
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: exact initial graph memory root, unchanged initializer finite leaf, evidence hashes and domain review. Rebuild/history, recursive source prefix and whole D3/caller remain partial.')
