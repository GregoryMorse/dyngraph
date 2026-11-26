import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_reject_bound_observations'
sys.path.insert(0,str(f.resolve()))
import source_uf_init_graph_prefix_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_INIT_GRAPH_PREFIX_SOURCE_BINDING.json').read_bytes()
sources=[f/'LNF/Reducible'/n for n in ['SourceUfRejectBoundObservations.lean','SourceUfInitGraphPrefix.lean']]
roots=['LNF.Reducible.DfsD3.'+n for p in sources for n in re.findall(r'^theorem (\w+)',p.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfReject_dryEscape_boundObservations','LNF.Reducible.DfsD3.sourceUfInitGraphPrefix_graphReceiverReads']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for p in sources:assert 'import LNF.Reducible.'+p.stem in (f/'LNF.lean').read_text()
review='''# R01 turn252: bound observations and initial graph receiver origin

sourceUfReject_dryEscape_boundObservations conjoins complete logical graph,
DFS/loop/scheduler/UF snapshot observations, original rejected_ops+1 and
configured False/ValueError completion with capture-derived candidate DFS
arguments and actual paired native receiver evaluations. Both graph fields
share actual rejection cleanup/helper/tail states. This result reuses the prior
proved roots and preserves their WHOLE original domain, including maintained
backend/pred, payload/items and forest coverage, auxiliary/self roles and
exclusions, lp native typing/separation/role71, forest72, integer graph rows,
original counter and succ/pred reads, token != 0 and actual normal fixed-vertex
ESCAPE phases. It supplies no AFTER reads/contents/storage/frame/equality or
SourceOuterMemory. The full caller is not claimed closed by this composition.

Finite necessary constructor dependency: the same theorem still requires
original self.succ/self.pred reads and integer counter. To begin deriving those
from actual chronological source, SourceUfInitGraphPrefixRun models exactly
UFHybridLNF.__init__ BEFORE its trailing _rebuild call: root assignment, factor
assignment, RHS empty set then singleton dictionary for succ and pred, pointer
assignments and left-to-right rebuilds/fast_path_ops/fallback_ops/rejected_ops
zero writes. Existing SourceCallerRootGraphRun/native allocation and owned
attribute-write semantics are reused. It is not a constructor with an assumed
unchanged rebuild result and does not introduce allocator/ABI/GC/GIL/compiler
semantics. Native integer root and ordinary native attribute receiver scope
remain explicit. The factor is a Value; physical Python value refinement and
normal-run existence are not asserted.

sourceUfInitGraphPrefix_graphReceiverReads derives both graph pointer fields
and rejected_ops=0 at that prefix endpoint with NO original graph pointer or
AFTER equality/read/frame input. The second graph allocation preserves the
attribute object by native type separation. Actual pred/counter writes retain
succ; subsequent counter writes retain pred; the final rejected_ops write
establishes zero. Initial self ownership allocation and the complete graph
memories/roles, actual rebuild and later legal history remain to connect.

Acceptance: bound observation root passed Lean4.35.0-rc3, 1 compiled/364 exact
cache hits. Initializer prefix passed 1 compiled/427 hits; existing caller
constructor imports are reused. Its first attempt failed only on a reserved
constructor case name, renamed initializeRun; failed source/log retained.
Two public roots registered. A new finite source leaf compares the exact
original and prepared constructor AST with a literal template, checks source
hashes before/after, and records the last _rebuild call as UNMODELED. It also
checks unchanged original/prepared/frozen hashes and reuses the earlier finite
ESCAPE leaf. Proof/source/product hashes archived. This finite check does not
replace the recursive prefix gate, still pending its preserved 256MiB failure.
No full audit, original checker/resource change or correction application.

Next exact lemma: sourceUfInitGraphPrefix_graphMemory, deriving both actual
root dictionary/set memories after intervening attribute writes and second
allocation, with native type separation and owned/live frames. Then
sourceUfRebuild_graphReceiverFrame must carry the initialized reads through
actual DFS/sweep/container/counter/size steps and legal fixed-vertex history.
No desired AFTER frame may substitute for these transitions. Scratch/forest/
DSU layouts, early rejection/fallback/rebuild and Jungle/clock/current semantic
node correspondence remain open. Whole D3 is still actual dfs.py NON-ADOPTING
insertion and NON-TREE deletion preserving every jungle/tree/interval/reverse
field; this UF constructor/caller support batch does not close its whole domain.
D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete.
Correction prepared_unapplied/general_restoration_proved=false; Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':roots,'lean_modules_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'finite_initializer_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_exact_original_and_prepared_initializer_AST_and_frozen_sources','new_runtime_constructor':'SourceUfInitGraphPrefixRun, ending BEFORE _rebuild; necessary origin of original graph receivers/counter','whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','remaining':'initial root graph memories, rebuild and chronological legal-history domains; other rejection paths and whole D3/caller'}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
paths=sources+[f/'source_uf_init_graph_prefix_binding.py',f/'UF_INIT_GRAPH_PREFIX_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['make-uf-bound-observations.py','prepare-uf-bound-registration.py','lnf-uf-bound-register.py','lnf-uf-bound-register.log','validate-uf-bound-observations.py','SourceUfInitGraphPrefix-attempt1.lean','lnf-uf-init-graph-prefix-1.log']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,364),(1,427)]
assert r['recursive_source_binding_validation']=='pending_resource_failure' and not r['whole_scopes_closed']
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: two focused roots; exact initializer AST/frozen hashes; constructor prefix boundary, whole observation domain and residual gates reviewed. Recursive prefix and whole D3/caller partial.')
