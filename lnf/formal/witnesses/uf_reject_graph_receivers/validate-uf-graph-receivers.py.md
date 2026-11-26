import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys,shutil
f=Path('lnf/formal');a=f/'witnesses/uf_reject_graph_receivers';source=f/'LNF/Reducible/SourceUfRejectGraphReceivers.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_escape_reject_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_ESCAPE_REJECT_SOURCE_BINDING.json').read_bytes()
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert len(roots)==4
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfRejectGraphReceivers' in (f/'LNF.lean').read_text()
review='''# R01 turn250: graph receiver fields and actual native evaluation points

Claim: sourceUfInsertionRestore_graphPointerFrame retains either selected succ
or pred reference through the complete normal restore helper. No owner premise
is needed for this helper frame: native attributes cannot alias arrays or
dictionaries, and named lp/parent/rank/loop writes retain succ and pred.
sourceUfReject_dryEscape_graphReceiverBinding derives the selected graph
reference at registered, inserted, probed and final states from its BEFORE
read. Its existential witnesses expose the actual dry/cleanup/helper/return
runs and their intermediate receiver reads. No unchanged after-state is assumed.

Original domain: maintained backend and predecessor registry, self native
attribute read and private ownership token != 0, native integer successor and
predecessor rows and x/y reads, actual preamble, native candidate edge edit,
DFS and normal dry ESCAPE rejection. Actual original graph membership guards
imply fixed registration is empty and registered equals captured. Native set
frames, the DFS observer frame and named-field dry/helper/tail frames derive
the remaining reads. Arbitrary receiver aliasing is permitted by these frames.

sourceCallerEdge_graphReceiverEvaluations binds self.succ before the first
native add, the actual successor subscript/add, then self.pred at the intermediate
heap before the actual predecessor subscript/add. The intermediate pred read
follows from the first native set frame, not an AFTER premise.
sourceUfRejectCleanup_graphReceiverEvaluations similarly exposes independent
conditional successor/predecessor discard runs and intermediate pred read.
Reads are available even for skipped guards; this does not assert evaluation
of a skipped expression. Both possible guard booleans are preserved.

Acceptance: four named finite clauses passed Lean4.35.0-rc3, one compiled module
and 361 exact cache hits. The first failed attempt had one unspecified cleanup
intermediate heap placeholder, fixed by explicitly binding the source state.
No runtime constructor, prepared/original source, checker or cap changed.
The unchanged finite exact AST/hash leaf passes. Recursive prefix binding still
has its preserved 256MiB failure; the focused manifest does not clear that gate.

Finite gap: compose both selected graph fields together on the SAME actual
rejection constructor, applying candidate/cleanup evaluation lemmas there;
then derive the actual DFS arguments and chronological constructor/history
reads. The current single-field existential results are not asserted to share
arbitrarily chosen intermediate witnesses. Next exact root:
sourceUfReject_dryEscape_actualReceiverCalls, by cases on rejection, preserving
both fields in parallel and applying the existing native evaluation lemmas.

Whole D3 remains partial: dfs.py non-adopting insertion and non-tree deletion
preserve all jungle/tree/interval/reverse fields. These prepared caller lemmas
close receiver clauses on one UF ESCAPE path only. Constructor/legal-history
current reads, forest coverage/role71, scratch separation, early rejection and
fallback/rebuild, Jungle/clock/current node layout remain open. D1/D2, accepted
repair/caller, totality and physical/cost tasks are separate. Both papers and
Goal incomplete/active; correction prepared_unapplied and
 general_restoration_proved=false. Originals, audited witness and guards retained.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':roots,'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest()},'reused_exact_runtime_leaf_sha256':hashlib.sha256(raw).hexdigest(),'runtime_leaf_validation':'passed_unchanged_exact_AST_and_frozen_sources','new_runtime_constructors':False,'whole_scope_closed':False,'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged','acceptance':'selected graph pointer phase frames and candidate/conditional cleanup intermediate receiver evaluation reads','remaining_composition':'both fields on the same actual rejection constructor'}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
paths=[source]+[Path('/tmp')/n for n in ['make-uf-graph-receivers.py','prepare-uf-graph-registration.py','lnf-uf-graph-register.py','lnf-uf-graph-register.log','validate-uf-graph-receivers.py','SourceUfRejectGraphReceivers-attempt1.lean','lnf-uf-graph-receivers-1.log']]
for p in paths:
 data=p.read_bytes();name=p.name+'.md';(a/name).write_bytes(data)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,361)]
assert r['recursive_source_binding_validation']=='pending_resource_failure' and not r['whole_scopes_closed']
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: four focused roots; finite unchanged source leaf; scope, residual composition and evidence hashes checked. Recursive prefix and whole caller/D3 partial.')
