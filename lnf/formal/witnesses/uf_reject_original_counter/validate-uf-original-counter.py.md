import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_reject_original_counter'
sys.path.insert(0,str(f.resolve()))
import source_uf_escape_reject_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_ESCAPE_REJECT_SOURCE_BINDING.json').read_bytes()
modules=['SourceUfRejectOriginalCounter','SourceUfRejectOriginalObservations']
sources=[f/'LNF/Reducible'/f'{m}.lean' for m in modules]
roots=['LNF.Reducible.DfsD3.'+n for source in sources for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfInsertionRestore_counterFrame','LNF.Reducible.DfsD3.sourceUfReject_dryEscape_originalCounter','LNF.Reducible.DfsD3.sourceUfReject_dryEscape_completeObservations']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for module in modules:assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','roots':roots,
 'lean_modules_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
 'reused_exact_runtime_leaf_sha256':hashlib.sha256(raw).hexdigest(),
 'runtime_leaf_validation':'passed_unchanged_exact_AST_and_frozen_sources',
 'new_runtime_constructors':False,'whole_scope_closed':False,
 'recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged',
 'before_domain_additions':['native integer original rejected_ops read','self ownership token != 0 (DFS scratch frame separation)'],
 'acceptance':'actual fixed-vertex normal dry ESCAPE rejection restores combined snapshot observations, finishes False/ValueError as configured and increments original count by exactly one'}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
review='''# R01 turn249: original counter and complete ESCAPE observations

Exact claim: sourceUfReject_dryEscape_originalCounter concludes the final
rejected_ops attribute is the ORIGINAL pre-call count plus one. No helper-entry
count read is supplied. sourceUfReject_dryEscape_completeObservations conjoins
that result with the existing graph/DFS/loop/scheduler/UF snapshot observations
and exact logical False/ValueError completion. The helper counter-frame lemma
has no ownership premise: actual writes only assign other named fields or
mutate native arrays/dictionaries. Original typed attributes derive separation
from those containers; parent/rank link writes retain rejected_ops even on alias.

Exact original domain: previous original maintained backend/pred registry,
auxiliary/self roles and exclusions, native lp typing/separation and role71,
forest72, payload/item typing and original forest key coverage; original integer
graph rows/x-y reads; actual preamble/edge/DFS and normal dry ESCAPE rejection.
Added BEFORE native integer counter read and token != 0 for self ownership.
The latter excludes aliasing with the DFS scratch frame, a finite necessary
caller-layout dependency of the existing DFS observer-frame lemma. It is NOT
assumed to follow from the older token != 5/6 exclusions. Chronological
construction must derive this extra domain before whole caller promotion.
Native Boolean error flag and ordinary native attributes remain explicit.
No desired AFTER count/read/frame/content/storage or SourceOuterMemory premise.

Derivation: actual preamble and original graph row reads imply registered =
captured. Capture preserves original objects/owners and maintained storage.
Native edge writes preserve attribute objects. DFS observer frames use the
BEFORE scratch separation; dry native allocation/find preserves rejected_ops;
conditional cleanup changes native sets only. Prefix, saved-row loops,
interleave/reverse, forest/link and loop restore frames retain the count.
The exact return-tail read therefore equals the original count; the existing
increment/completion theorem supplies count+1. No new runtime constructor or
AST semantics layer is added.

Acceptance: pinned Lean4.35.0-rc3 focused targets passed one compiled/359 cache
and one compiled/360 cache. Three public theorem roots registered. The failed
first attempt only had two unspecified intermediate heap placeholders, now
explicitly bound. All logs/final proof sources and hashes retained. The unchanged
finite ESCAPE source leaf validates exact prepared AST, original/prepared/frozen
source bytes and prior proof hashes. It is reused; the recursive prefix gate
remains pending its preserved 256MiB failures. No checker/cap change or full
audit was performed in this model turn.

## Whole D3 statement/domain review

Paper D3 concerns dfs.py NON-ADOPTING insertion and NON-TREE deletion preserving
jungle/tree, interval and reverse-interval state. The audited UF witness is an
adopting insertion followed by caller rejection; it refutes the original caller
snapshot claim, not the D3 early guards. Current new theorems close the native
counter clause of one prepared caller rejection path only. They do not prove
those guards' whole legal-history domains or all 17 current SourceOuterReads.
The existing outcome/guard preservation roots must still receive actual current
reads from constructor/legal history, without SourceOuterMemory as an input.
Exact remaining correspondence groups are child/parent field and parent typing;
child/interval row coverage; Jungle child values/parents/consistency/uniqueness/
root-nil; optional level typing; interval/reverse contents; root/nil domain;
and current node/row/root/cursor bindings. Existing proved scoped results are
retained. This review makes no whole-row status promotion.

Next finite lemma: sourceUfReject_dryEscape_graphReceiverBinding, deriving
self.succ/self.pred references at actual candidate/cleanup evaluation points
from original attribute reads and existing capture/edit/DFS/dry/helper/tail
frames. Whole caller closure still needs chronological derivation of these
BEFORE reads, scratch separation, forest coverage and DSU role71, direct early
rejection and fallback/rebuild paths. D1/D2, accepted repair/caller, normal
execution existence/totality, physical native refinement/cost and both papers
remain incomplete. Correction prepared_unapplied/general_restoration_proved=false;
original source, witness and prior proofs/guards retained; Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[Path('/tmp')/name for name in ['make-uf-original-observations.py','prepare-uf-original-registration.py','lnf-uf-original-register.py','lnf-uf-original-register.log','validate-uf-original-counter.py','SourceUfRejectOriginalCounter-attempt1.lean','lnf-uf-original-counter-1.log']]+sources
for path in paths:
 name=path.name+'.md';data=path.read_bytes();(a/name).write_bytes(data)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for name in ['SOURCE_SCOPE_REVIEW.md','FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json']:
 (a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,359),(1,360)]
assert r['recursive_source_binding_validation']=='pending_resource_failure' and not r['whole_scopes_closed']
print('PASS: three focused roots, unchanged finite source leaf, original-count/snapshot scope review and evidence hashes. Recursive prefix and whole D3/caller domains remain partial.')
