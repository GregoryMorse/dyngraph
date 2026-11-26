import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_dry_reject_sequence'
modules=['SourceUfDryRejectSequence','SourceUfDryRejectHelperSegment']
roots=['LNF.Reducible.DfsD3.'+name for m in modules for name in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
b=json.loads((f/'UF_DRY_REJECT_SEQUENCE_SOURCE_BINDING.json').read_text())
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for m in modules:
 assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
 assert b['lean_modules_sha256'][m]==hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()
review='''# R01 turn239: interval/reverse restoration and literal helper binding

Exact claim: sourceUfDryReject_restoreInterval_dfsFields derives the six DFS
observation clauses at the end of reverse restoration after the actual capture,
registration, paired graph add, incremental DFS, dry call, rejection graph cleanup
and restore prefix. This includes original child and interval dictionaries and
all their original row objects, the reverse dictionary, and the tree's predecessor,
root and enabled-level observations. Child and interval row selections and key
coverage are derived, not supplied.

The proof reuses native source-ordered restore composition. Private selected-row
lemmas are the previous passed composition adapted to the real cleanup entry.
The public wrapper normalizes only unused ghost row values on the SAME actual
heaps/keys/references/native writes. Snapshot dictionary-list native typing gives
captured selections. Original child/interval dictionary injectivity aligns key
orders; original snapshot absence and complete-key clauses give full key coverage.
Saved source dictionaries and arrays remain protected through child restoration
and pred/root/optional-level interleave by derived private-storage frames.
Native interval/reverse role frames preserve the restored child and auxiliary
observations. No supplied AFTER storage or desired observation is used.

sourceUfDryReject_restoreHelper_dfsSegment closes literal helper tuple-local and
post-slice child-receiver binding. It obtains the actual cleaned-state saved tuple
from sourceUfCaller_dryRejectCleanup_savedInputs, identifies all outer locals and
the inner DFS snapshot by native array injectivity, and starts tree.succ from the
actual capture read. Existing caller tree-attribute framing, the actual dry call's
non-parent named-field lemma, actual cleanup's non-set attribute frame, actual
prefix field framing and child-slice attribute framing derive the native
post-slice tree.succ receiver. No original child-target premise is supplied to
this public helper root. Destructing the complete actual helper yields its exact
prefix/child/interleave/interval/reverse phases and its actual forest and loop
suffix runs, with the six observations at reverseState. The conclusion does NOT
assert those observations at the final helper state.

Exact domain: prepared unapplied correction, fixed-vertex paper scope, finite
normal native runs and independent recorded had_succ/had_pred flags. Original
maintained graph/DFS storage, self and loop roles and exclusions, native original
payload/item typing, forest role72 and lp attributes distinct from self remain
ordinary BEFORE requirements. The literal helper root additionally requires
original lp role71. The interval root still takes the original child receiver
in its selected native phase run, but the helper root derives that binding from
the actual complete helper run. No row-selection/completeness hypothesis, AFTER
content/storage certificate, unchanged dry/cleanup state or SourceOuterMemory.
Fixed-vertex newly_added=[] and recorded guards are not yet derived from the
concrete insertion preamble; these remain explicit caller-binding gaps.

Acceptance met for the reverse-state boundary, source-ordered saved-input
protection, and literal helper child/tuple binding. Whole helper and whole
rejection remain partial. Next sourceUfDryReject_restoreForest_dfsFields must
derive row-state ownership/saved forest/link protection, use the actual forest
run to retain six DFS observations, then compose actual loop suffix and
sourceUfDryReject_restoreHelper_observations. Original forest key coverage,
chronological DSU role71/entry, recorded guard membership, newly_added emptiness,
rejection counter/return/raise, all rejection/fallback/rebuild paths and the
chronological Jungle/graph/read/self/operand/semantic-node layout remain open.
D1/D2, repair/caller, totality and physical/cost tasks are separate. R01, D3,
snapshot_binding and both papers remain incomplete. Correction prepared/unapplied;
original sources, audited counterexample and previous proofs are retained.

Validation: exact Lean4.35.0-rc3, one changed target checked once in each focused
command: sequence 1 compiled/346 exact cache hits; helper segment 1 compiled/347
exact cache hits. No failures; the harmless unused private childComplete warning
is retained. New source binding inherits all preceding source hashes and exact
prepared/frozen registration, reject, dry-call and helper AST guards. No original
source, checker, resource-limit or correction change. No manual full audit or
unchanged Lean recheck. Full controller audit and immutable capture remain
external. Goal active; no whole ledger status promotion.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-reject-sequence.py','make-uf-reject-helper-segment.py','prepare-uf-reject-sequence-register.py','lnf-uf-reject-sequence-register.py','lnf-uf-reject-sequence-register.log','validate-uf-reject-sequence.py']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,346),(1,347)]
assert not r['whole_scopes_closed']
print('Validated two UF interval/reverse and literal helper-segment roots, inherited source guards and checked-source evidence; whole scopes partial.')
