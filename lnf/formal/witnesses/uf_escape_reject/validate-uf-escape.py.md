import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_escape_reject'
sys.path.insert(0,str(f.resolve()))
import source_uf_escape_reject_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_ESCAPE_REJECT_SOURCE_BINDING.json').read_bytes()
product=json.loads(raw);roots=product['proof_roots'];assert len(roots)==6
assert product['whole_scope_closed'] is False and product['correction_applied'] is False
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for module in leaf.MODULES:assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
review='''# R01 turn248: complete dry ESCAPE rejection and counter/return

Exact claim and domain review: sourceUfReject_dryEscape_snapshotObservations
binds the actual prepared `verdict == "ESCAPE": return reject()` path to
conditional successor/predecessor cleanup, the fixed-vertex empty deletion loop,
complete restore helper, rejected_ops increment and False/ValueError logical
completion. Native integer rejected_ops and native Boolean irreducible_is_error
are explicit source-domain restrictions. This is ordinary finite source memory;
logical exception tags do not model physical Python exception construction.

The whole statement reuses the ORIGINAL-domain snapshot theorem: maintained
backend/pred registry; loop/self role exclusions; native lp typing, lp/self
separation and role71; forest72; payload/item typing; integer graph rows/x-y
reads; original forest key coverage. The actual preamble derives empty
registration and recorded membership flags. Actual normal phase execution is
required. There is no desired AFTER frame/read/content/storage, unchanged probe
or SourceOuterMemory input. The increment reads helper-entry count, not a
silently assumed original count. The theorem does NOT yet claim that count is
the pre-call count. Actual dry-call dispatch excludes x=y even though the
underlying alias-safe restoration theorem permits it.

Proof: generic native attribute assignment preserves every other named field,
all subscripts and every integer native-set membership. Native nonattribute
objects cannot alias the counter receiver, derived by typing. Original DFS
child/interval row typing comes from snapshot dictionary-list views, with
independent native iteration orders (not assumed equal). These frames transport
all previous graph dictionary/row memberships, DFS auxiliary/reverse/child/
interval observations, loop parents/types/counts, work/last_size, forest object
and original item parent/rank observations through the counter write. Logical
completion is exactly the error-flag branch after that write.

Acceptance: pinned Lean4.35.0-rc3 passed two changed targets, one compiled/357
cache and one compiled/358 cache. Six public theorem roots registered. Failed
attempts and checked final sources retained with SHA256. New finite leaf
checker guards exact prepared reject AST, dry-call/ESCAPE adjacency, original/
prepared/frozen source hashes and proof hashes. It records the immutable prior
binding product hash WITHOUT discharging or rerunning the pending recursive
prefix gate. Existing checker/resource limits are unchanged.

Finite next gap/criterion: sourceUfReject_dryEscape_originalCounter should derive
the original rejected_ops read at helper exit through actual phase frames and
then conclude final rejected_ops = original + 1. Do not supply an AFTER count
read/equality. Next caller receiver/history binding remains necessary.

Residual: early direct rejection, fallback/rebuild, original forest coverage/
DSU role71 from chronological construction, self.succ/self.pred binding,
chronological Jungle/graph/read/self/operand/semantic-node layout, totality,
accepted repair/caller correctness, D1/D2 and physical/cost tasks remain open.
D3/snapshot_binding and both papers remain partial. The original UF refutation,
prior proofs and source editions are retained. Correction prepared_unapplied;
general_restoration_proved=false. Goal active. No whole ledger row promoted.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[Path('/tmp')/name for name in ['make-uf-escape-reject.py','make-uf-escape-binding.py','prepare-uf-escape-registration.py','lnf-uf-escape-register.py','lnf-uf-escape-register.log','validate-uf-escape.py','SourceUfRejectReturn-attempt1.lean','SourceUfEscapeReject-attempt1.lean','lnf-uf-reject-return-1.log','lnf-uf-escape-reject-1.log']]
paths += [f/'source_uf_escape_reject_binding.py',f/'UF_ESCAPE_REJECT_SOURCE_BINDING.json']
paths += [f/'LNF/Reducible'/f'{m}.lean' for m in leaf.MODULES]
for path in paths:
 name=path.name+'.md';data=path.read_bytes();(a/name).write_bytes(data)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,357),(1,358)]
assert r['recursive_source_binding_validation']=='pending_resource_failure'
assert not r['whole_scopes_closed']
print('PASS: six focused Lean roots, exact finite ESCAPE/reject AST leaf and evidence hashes. Whole scopes partial; recursive prefix and original-counter conservation remain open.')
