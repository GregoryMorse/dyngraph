import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast,hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_reject_guards'
module='SourceUfRejectGuardBinding';source=f/'LNF/Reducible'/f'{module}.lean'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfReject_fixedVertex_guardBinding','LNF.Reducible.DfsD3.sourceUfReject_nativeRowRollback']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
# Focused NEW preamble binding only. This does not impersonate the failed
# recursive prefix checker or certify full source-binding completion.
sys.path.insert(0,str(f.resolve()))
from source_dfs_d3_binding import digest,FROZEN
prior=f/'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING.json'
b=json.loads(prior.read_text())
original=Path('lnf/lnf_inc_unionfind.py').read_bytes()
prepared=(f/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
assert hashlib.sha256(original).hexdigest()==b['original_uf_source_sha256']
assert hashlib.sha256(prepared).hexdigest()==b['prepared_uf_source_sha256']
for name,sha in FROZEN.items():assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==sha
cls=next(n for n in ast.parse(prepared).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
insertion=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='insert_edge')
assert [digest(n) for n in insertion.body[1:6]]==b['prepared_registration_statements_ast_sha256']
assert [digest(n) for n in insertion.body[6:9]]==b['prepared_candidate_dfs_statements_ast_sha256']
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','recursive_prefix_validation':'pending_256MiB_resource_failure','focused_preamble_ast_and_frozen_source_hash_check':'passed','prepared_correction_applied':False,'prior_product_sha256':hashlib.sha256(prior.read_bytes()).hexdigest(),'prior_checker_sha256':hashlib.sha256((f/'source_uf_dry_reject_whole_helper_binding.py').read_bytes()).hexdigest(),'lean_module_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'roots':roots,'whole_scope_closed':False}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
review='''# R01 turn241: fixed-vertex preamble and native graph-row rollback

Exact claim: sourceUfReject_fixedVertex_guardBinding derives newly_added=[]
and registered=captured after an actual snapshot and registration, and derives
had_succ/had_pred from original successor/predecessor integer memberships.
BEFORE premises: typed succ/pred dictionaries, existing succ x/y reads, pred y
read, and native integer succ x / pred y rows. Explicit succ/pred receivers;
fixed-vertex edge updates, including x=y and either original edge membership.
Self.succ/self.pred receiver binding to these parameters remains residual.

sourceUfEdgeWasPresent performs native dictionary-key membership, short circuits
false when absent, and otherwise reads the native selected set membership.
SourceUfInsertionPreambleRun sequences actual snapshot capture, those pure
membership reads, and complete SourceUfCallerRegistrationRun. The snapshot
existing-object frame preserves original dictionary/set reads; original endpoint
presence reduces the actual deduplicated newly_added list to empty. The actual
empty registration loop derives identity; native reads derive the two recorded
flags. No desired AFTER read/storage/content, unchanged dry state, or
SourceOuterMemory is supplied. This is not a new-node lifecycle theorem.

sourceUfReject_nativeRowRollback: actual native add followed by conditional
native discard restores EVERY integer membership and native row uniqueness.
If originally present, cleanup skips (its transition final=added); otherwise
actual discard runs. Native membership theorems, object/list injection and
original membership cancel insertion/deletion. Final=before is not assumed.
Enumeration may change; heap/list or physical bit-for-bit equality is not
claimed. This theorem models consecutive native row operations; it does not
assume or prove graph preservation across intervening DFS/dry/helper calls.

Lean acceptance met for these two finite clauses; pinned Lean4.35.0-rc3 compiled
one changed module with 349 exact cache hits, without warnings. First Lean
attempt failed on omitted implicit guard values and core list/object injection
names; corrected proof passed attempt2. Failed source/generator/log retained.
Both roots/imports/axiom-print declarations are registered on the partial
snapshot_binding row, with no status promotion. Full controller audit is external.

Focused source review: unchanged prepared preamble statements [1:6], paired
add/incremental-DFS [6:9], original/prepared UF source hashes, and frozen DFS/
graph hashes match the preceding binding. The lightweight focused check passes
and records its precise scope separately. ALL recursive prefix validation is
explicitly PENDING: initial nested import hit recursion depth; immutable ancestor
preloading then hit the unchanged 256 MiB cap during original AST parsing.
Even the UNCHANGED preceding checker in a separate child, without --write,
inheriting the same cap and cgroup, hit that cap. Four failed logs and drafts
are retained. No limit was raised or bypassed; no old checker/source/guard was
edited. The unvalidated extension draft is quarantined as evidence, with no
live new binding or falsely certified product. Controller audit does not by
itself discharge this explicit pending source-binding subclause.

Next exact lemma/tactic: sourceUfReject_graphRows_afterDry. Derive graph
references/row preservation through actual incremental DFS and dry calls from
native graph registry/ownership frames. Compose paired add and flag-bound
cleanup using nativeRowRollback, quantifying all rows and addressing aliases.
Then bind concrete reject dispatch and cleanup/helper/counter/return order,
reusing passed sourceUfDryReject_restoreHelper_observations. Original forest
coverage and DSU role71/entry need legal-history binding. Chronological Jungle/
graph/read/self/operand/semantic-node layout, full rejection/fallback/rebuild,
D1/D2, repair/caller, totality and physical/cost remain separate open scopes.
The audited UF rejection witness and prior proofs remain unchanged. Correction
is prepared/unapplied; general_restoration_proved remains false. Whole R01,
D3, snapshot_binding and both papers incomplete; persistent Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-reject-guards-attempt1.py','make-uf-reject-guards.py','prepare-uf-reject-guards-register.py','lnf-uf-reject-guards-register.py','lnf-uf-reject-guards-register-recursive.py','lnf-uf-reject-guards-register.log','lnf-uf-reject-guards-register-attempt1.log','lnf-uf-reject-guards-register-attempt2.log','lnf-uf-reject-guards-register-attempt3.log','lnf-uf-reject-guards-register-attempt4.log','uf-reject-guards-binding-template.py','validate-uf-reject-guards-planned.py','validate-uf-reject-guards.py','lnf-uf-reject-guards-1.log']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for name,raw in [('CHECKED_'+module+'.lean.md',source.read_bytes()),('PENDING_source_uf_reject_guards_binding.py.md',(a/'PENDING_source_uf_reject_guards_binding.py.md').read_bytes())]:
 (a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,349)]
assert not r['whole_scopes_closed']
assert r['recursive_source_binding_validation']=='pending_resource_failure'
assert not (f/'source_uf_reject_guards_binding.py').exists()
assert not (f/'UF_REJECT_GUARDS_SOURCE_BINDING.json').exists()
print('Validated two focused-pass Lean roots and focused preamble AST/hash checks; recursive prefix pending preserved 256MiB failure. Whole scopes partial.')
