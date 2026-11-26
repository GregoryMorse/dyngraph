import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast,hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_reject_graph_frames'
module='SourceUfRejectGraphFrames';source=f/'LNF/Reducible'/f'{module}.lean'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfDryRunExtend_setFrame','LNF.Reducible.DfsD3.sourceUfReject_graphRows_afterDry','LNF.Reducible.DfsD3.sourceUfReject_insertedStorage']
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
review="""# R01 turn242: UF dry-extension set and graph frames

Exact claim and acceptance: sourceUfDryRunExtend_setFrame protects heap value
and owner of EVERY originally typed native set through the actual dry extension.
No address nonalias is assumed: fresh body/work allocation derives separation.
DSU compression attribute writes, set pop, predecessor scan and recursive loop
are handled by induction over actual source runs. Only body/work sets mutate.

sourceUfReject_graphRows_afterDry composes the existing actual insertion DFS
GraphPayloadFrame with the new set frame and existing dictionary frame. Both
graph dictionaries and EVERY original dictionary-referenced row/read/owner are
preserved through DFS and dry extension, including non-endpoint and aliased
rows. Its BEFORE domain is CallerGraphStorage at the insertion phase. It does
not assume unchanged AFTER state, reads or storage. sourceUfReject_insertedStorage
derives that phase storage from original maintained storage, predecessor graph
registry, parent/type/self ownership and exclusions, lp typing/difference,
forest ownership and actual capture/registration/edge runs. This reuses the
existing capture history, registration frames and native edge storage theorem.
No SourceOuterMemory premise or new source-run constructor is introduced.

Pinned Lean4.35.0-rc3 focused build passed: one changed module, 350 exact cache
hits. First attempt failed only on an unresolved implicit work-set address;
the explicit constructor binder fixes it. All three roots/import/axiom-print
entries are registered on partial snapshot_binding, without status promotion.
Controller full audit remains external. Source hashes and focused prepared
preamble/candidate AST binding inputs match the existing product. Recursive
source-binding validation remains explicitly pending the PREVIOUS unchanged
256MiB failures (retained under witnesses/uf_reject_guards); no repeated
recursive check, limit increase, bypass or live new binding is claimed.

Exact next lemma/tactic: first lift set/dictionary protection through the
actual SourceUfDryCallRun wrapper, then sourceUfReject_pairedGraphRollback.
Compose actual paired insertion, recorded membership flags and conditional
cleanup with sourceUfReject_nativeRowRollback, quantifying every row. Address
successor/predecessor row aliasing explicitly; derive any needed separation
from chronological legal-history layout. Preserve extensional set semantics:
no list enumeration equality or physical identity is implied by rollback.

Self.succ/self.pred receiver binding, cleanup/helper/counter/return order and
concrete reject dispatch remain open; reuse whole-helper observations. Original
forest coverage/DSU role71 and chronological Jungle/graph/read/self/operand/
semantic-node address layout remain open. General rejection/fallback/rebuild,
D1/D2, repair/caller, totality, physical/cost and both papers remain incomplete.
UF witness/prior proofs unchanged; correction prepared/unapplied and
 general_restoration_proved=false. Persistent full-paper Goal remains active.
"""
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-reject-graph-frames.py','lnf-uf-reject-graph-frames-register.py','lnf-uf-reject-graph-frames-register.log','validate-uf-reject-graph-frames.py','lnf-uf-reject-graph-frames-1.log']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
name='CHECKED_'+module+'.lean.md';raw=source.read_bytes();(a/name).write_bytes(raw)
(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,350)]
assert not r['whole_scopes_closed']
assert r['recursive_source_binding_validation']=='pending_resource_failure'
print('Validated three focused-pass roots, evidence hashes and focused source inputs; recursive source-binding validation pending. Whole scopes partial.')
