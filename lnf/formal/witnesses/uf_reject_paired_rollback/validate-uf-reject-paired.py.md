import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast,hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_reject_paired_rollback'
module='SourceUfRejectPairedRollback';source=f/'LNF/Reducible'/f'{module}.lean'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.'+n for n in ['sourceUfDryCall_setFrame','sourceUfDryCall_dictionaryFrame','sourceUfReject_graphRows_afterDryCall','sourceUfReject_pairedGraphRollback']]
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
review="""# R01 turn243: actual dry call and alias-aware paired graph rollback

Exact claim: sourceUfDryCall_setFrame and dictionaryFrame lift existing
callee frames through the ACTUAL dispatch and fresh singleton seed allocation.
Every BEFORE typed native set/dictionary retains its heap object and owner.
sourceUfReject_graphRows_afterDryCall composes actual insertion DFS and the
complete dry wrapper, preserving both graph dictionaries, ALL original
referenced rows/reads/owners and derived current graph registries.

sourceUfReject_pairedGraphRollback composes actual paired add, insertion DFS,
complete SourceUfDryCallRun and SourceUfRejectGraphCleanupRun. Acceptance:
BOTH graph dictionaries equal their original objects; for EVERY original
reference in either dictionary the final read agrees and EVERY integer
membership equals the original. This is general native membership algebra,
not replay, and permits endpoint row aliases, x=y, non-endpoint aliases and
all four combinations of original membership. No separation premise added.
Conditional discards use independent recorded flags with BEFORE equivalences
to original successor/predecessor memberships. Their actual guard derivation
through snapshot/preamble was proved in sourceUfReject_fixedVertex_guardBinding;
composition of those original-phase domains into one public caller root is
still residual. Current graph registries and reads are derived, not supplied
as desired AFTER premises. No SourceOuterMemory or unchanged dry heap is used.

Proof: seed freshness frames preserve objects/owners. Existing source DFS
GraphPayloadFrame and graph registry expose all rows; actual dry-call frames
protect them. Existing native paired add membership formula and a new private
actual conditional-discard membership formula compose. A pointwise Boolean/
address/candidate case split proves general add/conditional-discard cancellation,
including shared receiver cases. The derived intermediate row frame transports
that formula, with graph dictionaries protected by actual non-set frames.

Domain: fixed-vertex edge updates in prepared, unapplied correction. Original
CallerGraphStorage, succ[x]/pred[y] references and original-membership-bound
flags; actual normal runs of add/DFS/dry/cleanup. It does not yet establish
that concrete rejection dispatch chooses these runs, or that the helper suffix
preserves this graph result. Native set enumeration or physical identity is
not claimed. Malformed/non-normal executions and totality are not certified.

Pinned Lean4.35.0-rc3 focused check passed on attempt3; one changed module,
351 exact cache hits. Attempts1/2 retained: explicit intermediate heap,
non-set constructor reduction, final equality type, and conditional function
application simplification were repaired. Four public roots/import/axiom-print
entries registered on partial snapshot_binding, with no status promotion.
Controller audit remains external. Focused original/prepared/frozen source
hashes and prepared preamble/candidate AST inputs match the prior product.
Recursive source-binding validation remains PENDING the PRIOR unchanged
256MiB failures (witnesses/uf_reject_guards); it was not rerun or bypassed.
No source/checker/limit changed and no new binding product is claimed.

Next exact lemma/tactic: sourceUfReject_restoreHelper_graphFrame. Induct the
actual helper restore prefix/row loops/forest links/loop suffix; use existing
native type and role disjointness frames to protect graph dictionaries/sets.
Compose with pairedGraphRollback and complete helper observations. Then bind
actual preamble flags, self.succ/self.pred, reject dispatch and cleanup/helper/
counter/return chronology. Original forest coverage/DSU role71, chronological
Jungle/graph/read/self/operand/semantic-node layout, full rejection/fallback/
rebuild, D1/D2, repair/caller, totality and physical/cost remain open. Both
papers and whole R01/D3/snapshot_binding incomplete. Audited witness and prior
proofs retained; correction prepared/unapplied; general_restoration_proved=false.
Persistent Goal active.
"""
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-reject-paired.py','lnf-uf-reject-paired-register.py','lnf-uf-reject-paired-register.log','validate-uf-reject-paired.py','lnf-uf-reject-paired-1.log','lnf-uf-reject-paired-2.log','SourceUfRejectPairedRollback-attempt1.lean','SourceUfRejectPairedRollback-attempt2.lean']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
name='CHECKED_'+module+'.lean.md';raw=source.read_bytes();(a/name).write_bytes(raw)
(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,351)]
assert not r['whole_scopes_closed']
assert r['recursive_source_binding_validation']=='pending_resource_failure'
print('Validated four focused-pass roots, evidence hashes and focused source inputs; recursive source-binding validation pending. Whole scopes partial.')
