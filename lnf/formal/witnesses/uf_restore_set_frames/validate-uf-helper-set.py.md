import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast,hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_restore_set_frames'
module='SourceUfRestoreSetFrames';source=f/'LNF/Reducible'/f'{module}.lean'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfInsertionRestore_setFrame','LNF.Reducible.DfsD3.sourceUfInsertionRestore_owners']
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
review="""# R01 turn244: complete actual helper native-set and owner frames

Exact closed clauses: sourceUfInsertionRestore_setFrame preserves EVERY
pre-existing native set object through the COMPLETE actual normal prepared
SourceUfInsertionRestoreRun. sourceUfInsertionRestore_owners proves equality
of the complete owner map. Neither theorem assumes a desired AFTER state,
frame or content, SourceOuterMemory, receiver separation, or a legal-history
certificate. Set preservation requires only BEFORE native-set typing, with
arbitrary values; owner equality requires only the actual helper execution.

Proof follows every actual write: prefix attribute assignments; child row
slices and dictionary clear/update; interleaved parent dictionary, root array
and optional-level dictionary; interval row slices/clear-update; reverse
clear/update; forest rebind/clear-update; arbitrary saved-value loop of native
parent/rank attribute assignments; loop dictionary rebind/clear-update, count
slice and work/last_size assignments. Native source typing separates a set
object from array/dictionary/attribute write receivers. Row and link loops
are proved by induction; all component frames compose through the literal
helper constructor. No new runtime model/constructor or source binding is
introduced. Original helper models and prepared source are unchanged.

Acceptance for these two finite clauses is met under Lean4.35.0-rc3, focused
build attempt3: one changed module, 352 exact cache hits. Initial check found
dependent elimination of snapshot.level; abstracting the actual optional
restore value before case splitting resolves it. Attempt2 needed explicit
owner-equality types; generic actual-run lemmas supply them. The failed source/log and
checked source/generator/evidence are retained with hashes. Both roots/import
and axiom-print declarations are registered on partial snapshot_binding with
no whole-row promotion. Controller full audit remains external.

This is a necessary PART of sourceUfReject_restoreHelper_graphFrame, not the
whole graph-frame result. Graph SET rows are protected; graph DICTIONARIES
could also be dictionary write targets without the original tuple, native
field and ownership binding. Owner equality provides the next composition
bridge. Dictionary preservation is explicitly still open and cannot be
inferred from set preservation or owner equality alone. Fixed-vertex scope
of the paper remains unchanged. Native set enumeration is actually unchanged
through this helper, but paired add/discard cancellation establishes integer
membership only and does not imply original enumeration or physical identity.

Next exact lemma/tactic: sourceUfInsertionRestore_graphDictionaryFrame.
Case the actual outer tuple unpack to bind target addresses. Preserve original
succ and djs_forest attribute reads through prefix named-field and native
array/dictionary attribute frames. Use role5 separation and the existing
interleave private frame, then address/role dictionary frames through child,
interval, reverse, forest, parent and type clear/update receivers. Derive those
BEFORE role/separation and tuple/field domains from original capture/history,
then compose with the new set/owner frames and pairedGraphRollback.

Focused original/prepared/frozen source hashes and preamble/candidate AST
inputs match the preceding product; recursive source-binding validation remains
PENDING the PRIOR unchanged 256MiB failures under witnesses/uf_reject_guards.
It was not rerun or bypassed; no checker, limit or new binding product changed.
Actual preamble flags/self.succ/self.pred, reject dispatch/cleanup/helper/
counter/return chronology, original forest coverage/DSU role71, chronological
Jungle/graph/read/self/operand/semantic-node layout, full rejection/fallback/
rebuild, D1/D2, repair/caller, totality and physical/cost remain open. Whole
R01/D3/snapshot_binding and both papers incomplete. UF witness/prior proofs
retained; correction prepared/unapplied; general_restoration_proved=false.
Persistent full-paper Goal active.
"""
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-helper-set-frames.py','lnf-uf-helper-set-register.py','lnf-uf-helper-set-register.log','validate-uf-helper-set.py','lnf-uf-helper-set-frames-1.log','lnf-uf-helper-set-frames-2.log','SourceUfRestoreSetFrames-attempt1.lean','SourceUfRestoreSetFrames-attempt2.lean']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
name='CHECKED_'+module+'.lean.md';raw=source.read_bytes();(a/name).write_bytes(raw)
(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,352)]
assert not r['whole_scopes_closed']
assert r['recursive_source_binding_validation']=='pending_resource_failure'
print('Validated two focused-pass roots, evidence hashes and focused source inputs; helper graph dictionary protection and recursive source binding remain pending. Whole scopes partial.')
