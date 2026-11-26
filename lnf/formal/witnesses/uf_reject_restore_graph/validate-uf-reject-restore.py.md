import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast,hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_reject_restore_graph'
module='SourceUfRejectRestoreGraph';source=f/'LNF/Reducible'/f'{module}.lean'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfReject_restoreHelper_graphFrame']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
priorModule='SourceUfRestoreGraphFrames'
priorRoot='LNF.Reducible.DfsD3.sourceUfInsertionRestore_graphDictionaryFrame'
assert priorRoot in row['proof_roots']
assert '#print axioms '+priorRoot in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+priorModule in (f/'LNF.lean').read_text()
assert (f/'LNF/Reducible/SourceUfRestoreGraphFrames.lean').read_bytes()==(f/'witnesses/uf_restore_graph_frames/SourceUfRestoreGraphFrames.lean.md').read_bytes()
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
review='# R01 turn246: original caller to complete helper graph frame\n\nTwo registered finite clauses: prior paused sourceUfInsertionRestore_graphDictionaryFrame\nis now registered without unchanged rechecking. New sourceUfReject_restoreHelper_graphFrame\nderives ALL helper-entry dictionary-frame premises from ORIGINAL source-domain\nstorage and actual capture, registration, paired insertion, DFS, dry call and\nconditional cleanup. It proves both graph dictionary heap objects identical\nto helper entry, all native sets at helper entry identical after the COMPLETE\nhelper, and equality of the complete owner map.\n\nExact original domain: maintained backend/successor storage and predecessor\nregistry; auxiliary loop parent/type roles and snapshot exclusions; self role\nwith exclusions; lp native attribute object, lp/self separation and role71;\nforest72; payload reads and original forest item object typing. Actual runs are\nnormal source executions; no desired AFTER heap/content/read/frame/storage or\nSourceOuterMemory premise is supplied. The phase run assumptions do NOT prove\nnormal completion, dispatch, rejection or whole source correctness.\n\nProof derives capture/registration owner retention and probed CallerGraphStorage;\nthen actual dry allocation/set/find execution preserves live tree fields and\nold owners. Cleanup native set effects preserve the tree field registry and\nnon-set heap objects. Saved-input lemmas bind the outer tuple after cleanup.\nOriginal tree.succ is read from the actual snapshot constructor; tree receiver\nframes and actual dry/cleanup writes transport that read. Existing source\nforestReceiver and named-field frames transport lp.djs_forest. Original owner\nroles distinguish every shallow dictionary target from graph role5, including\nforest72. The complete helper dictionary frame then applies separately to both\ngraph dictionaries; generic native-set and owner frames compose directly.\n\nAcceptance for these finite clauses met under pinned Lean4.35.0-rc3: prior\nhelper attempt4 one compiled/353 cache; new bridge attempt2 one compiled/354\ncache. Attempt1 also passed, with two unused private-domain inputs, removed\nbefore final build. Prior failed helper attempts retained in the prior witness\ndirectory. No whole ledger row promoted. Original sources, prepared correction,\nold proofs/checkers/resource guards are unchanged.\n\nNext exact lemma: sourceUfReject_restoreHelper_pairedRollback. Compose the\nphase-edge-input paired rollback with the complete helper graph dictionary/set\nframes. Derive fixed-vertex no-registration and flag bindings from actual\npreamble guards before claiming original caller rollback. Actual self.succ/\nself.pred, dispatch, counter/return order, fallback/rebuild, original forest\ncoverage/DSU role71, chronological Jungle/graph/read/self/operand/semantic-node\nlayout remain open. D1/D2, repair/caller, totality, physical/cost and both papers\nremain incomplete. Recursive source binding remains pending prior 256MiB\nfailures; focused frozen hashes/AST inputs do not discharge it. Correction\nprepared/unapplied; general_restoration_proved=false; Goal active.\n'
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-reject-restore-graph.py','lnf-uf-reject-restore-register.py','lnf-uf-reject-restore-register.log','validate-uf-reject-restore.py','lnf-uf-reject-restore-graph-1.log','lnf-uf-reject-restore-graph-1-lean.log','SourceUfRejectRestoreGraph-attempt1.lean']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
name='CHECKED_'+module+'.lean.md';raw=source.read_bytes();(a/name).write_bytes(raw)
(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,353),(1,354)]
assert not r['whole_scopes_closed']
assert r['recursive_source_binding_validation']=='pending_resource_failure'
print('Validated two focused-pass roots, evidence hashes and focused source inputs; paired rollback/guard composition and recursive source binding remain pending. Whole scopes partial.')
