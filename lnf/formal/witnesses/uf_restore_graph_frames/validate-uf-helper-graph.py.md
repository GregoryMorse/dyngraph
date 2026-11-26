import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast,hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_restore_graph_frames'
module='SourceUfRestoreGraphFrames';source=f/'LNF/Reducible'/f'{module}.lean'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfInsertionRestore_graphDictionaryFrame']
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
review='# R01 turn245: complete helper graph dictionary frame\n\nExact clause: sourceUfInsertionRestore_graphDictionaryFrame protects one\nBEFORE native graph dictionary through the COMPLETE normal prepared helper.\nEntry premises: graph dictionary native typing and role5 ownership; saved\nouter tuple contents; tree field registry; original tree.succ and lp.djs_forest\nreads; forest role72 ownership; non-graph owners for child/interval/reverse/\nloop-parent/loop-type dictionary targets. These are helper-entry premises,\nNOT yet original caller/history conclusions. No AFTER frame/content/read,\nSourceOuterMemory, inner snapshot equality or row selection premise is used.\n\nThe actual outer unpack binds tree, intervals, reverse and loop receivers.\nThe source tree.succ read survives prefix scalar writes and arbitrary child\narray slices, binding the actual child dictionary receiver. Native array and\nattribute mutations preserve graph dictionaries. The transported tree field\nregistry derives private graph storage preservation through parent/root/\noptional-level restores. Entry target ownership derives dictionary receiver\nseparation. The lp.djs_forest read survives prefix, child, interleave, interval\nand reverse writes, then the literal lp assignment; this binds the forest\nreceiver with role72, separating graph role5. Existing forest/link and loop\nframes finish the normal helper. No new runtime constructor or source binding.\n\nLean4.35.0-rc3 focused build attempt3: one compiled module, 353 exact cache\nhits. Failed attempts and Lean diagnostics retained: reserved identifier, then\nexplicit OwnedHeap equality needed to transport tree registry across unchanged\nowners. One root/import/axiom declaration registered on partial snapshot_binding.\nController audit remains external. No whole claim promotion.\n\nNext: sourceUfReject_restoreHelper_graphFrame. Derive ALL helper-entry premises\nfrom original capture/registration/DFS/dry/cleanup; compose dictionary frame\nwith passed set/owner frames and pairedGraphRollback. Chronological caller\nlayout/dispatch/counter/return, original forest coverage/DSU role71, preamble\nself.succ/self.pred bindings, full rejection/fallback/rebuild, D1/D2, repair/\ncaller, totality, physical/cost and both papers remain open. Recursive source\nbinding remains pending prior unchanged 256MiB failures, not rerun or bypassed.\nFocused frozen hashes/preamble AST inputs do not discharge recursive binding.\nPrior witness/proofs preserved; correction prepared/unapplied and\n general_restoration_proved=false. Persistent Goal active.\n'
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-graph-frame.py','lnf-uf-helper-graph-register.py','lnf-uf-helper-graph-register.log','validate-uf-helper-graph.py','lnf-uf-helper-graph-frames-1.log','lnf-uf-helper-graph-frames-2.log','lnf-uf-helper-graph-frames-1-lean.log','lnf-uf-helper-graph-frames-2-lean.log','SourceUfRestoreGraphFrames-attempt1.lean','SourceUfRestoreGraphFrames-attempt2.lean']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
name='CHECKED_'+module+'.lean.md';raw=source.read_bytes();(a/name).write_bytes(raw)
(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,353)]
assert not r['whole_scopes_closed']
assert r['recursive_source_binding_validation']=='pending_resource_failure'
print('Validated one focused-pass root, evidence hashes and focused source inputs; original caller/helper domain composition and recursive source binding remain pending. Whole scopes partial.')
