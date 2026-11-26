import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast,hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_restore_paired_observations'
modules=['SourceUfRestorePairedRollback','SourceUfSnapshotObservations']
sources=[f/'LNF/Reducible'/f'{m}.lean' for m in modules]
roots=['LNF.Reducible.DfsD3.'+n for source in sources for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfReject_restoreHelper_pairedRollback','LNF.Reducible.DfsD3.sourceUfReject_restoreHelper_snapshotObservations']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for module in modules:assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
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
manifest={'schema_version':1,'claim_id':'red:inline:snapshot_binding','recursive_prefix_validation':'pending_256MiB_resource_failure','focused_preamble_ast_and_frozen_source_hash_check':'passed','prepared_correction_applied':False,'prior_product_sha256':hashlib.sha256(prior.read_bytes()).hexdigest(),'prior_checker_sha256':hashlib.sha256((f/'source_uf_dry_reject_whole_helper_binding.py').read_bytes()).hexdigest(),'lean_modules_sha256':{source.name:hashlib.sha256(source.read_bytes()).hexdigest() for source in sources},'roots':roots,'whole_scope_closed':False}
(a/'FOCUSED_BINDING_INPUTS_PENDING_PREFIX.json').write_text(json.dumps(manifest,indent=2)+'\n')
review="""# R01 turn247: complete helper paired rollback and snapshot observations

Exact claim: the actual fixed-vertex preamble binds empty registration and the
had-edge flags. Paired insertion, insertion DFS, dry call, conditional cleanup
and COMPLETE normal restore helper preserve the original successor/predecessor
dictionary objects and every original graph-row integer membership. Both row
aliasing and x=y are admitted. This is extensional set membership, not native
set enumeration order or physical equality.

The combined theorem conjoins that result with the existing original-source
DFS, reverse/interval/child rows, loop parents/types/counts, scheduler work and
last_size, UF forest object and all original item parent/rank observations.
The proof applies existing snapshot results, rather than replacing their domain.

Domain: ORIGINAL maintained backend/successor storage and predecessor registry;
auxiliary roles/exclusions; self ownership/exclusions; native lp typing,
lp/self separation and role71; forest72; payload reads and old forest item
typing; original integer graph sets and x/y row reads. Combined theorem requires
original forest key coverage. Actual normal phase runs are premises. No desired
AFTER read/content/frame/storage, saved-content equality or SourceOuterMemory
is supplied. Owner and helper-entry frames are derived with existing lemmas.

Acceptance: two focused Lean4.35.0-rc3 passes, one compiled/355 cache and one
compiled/356 cache. No unchanged recheck. One failed paired proof attempt is
retained; its function equality was fixed by introducing the integer argument.
Whole ledger scopes remain partial. Original source, prepared source, witnesses,
checker/resource guards and prior proofs are preserved. Correction remains
prepared_unapplied and general_restoration_proved=false.

Finite next gap: sourceUfReject_rejectionDispatch must bind actual reject branch,
cleanup/helper and rejected_ops increment/return chronology to these observations.
The theorem does not yet prove actual rejection dispatch or normal completion.
Actual self.succ/self.pred receiver binding, original forest coverage/DSU role71
from chronological construction, chronological Jungle/graph/read/self/operand/
semantic-node layout, fallback/rebuild, D1/D2, repair/caller, totality and
physical/cost remain open. Both papers and Goal remain incomplete/active.
Recursive source-binding validation remains pending preserved 256MiB failures;
focused frozen hashes and AST inputs below do not discharge that gate.
"""
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-helper-paired.py','make-uf-snapshot-observations.py','prepare-uf-paired-registration.py','prepare-uf-paired-validator.py','lnf-uf-paired-register.py','lnf-uf-paired-register.log','validate-uf-paired.py','lnf-uf-helper-paired-1.log','lnf-uf-helper-paired-1-lean.log','SourceUfRestorePairedRollback-attempt1.lean']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for source in sources:
 name='CHECKED_'+source.name+'.md';raw=source.read_bytes();(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,355),(1,356)]
assert not r['whole_scopes_closed']
assert r['recursive_source_binding_validation']=='pending_resource_failure'
print('Validated two focused-pass roots, evidence hashes and focused source inputs; actual rejection dispatch and recursive source binding remain pending. Whole scopes partial.')
