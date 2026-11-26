import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_dry_call_restore_sequence';modules=['SourceUfDryCallRestoreSequence','SourceUfDryCallDfsFields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
binding=json.loads((f/'UF_DRY_CALL_RESTORE_SEQUENCE_SOURCE_BINDING.json').read_text())
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:
 assert r in row['proof_roots']
 assert '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:
 assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
 assert binding['lean_modules_sha256'][m] == hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()
review='''# R01 turn230 actual UF source-ordered six-field DFS restoration

Exact claim: the actual prepared UF caller probe, followed by its restore prefix and literal child/parent-root-optional-level/interval/reverse segment, restores all original six-field DFS observations. Five universal roots establish child-entry saved interval memory, source-ordered two-row restoration, reverse restoration, saved auxiliary inputs and the complete six-field observed result. Both original row dictionaries and every original referenced array are restored with native dictionary ordering. Parent dictionary, root list, enabled level dictionary and reverse dictionary contents are proved; absent snapshot level imposes no extra level-output observation.

The full original BEFORE domain includes maintained successor/predecessor storage, admissible loop/self roles, lp/forest and payload/item typing. The theorem uses actual capture, source-selected registration, paired add, actual incremental DFS, source-selected dry call and prefix, then actual source restore subphases. Row selections are literal capture reads plus original payload values; coverage is original key-order coverage. The actual insertion adapter's BEFORE Jungle/clock/graph/read premises remain explicit and are not yet derived for the UF caller. Fixed-vertex edge-update paper scope is unchanged. Registration is an internal correction dependency.

Child-entry memory uses the existing actual caller-prefix storage bridge and saved-input/row-frame roots. Old roles are transported pointwise, allowing fresh owners. Actual child restore supplies its native frame and current tree registry; all saved interval dictionary and nested array contents are derived after this phase. The existing source-ordered two-row proof is reused with actual retained-owner functions replacing its operations-only whole-map equality. Saved interval inputs survive the actual parent/root/level interleave, and interval writes preserve all restored child objects. Reverse restoration uses derived saved reverse contents and native target typing from the actual restore clear; it preserves both restored row domains. No equality of the target before probing is assumed.

Auxiliary saved contents follow actual prefix inputs and the actual child frame. sourceUfInterleave_contents proves parent/root/enabled-level observations, and sourceUfAuxiliary_tailFrame preserves them through actual interval/reverse writes. Every subsequent subphase domain is derived from the preceding source execution; no desired AFTER or SourceOuterMemory premise and no protected-content oracle is added. No physical/runtime layer is introduced.

Focused Lean 4.35.0-rc3 targets pass with exact cache reuse; logs/SHA, exact checked sources, generators and registration/validation scripts are retained. The versioned UF_DRY_CALL_RESTORE_SEQUENCE_SOURCE_BINDING executes its DFS_RETAINED_OWNERS predecessor with all inherited original/prepared source hashes, literal dry-call dispatch, complete restore-helper order and other guards. Source binding establishes exact modeled statement association, not a universal result by finite replay. No full audit is manually run; roots are registered for trusted immutable capture/controller audit. No whole ledger row is promoted.

Acceptance met for the actual source-ordered six-field DFS segment after the actual caller probe, not the whole UF helper/caller. Next sourceUfDryCall_restoreDfs_forestEntry derives saved forest/link/outer inputs through this segment and binds literal lp receiver assignment, reusing SourceUfForestReceiver/ForestDfsFrames and existing dry-call forest roots. Then full forest/link/loop-parent/type/count/work/last-size order, fallback/full-sweep/rebuild, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection remain. UF-specific entry Jungle/clock/graph/all17 reads and self/operand/semantic-node address layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Correction prepared/unapplied; original witness/prior proofs/guards preserved. R01/D3/snapshot_binding partial; Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['lnf-uf-row-sequence-register.log','make-uf-row-sequence.py','make-uf-dry-dfs-fields.py','prepare-uf-row-sequence-register.py','lnf-uf-row-sequence-register.py','validate-uf-row-sequence.py']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert len(results['focused_builds'])==2 and all(r['compiled']==1 for r in results['focused_builds'])
assert len((f/'PROGRESS.md').read_text().split())<400
print('Validated five actual source-ordered six-field DFS roots, inherited binding and focused evidence; whole scopes partial.')
