import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,subprocess
f=Path('lnf/formal');a=f/'witnesses/uf_dry_call_storage';modules=['SourceUfDryCallStorage']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
subprocess.run(['python3',str(f/'source_uf_dry_call_storage_binding.py')],check=True)
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:
 assert r in row['proof_roots']
 assert '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
review='''# R01 turn228 actual dry-call storage review

Exact claim: every actual finite normal dry run and source-selected dry call preserves StorageLive, the current DFS tree-field registry, and every previously owned address's StorageRole. Three universal roots include scalar-write liveness, full dry-run storage and full dry-call storage. This is a necessary input to source-ordered child/interleaved/interval/reverse restore composition, whose saved row owner premises must survive fresh allocations.

The internal effect trace is derived from actual SourceUfDryPredScanRun, SourceUfDryLoopRun and SourceUfDryRunExtendRun constructors, not supplied as a caller certificate. It includes both body/work-set allocations, arbitrary pop/add native-set executions, every path-compressing find and early FOREIGN/ESCAPE as well as OK. SourceUfDryCallRun adds literal dispatch and singleton argument allocation. Retained roles follow allocation freshness with prior StorageLive; set mutations leave owners unchanged; scalar path compression preserves owners exactly and live heap objects. Registry transport uses the existing allocation, set and scalar-write registry lemmas. No desired AFTER, unchanged owner map, protected-content oracle or SourceOuterMemory premise is used. Fresh owners and changed parent links are allowed.

The ordinary BEFORE domain is live ownership and a tree-field registry. This theorem does not claim that whole-map ownership remains equal, or by itself establish the actual UF caller's BEFORE registry. Original fixed-vertex paper scope is unchanged. Correction remains prepared/unapplied; originals, prior proofs, rejection witness and all guards remain preserved. Versioned UF_DRY_CALL_STORAGE_SOURCE_BINDING executes the prior ROWS binding and inherited frozen source/literal-AST/hash checks, including complete dry-call dispatch and restore helper.

Focused Lean 4.35.0-rc3 target passed after one explicit heap-binder fix to resolve an elaboration placeholder. Both logs are retained; no unchanged targets were manually rechecked. This proof uses existing allocation, scalar and native set lemmas; no physical/runtime layer was added. Exact source, generator, fix, registrar, validator and logs are archived with SHA. The controller owns immutable capture and the full audit; no whole ledger row is promoted by this focused check.

Acceptance met for the finite dry-call storage dependency. Remaining sourceCallerInsertionDfsRun_oldOwners must derive retained roles through actual DFS using maintained history and its restore constructor, without assuming an unchanged final map. Then sourceUfDryCall_restoreRows_sequence composes actual registration/add/DFS/dry call/prefix, child restoration, parent/root/optional-level interleave, interval restoration and reverse restoration. Separate existing child and interval entry results remain insufficient for the sequence. Full lp receiver/helper, fallback/full-sweep/rebuild, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection remain. UF-specific DFS entry Jungle/clock/graph/all17 reads, complete self/operand/semantic-node layout, D1/D2, repair/caller, termination, physical/cost/aliases, sorted rebuild and both papers remain open. Goal active; R01/D3/snapshot_binding partial.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['lnf-uf-dry-storage-1.log','lnf-uf-dry-storage-register.log','make-uf-dry-storage.py','fix-uf-dry-storage.py','prepare-uf-dry-storage-register.py','lnf-uf-dry-storage-register.py','validate-uf-dry-storage.py']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert len(results['focused_builds'])==1 and results['focused_builds'][0]['compiled']==1
assert len((f/'PROGRESS.md').read_text().split())<400
print('Validated three actual dry-call storage roots, inherited source binding and focused evidence; whole scopes partial.')
