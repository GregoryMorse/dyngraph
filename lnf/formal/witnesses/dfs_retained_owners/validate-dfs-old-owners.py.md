import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/dfs_retained_owners';modules=['SourceDfsRetainedOwners','SourceUfDryCallRestoreStorage']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==6
binding=json.loads((f/'DFS_RETAINED_OWNERS_SOURCE_BINDING.json').read_text())
ledger=json.loads((f/'claims.json').read_text());row=next(r for r in ledger['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for r in roots:
 assert r in row['proof_roots']
 assert '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:
 assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
 assert binding['lean_modules_sha256'][m] == hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()
review='''# R01 turn229 actual DFS retained-owner review

Exact claim: every original owner role survives actual six-field DFS restore, maintained history and incremental insertion DFS. Six universal roots include exact shallow-restore and optional-level owner-map equalities, full DFS restore role retention, maintained-history role retention and actual insertion-adapter role retention, plus the full actual UF caller-prefix storage bridge. Allocating comprehensions may add owners, so no whole-map equality is asserted for the full restore or DFS.

The child and interval copied-dictionary subphases reuse maintained clear storage, snapshotComprehension_history and maintainedHistory_oldOwners. They preserve every old role while their actual source comprehensions allocate new arrays and temporary dictionaries. SourceDfsRestore_oldOwners composes actual child restore, shallow parent restore, root slice, optional level restore, interval restore and shallow reverse restore. Intermediate domains come from existing maintained projections. Shallow dictionary and optional-level restore owner equality is obtained by actual constructor elimination, without heap equality.

SourceMaintainedHistory_oldOwners follows actual primitive, private-frame-write and restore constructors. It reuses each established maintained projection and old-owner theorem. SourceCallerInsertionDfsRun_oldOwners derives the actual insertion maintained history from existing graph/BEFORE read/Jungle domain and that source literal run. SourceOuterMemory is derived internally from the native backend, not supplied as a premise. No desired AFTER domain, unchanged owner map for allocating paths or content-protection oracle is introduced. SourceUfDryCall_restorePrefix_storage composes actual capture, source-selected registration, paired candidate add, incremental DFS, source-selected dry call including singleton allocation, then restore-prefix writes. It derives live ownership and the current tree-field registry and retains every owner role from the captured heap. Registration storage/owners come from sourceUfRegisterNodesRun_frames; paired-add owner equality and the new actual DFS theorem feed sourceUfDryCall_storage, followed by scalar prefix liveness/registry/owner transport. It does not assume an entry registry or unchanged owners at the probe/AFTER states. This is the finite necessary bridge for old saved child/interval row ownership in complete UF restore composition.

Domain remains finite normal logical native execution with original BEFORE MaintainedBackendStorage/CallerGraphStorage, plus the existing actual insertion adapter's Jungle/clock/graph/read premises. The full UF bridge reuses the original BEFORE payload/lp/forest and admissible loop/self roles from existing registration domains; these remain explicit. This theorem does not discharge those UF-specific caller entry premises or establish termination/exceptions. Fixed-vertex edge-update paper scope is unchanged. Original sources, previous proofs, audited rejection witness and guards are preserved; UF correction remains prepared/unapplied. Versioned DFS_RETAINED_OWNERS_SOURCE_BINDING executes the prior UF_DRY_CALL_STORAGE binding and all inherited literal source/hash checks. No runtime/physical layer is added.

Focused Lean 4.35.0-rc3 target passes with exact cache reuse after explicit address/role application resolves inference between original and cleared heaps in two private helpers. Both logs and the fix are retained. Source, generator, registration/validation scripts and logs are retained with SHA. The controller owns immutable capture/full audit; no full audit is run in this turn, and no whole ledger claim is promoted. Acceptance is retained roles through complete actual DFS restore/history/insertion, from ordinary BEFORE storage and actual runs.

Next sourceUfDryCall_restoreRows_sequence composes retained old row roles and current tree registry through actual registration/add/DFS/dry call/prefix, then child restoration, parent/root/optional-level interleave, interval restoration and reverse restoration, reusing SourceUfTwoRows and RestoreInterleave. Separate existing child and interval subphase entry theorems are insufficient for the sequential helper. Full lp receiver/helper, fallback/full-sweep/rebuild, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection remain. UF-specific entry Jungle/clock/graph/all17 reads and self/operand/semantic-node address layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. R01/D3/snapshot_binding partial; Goal active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['lnf-dfs-old-owners-1.log','fix-dfs-old-owners.py','lnf-dfs-old-owners-register.log','make-dfs-old-owners.py','make-uf-restore-storage.py','prepare-dfs-old-owners-register.py','lnf-dfs-old-owners-register.py','validate-dfs-old-owners.py']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert len(results['focused_builds'])==2 and all(r['compiled']==1 for r in results['focused_builds'])
assert len((f/'PROGRESS.md').read_text().split())<400
print('Validated six DFS/caller-prefix owner-retention roots, inherited source binding and focused evidence; whole scopes partial.')
